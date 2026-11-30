"""Check a result's Lean proofs and their local imports in a clean build."""
import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="built Mathlib v4.14.0 checkout")
    repo = Path(__file__).resolve().parents[2]
    sides = [repo / "lower-bound", repo / "upper-bound"]
    sources = {p.stem: p for side in sides for p in sorted(side.glob("*/*.lean"))}
    results = {p.parent for p in sources.values() if p.parent.name != "support"}
    caller = Path(__file__).absolute().parent.resolve()
    default = caller if caller in results else None
    parser.add_argument("--result-dir", "--round-dir", type=Path, default=default,
                        required=default is None,
                        help="directory of proofs to check (defaults to the caller's result)")
    args = parser.parse_args()
    root = args.mathlib.resolve()
    here = args.result_dir.resolve()
    if here not in results:
        parser.error("choose a result directory containing Lean files in this repository")
    current = sorted(p.stem for p in here.glob("*.lean"))
    graph = TopologicalSorter()
    visited = set()
    declarations = []

    def include(name):
        if name in visited:
            return
        visited.add(name)
        contents = sources[name].read_text()
        if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(?:private\s+)?axiom\s", contents, re.M):
            raise ValueError(f"Proof shortcut in {sources[name]}")
        dependencies = [dep for dep in re.findall(r"^import (\w+)$", contents, re.M)
                        if dep in sources]
        graph.add(name, *dependencies)
        for dep in dependencies:
            include(dep)
        if name in current:
            namespaces = re.findall(r"^namespace (\w+)$", contents, re.M)
            if len(namespaces) != 1:
                raise ValueError(f"Add audit scope for {name}")
            declarations.extend(f"{namespaces[0]}.{thm}" for thm in
                                re.findall(r"^theorem (\w+)", contents, re.M))

    for name in current:
        include(name)
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=root, text=True).strip()
    libraries = [str((root / p).resolve()) for p in lake_path.split(os.pathsep) if p]
    with TemporaryDirectory() as build:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([build, *libraries]))
        for name in graph.static_order():
            source = sources[name]
            print(f"Checking {name}", flush=True)
            subprocess.run(["lean", "-j1", "-R", str(source.parent), "-o",
                            str(Path(build) / f"{name}.olean"), str(source)], env=env, check=True)
        audit = Path(build) / "Audit.lean"
        audit.write_text("".join(f"import {name}\n" for name in current) +
                         "".join(f"#print axioms {name}\n" for name in declarations))
        output = subprocess.check_output(["lean", "-j1", str(audit)], env=env, text=True)
        for name in declarations:
            if f"'{name}'" not in output:
                raise ValueError(f"Missing axiom audit for {name}")
        for entry in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output):
            unknown = set(entry.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
            if unknown:
                raise ValueError(f"Unexpected axioms {unknown}")
        print(f"Checked {len(visited)} modules and audited {len(declarations)} declarations.")


if __name__ == "__main__":
    main()
