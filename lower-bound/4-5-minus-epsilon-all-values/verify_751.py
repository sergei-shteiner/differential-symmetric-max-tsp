"""Rebuild and audit the 751/1000 theorem and run its executable examples."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

RECORD = Path(__file__).resolve().parent
REPO = RECORD.parent.parent
ROOT = "Differential751Verified"
MATHLIB_REVISION = "4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84"
TESTS = ("Differential751Verified", "OrdinaryFactorCompletionBits", "OrdinaryExteriorTravel")


def executable(variable, command):
    return os.environ.get(variable) or shutil.which(command) or str(Path.home() / ".elan/bin" / command)


def read_output(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def mathlib_paths(checkout):
    revision = read_output(["git", "rev-parse", "HEAD"], checkout)
    if revision != MATHLIB_REVISION:
        raise ValueError(f"expected Mathlib {MATHLIB_REVISION}, found {revision}")
    value = read_output([executable("LAKE", "lake"), "env", "printenv", "LEAN_PATH"], checkout)
    return [str((checkout / entry).resolve()) for entry in value.split(os.pathsep) if entry]


def audit_local_theorems(lean, temporary, env, modules):
    """Check transitive dependencies of every local theorem, including private helpers."""
    audit = temporary / "AuditLocalTheorems.lean"
    module_names = ", ".join(f"`{name}" for name in modules)
    audit.write_text("".join(f"import {name}\n" for name in modules)
                     + "import Lean\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\n"
                     + "run_cmd do\n"
                     + f"  let modules := #[{module_names}]\n"
                     + """  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless modules.contains (env.header.moduleNames[idx.toNat]!) do continue
    if let .thmInfo _ := info then
      let deps ← collectAxioms name
      unless deps.all allowed.contains do
        throwError "Unexpected theorem dependency for {name}: {deps}"
      checked := checked + 1
  if checked == 0 then throwError "No local theorems found"
  logInfo m!"Checked the transitive axioms of {checked} local theorem declarations."
""")
    subprocess.run([lean, "--trust=0", audit], cwd=REPO, env=env, check=True)


def local_graph():
    directories = (RECORD, RECORD.parent / "support", RECORD.parent / "7-9-minus-epsilon-all-values")
    sources = {}
    for directory in directories:
        for path in directory.glob("*.lean"):
            if path.stem in sources:
                raise ValueError(f"duplicate module {path.stem}")
            sources[path.stem] = path

    def imports(path):
        return [name for line in path.read_text().splitlines() if line.startswith("import ")
                for name in line.removeprefix("import ").split() if name in sources]

    graph = {}

    def visit(name):
        if name not in graph:
            graph[name] = imports(sources[name])
            for dep in graph[name]:
                visit(dep)

    visit(ROOT)
    for name in TESTS:
        for dep in imports(RECORD / "tests" / f"{name}.lean"):
            visit(dep)
    return graph, sources


def compile_one(lean, env, temporary, name, path):
    result = subprocess.run([lean, "--trust=0", "-R", path.parent, "-o", temporary / f"{name}.olean", path],
                            cwd=REPO, env=env, text=True, capture_output=True)
    output = result.stdout + result.stderr
    if result.returncode or "declaration uses 'sorry'" in output:
        raise RuntimeError(f"{name}\n{output}")
    if name == ROOT:
        for theorem in ("verified", "every_instance"):
            if f"'{ROOT}.{theorem}' depends on axioms:" not in output:
                raise RuntimeError(f"missing endpoint axiom report for {theorem}\n{output}")
        print(output.strip(), flush=True)


def rebuild(lean, env, temporary, graph, sources, jobs):
    schedule = TopologicalSorter(graph)
    schedule.prepare()
    completed = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while schedule.is_active():
            for name in schedule.get_ready():
                task = pool.submit(compile_one, lean, env, temporary, name, sources[name])
                running[task] = name
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in finished:
                task.result()
                schedule.done(running.pop(task))
                completed += 1
                if completed % 20 == 0 or completed == len(graph):
                    print(f"Compiled {completed}/{len(graph)} local modules", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", required=True, type=Path, help="built checkout of pinned Mathlib")
    parser.add_argument("--jobs", type=int, default=2, help="number of concurrent Lean processes (default 2)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    lean = executable("LEAN", "lean")
    version = read_output([lean, "--version"], REPO)
    required = (REPO / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {required}," not in version and f"version {required} " not in version:
        raise ValueError(f"expected Lean {required}, found {version}")
    libraries = mathlib_paths(args.mathlib.resolve())
    graph, sources = local_graph()
    print(f"{version}\nRebuilding {len(graph)} modules with --trust=0", flush=True)
    with TemporaryDirectory(prefix="verified-max-tsp-751-") as directory:
        temporary = Path(directory)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(temporary), *libraries]))
        rebuild(lean, env, temporary, graph, sources, args.jobs)
        audit_local_theorems(lean, temporary, env, list(graph))
        for test in TESTS:
            subprocess.run([lean, "--trust=0", "--run", RECORD / "tests" / f"{test}.lean"],
                           cwd=REPO, env=env, check=True)


if __name__ == "__main__":
    main()
