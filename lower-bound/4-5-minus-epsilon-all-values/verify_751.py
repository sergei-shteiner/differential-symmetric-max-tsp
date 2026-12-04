"""Rebuild and audit the primitive-time tour theorem, its source, and the endpoint reductions."""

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
MATHLIB_REVISION = "4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84"
ROOTS_751 = ("Differential751Verified",)
TESTS_751 = ("Differential751Verified", "OrdinaryFactorCompletionBits", "OrdinaryExteriorTravel")
REDUCTION_ROOTS = ("DifferentialOracleOverhead", "DifferentialEndpointReductions", "OrdinarySquareTie", "OrdinarySquareSwitch",
                   "OrdinaryOddCycleAssignment", "OrdinaryHallMatching")
REDUCTION_TESTS = ("DifferentialEndpointReductions",)
OPERATIONAL_ROOTS = tuple(sorted(
    {"Operational751Verified", "Operational751SourceCharge", "OperationalCounterLedger"}
    | {path.stem for path in RECORD.glob("Operational*.lean")}
))
OPERATIONAL_TESTS = ("OperationalExact751", "OperationalSignedStages", "OperationalFactorFromMatrix",
                     "OperationalCenterProgram", "OperationalExteriorProgram", "Operational751Verified",
                     "OperationalRuntimeIR", "OperationalArithmeticIR")
PRIMITIVE_ROOTS = ("Primitive751FirstHalt", "PrimitiveDeterminism", "PrimitiveTreeLocality",
                   "PrimitiveInputExact", "PrimitiveTapeRepresentation")
PRIMITIVE_TESTS = ("PrimitiveExecution",)
TARGETS = {
    "751": (ROOTS_751 + OPERATIONAL_ROOTS + PRIMITIVE_ROOTS, TESTS_751 + OPERATIONAL_TESTS + PRIMITIVE_TESTS),
    "reductions": (REDUCTION_ROOTS, REDUCTION_TESTS),
    "operational": (OPERATIONAL_ROOTS, OPERATIONAL_TESTS),
    "primitive": (PRIMITIVE_ROOTS, PRIMITIVE_TESTS),
    "all": (ROOTS_751 + REDUCTION_ROOTS + OPERATIONAL_ROOTS + PRIMITIVE_ROOTS,
            TESTS_751 + REDUCTION_TESTS + OPERATIONAL_TESTS + PRIMITIVE_TESTS),
}
ENDPOINT_THEOREMS = {
    "Primitive751FirstHalt": ("end_to_end", "every_instance"),
    "PrimitiveFirstPhysical": ("first_halt", "of_costed"),
    "Primitive751Verified": ("source_instruction", "linked", "end_to_end"),
    "PrimitiveDeterminism": ("PrimitiveCostedTour.Runs.deterministic",),
    "PrimitiveTreeLocality": ("PrimitiveTree.Locality.no_single_unary_equality",),
    "PrimitivePrintCodec": ("PrimitiveOutput.tour_injective",),
    "PrimitiveTapeRepresentation": ("input_size", "output_tour_faithful"),
    "Operational751Verified": ("end_to_end",),
    "Operational751SourceCharge": ("Operational751Verified.source_charge_bound",),
    "OperationalExact751": ("exact_steps", "below_cutoff", "public_polynomial"),
    "Operational751Remaining": ("grid_call", "conditional_polynomial"),
    "OperationalCounterBits": ("no_constant",),
    "OperationalCounterLedger": ("rows_result", "no_constant", "rows_quadratic"),
    "OperationalFactorFromMatrix": ("from_matrix", "polynomial"),
    "DifferentialOracleOverhead": ("polynomial_overhead",),
    "Differential751Verified": ("verified", "every_instance"),
    "DifferentialEndpointReductions": ("seven_ninths", "four_fifths", "real_tolerance", "every_instance"),
}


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
  let mut seen : CollectAxioms.State := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless modules.contains (env.header.moduleNames[idx.toNat]!) do continue
    if let .thmInfo _ := info then
      let (_, next) := ((CollectAxioms.collect name).run env).run seen
      unless next.axioms.all allowed.contains do
        throwError "Unexpected theorem dependency for {name}: {next.axioms}"
      seen := next
      checked := checked + 1
  if checked == 0 then throwError "No local theorems found"
  logInfo m!"Checked the transitive axioms of {checked} local theorem declarations."
""")
    subprocess.run([lean, "--trust=0", audit], cwd=REPO, env=env, check=True)


def local_graph(roots=ROOTS_751, tests=TESTS_751, libraries=None):
    directories = (RECORD, RECORD.parent / "support", RECORD.parent / "7-9-minus-epsilon-all-values")
    sources = {}
    for directory in directories:
        for path in directory.glob("*.lean"):
            if path.stem in sources:
                raise ValueError(f"duplicate module {path.stem}")
            sources[path.stem] = path

    verified_external = set()

    def imports(path):
        dependencies = []
        for line in path.read_text().splitlines():
            if not line.startswith("import "):
                continue
            for name in line.removeprefix("import ").split():
                if name in sources:
                    dependencies.append(name)
                elif libraries is not None and name not in verified_external:
                    compiled = Path(*name.split(".")).with_suffix(".olean")
                    if not any((Path(directory) / compiled).is_file() for directory in libraries):
                        raise ValueError(f"{path.name} imports missing module {name}")
                    verified_external.add(name)
        return dependencies

    graph = {}

    def visit(name):
        if name not in graph:
            graph[name] = imports(sources[name])
            for dep in graph[name]:
                visit(dep)

    for name in roots:
        visit(name)
    for name in tests:
        for dep in imports(RECORD / "tests" / f"{name}.lean"):
            visit(dep)
    return graph, sources


def compile_one(lean, env, temporary, name, path):
    result = subprocess.run([lean, "--trust=0", "-R", path.parent, "-o", temporary / f"{name}.olean", path],
                            cwd=REPO, env=env, text=True, capture_output=True)
    output = result.stdout + result.stderr
    if result.returncode or "declaration uses 'sorry'" in output:
        raise RuntimeError(f"{name}\n{output}")
    if name in ENDPOINT_THEOREMS:
        for theorem in ENDPOINT_THEOREMS[name]:
            full_name = theorem if "." in theorem else f"{name}.{theorem}"
            if (f"'{full_name}' depends on axioms:" not in output
                    and f"'{full_name}' does not depend on any axioms" not in output):
                raise RuntimeError(f"missing endpoint axiom report for {full_name}\n{output}")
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
    parser.add_argument("--target", choices=TARGETS, default="751", help="theorems to verify (default 751)")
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
    roots, tests = TARGETS[args.target]
    graph, sources = local_graph(roots, tests, libraries)
    print(f"{version}\nRebuilding {len(graph)} modules with --trust=0", flush=True)
    with TemporaryDirectory(prefix=f"verified-max-tsp-{args.target}-") as directory:
        temporary = Path(directory)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(temporary), *libraries]))
        rebuild(lean, env, temporary, graph, sources, args.jobs)
        audit_local_theorems(lean, temporary, env, list(graph))
        for test in tests:
            subprocess.run([lean, "--trust=0", "--run", RECORD / "tests" / f"{test}.lean"],
                           cwd=REPO, env=env, check=True)


if __name__ == "__main__":
    main()
