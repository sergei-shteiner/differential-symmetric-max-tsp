"""Check the 2449/2454 wheel and the binary 4/5 algorithm using Mathlib v4.14.0.

Usage: python3 check.py /path/to/mathlib4
Requires lean and lake on PATH and compiled Mathlib dependencies in that checkout.
"""
import argparse
import os
import re
from pathlib import Path
import subprocess
from graphlib import TopologicalSorter
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
AUDIT = [
    "WheelEntropy.entropy_certificate", "Wheel64.entropy_certificate",
    "WheelBinomial.binomial_denominator", "WheelLimits.small_total",
    "HybridRounding.decode", "TourReduction.distinguish",
    "WheelProofMatching.matching_moment", "WheelProofCircle.circle_cut_bound",
    "LocalCut.conditional_high", "BinaryTourLifting.orient_all",
    "TinyCuts.checker_frequency", "WheelWords.geometry64",
    "WheelHybrid.satisfies", "WheelProofExistence.exists_wheel",
    "WheelProofSampler.uniform_sampler", "WheelProofMinimal.hit_some_layer",
    "CertifiedEntropy.uniform_real_exponent", "CertifiedEntropy.W64.uniform_real_exponent",
    "LayerExponent.uniform_large_layer", "Amplifier65.eventually_simple_expander",
    "OriginalThreshold.gap_reduction", "WheelCopies.source_eq",
    "BinaryDegree.assignment_chvatal", "BinaryDegree.erase_universals",
    "BinaryDegree.binary_endpoint", "BinaryOre.binary_graph_reduction",
    "LayerExponent64.from_count", "WheelProofFlip.minimal_endpoints",
    "WheelPartition.avoids", "WheelHighFromFixed.high_moment",
    "RefinedThreshold.from_amplifiers", "WheelProofHighFixed.all_fixed",
    "RefinedAssembly.simple_expanders", "RefinedAssembly.gap_reduction",
    "RefinedAssembly.real_guarantee", "CertifiedWheel64.large_layers",
    "PromiseNoise.conditions", "MainTheorem.regular_source_decision",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("--target", action="append", help="Check one module and its dependencies; repeatable")
    args = parser.parse_args()
    root = args.mathlib.resolve()
    lake_path = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],
                                        cwd=root,text=True).strip()
    dependency_paths = [str((root / p).resolve()) for p in lake_path.split(os.pathsep) if p]
    binary_proof = HERE.parents[1] / "lower-bound" / "4-5-two-values"
    paths = [
        HERE.parent / "497-498-alternating-wheel" / "WheelEntropy.lean",
        *sorted(HERE.glob("*.lean")),
        *sorted(binary_proof.glob("*.lean")),
    ]
    modules = {p.stem:p for p in paths}
    dependencies = {}
    for name, path in modules.items():
        contents = path.read_text()
        if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(?:private\s+)?axiom\s", contents, re.M):
            raise ValueError(f"Untrusted proof shortcut in {path}")
        imports = [line.split()[1] for line in contents.splitlines()
                   if line.startswith("import ")]
        dependencies[name] = [dep for dep in imports if dep in modules]

    targets = args.target or list(modules)
    selected = set()

    def include(name):
        if name not in modules:
            parser.error(f"Unknown local module {name}")
        if name in selected:
            return
        selected.add(name)
        for dependency in dependencies[name]:
            include(dependency)

    for target in targets:
        include(target)
    order = TopologicalSorter({name: deps for name, deps in dependencies.items() if name in selected})
    checks = [name for name in AUDIT if name.split(".")[0] in selected or
              (name.startswith("WheelBinomial.") and "BinomialMode" in selected) or
              (name.startswith("BinaryTourLifting.") and "algorithm_lifting" in selected) or
              (name.startswith("BinaryDegree.") and "algorithm_degree" in selected) or
              (name.startswith("BinaryOre.") and "algorithm_ore" in selected)]

    with TemporaryDirectory() as build:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([build,*dependency_paths]))
        for name in order.static_order():
            print(f"Checking {name}", flush=True)
            subprocess.run(["lean","-j1","-R",str(modules[name].parent),"-o",
                            str(Path(build)/f"{name}.olean"),str(modules[name])],
                           check=True, env=env)
        audit = Path(build) / "Audit.lean"
        audit.write_text("".join(f"import {module}\n" for module in sorted(selected))
                         + "".join(f"#print axioms {name}\n" for name in checks))
        result = subprocess.run(["lean","-j1",str(audit)],check=True,text=True,
                                stdout=subprocess.PIPE, env=env)
        foundation = {"propext", "Classical.choice", "Quot.sound"}
        for used in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout):
            unexpected = {name.strip() for name in used.split(",") if name.strip()} - foundation
            if unexpected:
                raise RuntimeError(f"Unexpected axioms {sorted(unexpected)}\n{result.stdout}")
        for name in checks:
            if f"'{name}'" not in result.stdout:
                raise RuntimeError(f"Missing axiom report for {name}: {result.stdout}")
        print(f"Compiled {len(selected)} modules and audited {len(checks)} declarations.")


if __name__ == "__main__":
    main()
