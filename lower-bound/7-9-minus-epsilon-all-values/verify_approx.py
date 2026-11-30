"""Replay the finite checks of the differential approximation construction."""

from pathlib import Path
import argparse
import os
import re
import subprocess
import sys
import tempfile


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-only", action="store_true")
    args = parser.parse_args()
    if not args.lean_only:
        for script in (
            "complete_cover.py",
            "min_derangement_audit.py",
            "approx_patching.py",
            "approx_threshold_derandom_check.py",
        ):
            print(f"Checking {script}", flush=True)
            subprocess.run([sys.executable, "-B", str(here / script)], check=True)
    modules = [
        here.parent / "support" / "DifferentialTSP.lean",
        *(here / (name + ".lean") for name in (
            "assignment_center", "seven_ninths", "approx_patching", "path_splice",
            "cover_repair", "near_matching", "tour_bridge", "cheap_forest", "cheap_cycles",
            "cheap_splice", "mean_bridge", "cut_distribution", "cut_reciprocal", "cut_paths",
            "cut_cover", "cut_derandom", "cut_score",
            "exact_branch", "finite_guarantee", "route_guarantee",
        )),
    ]
    with tempfile.TemporaryDirectory(prefix="differential-max-tsp-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module in modules:
            print(f"Checking {module.name}", flush=True)
            subprocess.run(["lean", "-o",
                            str(Path(tmp) / f"{module.stem}.olean"), str(module)],
                           cwd=module.parent, env=env, check=True)
        imports = "\n".join(f"import {module.stem}" for module in modules)
        declarations = [
            "AssignmentCenter.zero_derangement", "CoverRepair.cheap_completion",
            "NearMatching.near_tour", "CheapSplice.minimum_of_derangement", "MeanBridge.residual_mean",
            "PathSplice.hamiltonian", "PathSplice.splice_cost",
            "CutDistribution.far_joint", "CutDistribution.far_cut_moment",
            "CutDistribution.far_connector", "CutCover.cut_averaging_on_cover", "CutScore.polynomial_cut",
            "CutDerandom.deterministic_work", "PathSplice.greedy_splice_above",
            "ExactBranch.maximizes", "FiniteGuarantee.cofinal", "RouteGuarantee.route77",
        ]
        audit = Path(tmp) / "Audit.lean"
        audit.write_text(imports + "\n" + "\n".join(f"#print axioms {d}" for d in declarations))
        result = subprocess.run(["lean", str(audit)], cwd=tmp, env=env, check=True,
                                capture_output=True, text=True)
        print(result.stdout, end="")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for declaration in declarations:
            line = next(s for s in result.stdout.splitlines() if s.startswith(f"'{declaration}' "))
            if "does not depend on any axioms" in line:
                continue
            found = re.fullmatch(r".*depends on axioms: \[([^\]]*)\]", line)
            if not found or set(found[1].split(", ")) - allowed:
                raise RuntimeError(f"Unexpected axioms in {declaration}: {line}")


if __name__ == "__main__":
    main()
