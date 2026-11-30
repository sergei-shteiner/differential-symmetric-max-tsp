"""Verify the two 84-contact records, including transitive Lean axiom dependencies."""

import argparse
from collections import Counter
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
BASE = UPPER / "14520871599-14581760000-two-values"
BINARY = UPPER / "11616661281-11665408000-two-values"
CIRCLES = UPPER / "90612209-91004928-three-values"


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def audit_axioms(modules, build, lean, env):
    """Check every explicitly declared public theorem in the compiled modules."""
    names = []
    for source in modules:
        code = source.read_text()
        namespaces = re.findall(r"^namespace (\w+)\s*$", code, re.M)
        if len(namespaces) != 1:
            raise ValueError(f"Review theorem namespaces in {source.name}")
        names.extend(namespaces[0] + "." + name for name in
                     re.findall(r"^(?:theorem|lemma)\s+([\w']+)", code, re.M))
    query = build / "RecordAxioms.lean"
    query.write_text("".join(f"import {s.stem}\n" for s in modules)
                     + "".join(f"#print axioms {name}\n" for name in names))
    result = subprocess.run([lean, str(query)], env=env, cwd=build, check=True,
                            capture_output=True, text=True)
    matches = re.findall(r"'([^']*)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                         result.stdout)
    if len(matches) != len(names) or {n for n, _ in matches} != set(names):
        raise ValueError("Incomplete axiom report")
    allowed = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool"}
    kernel_by_module = {
        "uniform_selector": {
            "UniformWeightedSelector.local_endpoints", "UniformWeightedSelector.local_account",
            "UniformWeightedSelector.sum_accounts", "UniformWeightedSelector.physical_budget",
        },
        "contact_core": {
            "MixedContact.endpoints", "MixedContact.local_account", "MixedContact.honest_paths",
            "MixedContact.absolute_degree_account",
        },
        "wiring_budget": {
            "MixedWiringBudget.contact_sum", "MixedWiringBudget.hub_charge",
            "MixedWiringBudget.rail_charge", "MixedWiringBudget.physical_budget",
        },
    }
    kernel_required = {name for source in modules for name in kernel_by_module.get(source.stem, ())}
    if missing := kernel_required - set(names):
        raise ValueError(f"Declarations missing from the kernel audit: {sorted(missing)}")
    counts = Counter()
    for name, text in matches:
        axioms = {a.strip() for a in text.split(",") if a.strip()}
        if axioms - allowed:
            raise ValueError(f"Unexpected axioms in {name}: {axioms - allowed}")
        if name in kernel_required and "Lean.ofReduceBool" in axioms:
            raise ValueError(f"Native evaluation entered a kernel-checked proof: {name}")
        counts.update(axioms)
        if name.startswith(("GluedParityCertificate.", "GluedBinaryBound.", "GluedTernaryBound.")):
            print(f"{name}: {', '.join(sorted(axioms)) or 'no axioms'}")
    print(f"Axiom audit: {len(names)} public theorems, {counts['Lean.ofReduceBool']} "
          "using native evaluation, zero sorryAx.")


def compare(directory, source, result, previous, record):
    code = (directory / source).read_text()
    claimed = Fraction(record.lean_nat(code, "numerator"), record.lean_nat(code, "denominator"))
    n, d, _ = directory.name.split("-", 2)
    record.require(result == claimed == Fraction(int(n), int(d)), "Record fraction mismatch")
    record.require(Fraction(99, 100) < result < previous, "Strict comparison failed")
    print(f"{directory.name}: {result} ({100*float(result):.11f}%)", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary-only", action="store_true")
    args = parser.parse_args()
    record = load("binary_verification", BASE / "verify_record.py")
    wheel = load("wheel", BASE / "verify_wheel.py")
    p = record.check_graph(BINARY, "glued_graph.lean", "pin_witnesses.txt")
    binary, _ = wheel.verify(BASE / "expansion_certificate.txt", p)
    compare(BINARY, "glued_binary.lean", binary, Fraction(14520871599, 14581760000), record)
    modules = []
    if not args.binary_only:
        circle = load("period_seven", CIRCLES / "verify_expansion.py")
        lam = circle.verify_expansion((CIRCLES / "expansion_low.txt", CIRCLES / "expansion_high.txt"), wheel)
        record.require(lam == Fraction(129, 80) and circle.PERIOD == 7, "Circle parameter mismatch")
        ternary = 1 - p / (12 + (4 + 8 * circle.PERIOD) / lam)
        compare(HERE, "glued_ternary.lean", ternary, Fraction(90612209, 91004928), record)
        modules.extend([UPPER / "1621736621-1628741632-three-values" / "uniform_selector.lean",
                        CIRCLES / "joint_flips.lean", HERE / "glued_ternary.lean"])
    record.verify_lean(modules, audit=audit_axioms, graph=BINARY / "glued_graph.lean",
                       binary_arithmetic=BINARY / "glued_binary.lean")


if __name__ == "__main__":
    main()
