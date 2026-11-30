"""Verify a coupled period-61 certificate and the resulting binary tour bound."""
import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
BASE = UPPER / "14520871599-14581760000-two-values"
GRAPH = UPPER / "8494602451-8530329600-two-values"


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_circle(directory, expansion):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verifier = load("binary_period61_checker", HERE / "verify_circles.py")
    wheel = load("binary_circle_support", BASE / "verify_wheel.py")
    windows = load("binary_windows", UPPER / "90612209-91004928-three-values" / "verify_expansion.py")
    product = load("binary_product", UPPER / "4247302199-4265164800-two-values" / "verify_circles.py")
    verifier.check(BASE / "expansion_certificate.txt", directory / "circle_witnesses.txt",
                   expansion, product, windows, wheel)


def run(directory, expansion, previous, source, namespace, *, circles_only=False, extra_theorems=()):
    check_circle(directory, expansion)
    if circles_only:
        return
    graph = load("binary_cross_graph", GRAPH / "verify_binary.py")
    pins = graph.check_graph()
    odd = Fraction(1,3)
    result = 1 - (pins + (odd-pins)*(expansion-1)) / (16*(1+Fraction(61,28)))
    shared = load("binary_build", BASE / "verify_record.py")
    review = load("binary_audit", UPPER / "362447675-364019712-three-values" / "verify_record.py")
    review.compare(directory, source, result, previous, shared)

    def audit(modules, build, lean, env):
        graph.audit_kernel(review.audit_axioms, modules, build, lean, env)
        names = [namespace+"."+n for n in ("ceiling","strict_improvement","no_case",*extra_theorems)]
        query = build / "BinaryIntervalAxioms.lean"
        query.write_text(f"import {Path(source).stem}\n" + "".join(f"#print axioms {n}\n" for n in names))
        report = subprocess.run([lean,str(query)],cwd=build,env=env,check=True,
                                capture_output=True,text=True).stdout
        assert all(f"'{n}'" in report for n in names)
        assert "sorryAx" not in report and "Lean.ofReduceBool" not in report
        print("Kernel checked the ceiling, strict comparison and conditional finite-error tour bound.")

    shared.verify_lean([directory/source],graph_dependencies=graph.GRAPH_MODULES,
                       graph=GRAPH/"cross_graph.lean",binary_arithmetic=GRAPH/"cross_binary.lean",audit=audit)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circles-only",action="store_true")
    run(HERE, Fraction(401,400), Fraction(8494602451,8530329600),
        "unrefined_binary.lean", "UnrefinedBinaryBound", circles_only=parser.parse_args().circles_only)
