"""Check the binary switch discount, graph, threshold and Lean proofs."""
import argparse
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import subprocess

from verify_circles import check

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
GRAPH = UPPER / "130686684449-131235840000-two-values"
BASE = UPPER / "14520871599-14581760000-two-values"
SEVEN = UPPER / "90612209-91004928-three-values"
FOUR = UPPER / "679671907-682622976-three-values"


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def audit(modules, build, lean, env):
    names = ["DiscountedBinary.ceiling", "DiscountedBinary.no_case",
             "DiscountedBinary.strict_improvement", "DiscountedBinary.discount_power"]
    query = build / "DiscountAxioms.lean"
    query.write_text("import discounted_binary\n" + "".join(f"#print axioms {n}\n" for n in names))
    result = subprocess.run([lean, str(query)], cwd=build, env=env, check=True,
                            capture_output=True, text=True)
    assert all(f"'{n}'" in result.stdout for n in names)
    assert "sorryAx" not in result.stdout and "Lean.ofReduceBool" not in result.stdout
    print("Kernel checked the record arithmetic and conditional NO bound.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circles-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    base = load("binary_wheel", BASE / "verify_wheel.py")
    windows = load("ternary_windows", SEVEN / "verify_expansion.py")
    old = load("range_powers", FOUR / "verify_circles.py")
    lam = check(BASE / "expansion_certificate.txt", old, windows, base)
    pin = F(27457,129024)
    expected = F(4247302199,4265164800)
    ceiling = 1 - (pin + (F(1,3)-pin)*(lam-1))/(16*(1+F(61,28)))
    assert ceiling == expected < F(130686684449,131235840000)
    print(f"Binary ceiling {ceiling} = {float(100*ceiling):.11f}%.", flush=True)
    if args.circles_only:
        return
    graph = load("discount_graph", GRAPH / "verify_binary.py")
    assert graph.check_graph() == pin
    previous = load("discount_dependencies", BASE / "verify_record.py")
    previous.verify_lean([SEVEN / "joint_flips.lean", HERE / "discounted_binary.lean"],
                         audit=audit, graph_dependencies=graph.GRAPH_MODULES,
                         graph=GRAPH / "merged_graph.lean",
                         binary_arithmetic=GRAPH / "merged_binary.lean")


if __name__ == "__main__":
    main()
