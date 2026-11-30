"""Rebuild the joint 336-edge graph and period-seven three-weight hardness certificate."""
import argparse
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from verify_circles import check

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
BINARY = UPPER / "696997416973-699924480000-two-values"
LAST = UPPER / "679671907-682622976-three-values"
SHARED = UPPER / "362447675-364019712-three-values"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circles-only", action="store_true")
    args = parser.parse_args()
    spec = spec_from_file_location("shared_verifier", SHARED / "verify_record.py")
    shared = module_from_spec(spec)
    spec.loader.exec_module(shared)
    wheel = shared.load("wheel_kernel", shared.BASE / "verify_wheel.py")
    period = shared.load("period_seven", shared.CIRCLES / "verify_expansion.py")
    four = shared.load("four_ranges", LAST / "verify_circles.py")
    expansion = check(shared.CIRCLES / "expansion_low.txt", HERE / "circle_refinements.txt",
                      four, period, wheel)
    if args.circles_only:
        return
    binary_source = shared.load("doubled_construction", BINARY / "verify_binary.py")
    binary_source.check_construction(binary_source.PREVIOUS, BINARY)
    record = shared.load("graph_verifier", shared.BASE / "verify_record.py")
    pins = record.check_graph(BINARY, "doubled_graph.lean", "pin_witnesses.txt")
    assert pins == F(6969, 32768)
    binary, _ = wheel.verify(shared.BASE / "expansion_certificate.txt", pins)
    shared.compare(BINARY, "doubled_binary.lean", binary, F(3915717511, 3932160000), record)
    ternary = 1 - pins / (12 + 60/expansion)
    shared.compare(HERE, "refined_ternary.lean", ternary, F(679671907, 682622976), record)
    modules = [UPPER / "1621736621-1628741632-three-values" / "uniform_selector.lean",
               shared.CIRCLES / "joint_flips.lean", HERE / "refined_ternary.lean"]
    record.verify_lean(modules, audit=shared.audit_axioms, graph=BINARY / "doubled_graph.lean",
                       binary_arithmetic=BINARY / "doubled_binary.lean")


if __name__ == "__main__":
    main()
