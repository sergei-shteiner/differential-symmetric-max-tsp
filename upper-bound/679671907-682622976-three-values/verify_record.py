"""Reproduce the 168-edge binary and ternary records and audit their Lean axioms."""
import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from verify_circles import check


HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
BINARY = UPPER / "3915717511-3932160000-two-values"
PREVIOUS = UPPER / "362447675-364019712-three-values"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    spec = spec_from_file_location("previous_record", PREVIOUS / "verify_record.py")
    previous = module_from_spec(spec)
    spec.loader.exec_module(previous)
    record = previous.load("graph_record", previous.BASE / "verify_record.py")
    kernel = previous.load("wheel_kernel", previous.BASE / "verify_wheel.py")
    pins = record.check_graph(BINARY, "rewired_graph.lean", "pin_witnesses.txt")
    binary, _ = kernel.verify(previous.BASE / "expansion_certificate.txt", pins)
    previous.compare(BINARY, "rewired_binary.lean", binary,
                     Fraction(11616661281, 11665408000), record)
    modules = []
    if not args.binary_only:
        period = previous.load("period_seven", previous.CIRCLES / "verify_expansion.py")
        expansion = check(previous.CIRCLES / "expansion_low.txt", period, kernel)
        ternary = 1-pins/(12+60/expansion)
        previous.compare(HERE, "four_ranges.lean", ternary,
                         Fraction(362447675, 364019712), record)
        modules.extend([UPPER / "1621736621-1628741632-three-values" / "uniform_selector.lean",
                        previous.CIRCLES / "joint_flips.lean", HERE / "four_ranges.lean"])
    record.verify_lean(modules, audit=previous.audit_axioms,
                       graph=BINARY / "rewired_graph.lean",
                       binary_arithmetic=BINARY / "rewired_binary.lean")


if __name__ == "__main__":
    main()
