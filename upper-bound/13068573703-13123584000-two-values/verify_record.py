"""Reproduce the refined period-61 binary certificate and its tour bound."""
import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
EARLIER = HERE.parent / "580826189-583270400-two-values"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circles-only",action="store_true")
    parser.add_argument("--earlier-circles-only",action="store_true",
                        help="check only the 401/400 certificate on the unsubdivided boxes")
    args = parser.parse_args()
    spec = spec_from_file_location("binary_period_records", EARLIER/"verify_record.py")
    earlier = module_from_spec(spec)
    spec.loader.exec_module(earlier)
    earlier.check_circle(EARLIER,Fraction(401,400))
    if not args.earlier_circles_only:
        earlier.run(HERE,Fraction(1003,1000),Fraction(580826189,583270400),
                    "coupled_binary.lean","CoupledBinaryBound",circles_only=args.circles_only,
                    extra_theorems=("refinement_history",))
