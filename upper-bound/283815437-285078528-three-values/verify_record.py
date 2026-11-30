"""Reproduce the three-price reduction at terminal expansion 92/57."""
import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "1048942039-1053609984-three-values"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circles-only", action="store_true")
    args = parser.parse_args()
    spec = spec_from_file_location("coupled_period_seven", BASE / "verify_record.py")
    previous = module_from_spec(spec)
    spec.loader.exec_module(previous)
    previous.run(HERE, Fraction(92, 57), Fraction(1048942039, 1053609984),
                 "refined_bound.lean", "RefinedCircleBound", args.circles_only)
