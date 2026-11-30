"""Check the period-seven expansion 113/70 and its three-price tour bound."""
import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent

def load_runner(directory):
    path = HERE.parent / directory / "verify_record.py"
    spec = spec_from_file_location("period_seven_" + path.parent.name.replace("-", "_"), path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circles-only", action="store_true")
    options = parser.parse_args()
    marked = load_runner("135731273-136335360-three-values")
    coupled = load_runner("1048942039-1053609984-three-values")
    coupled.run(HERE, Fraction(113, 70), Fraction(135731273, 136335360),
                "marked_bound.lean", "MarkedBound113", options.circles_only, circle_check=marked.check_circles)
