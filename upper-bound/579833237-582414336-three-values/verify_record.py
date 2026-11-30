"""Check the period-seven expansion 423/262 and its three-price tour bound."""
import argparse
from fractions import Fraction
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circles-only", action="store_true")
    options = parser.parse_args()
    upper = HERE.parent
    previous = upper / "3047400877-3060965376-three-values"
    marked = upper / "135731273-136335360-three-values"
    transfer = upper / "1048942039-1053609984-three-values"
    traces = load("marked_trace_checks", previous / "check_marked_windows.py")
    windows = load("marked_windows", marked / "verify_marked.py")
    traces.check_windows(windows.marked_window)
    nested = load("nested_zero_exposure", upper / "826590001-830269440-three-values" / "exposure.py")
    circle = load("marked_circle_runner", marked / "verify_record.py")
    runner = load("three_price_transfer", transfer / "verify_record.py")
    runner.run(HERE, Fraction(423, 262), Fraction(826590001, 830269440),
               "marked_bound.lean", "MarkedBound423", options.circles_only,
               circle_check=partial(circle.check_circles, exposure=nested.nested_exposure))
