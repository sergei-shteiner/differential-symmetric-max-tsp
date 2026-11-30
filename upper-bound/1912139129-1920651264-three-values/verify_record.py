"""Verify the marked-crossing prefix cover and its three-price tour bound."""
import argparse
from fractions import Fraction
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location

support = Path(__file__).resolve().parent.parent / "5761273697-5786919936-three-values" / "prefix_record.py"
spec = spec_from_file_location("prefix_record", support)
module = module_from_spec(spec)
spec.loader.exec_module(module)
run = module.run

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--circles-only', action='store_true')
    run(Path(__file__).resolve().parent, Fraction(155, 96), Fraction(5761273697, 5786919936),
        parser.parse_args().circles_only)
