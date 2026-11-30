"""Verify the marked-crossing prefix cover and its three-price tour bound."""
import argparse
from fractions import Fraction
from pathlib import Path
from prefix_record import run

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--circles-only', action='store_true')
    run(Path(__file__).resolve().parent, Fraction(1868, 1157), Fraction(579833237, 582414336),
        parser.parse_args().circles_only)
