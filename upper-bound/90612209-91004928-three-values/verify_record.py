"""Check the graph, both period-seven certificate tables and the Lean bounds."""

from argparse import ArgumentParser
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent


def load_module(name, source):
    spec = spec_from_file_location(name, source)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--upper-bound", type=Path, default=HERE.parent,
                        help="directory containing the earlier upper-bound results")
    upper = parser.parse_args().upper_bound.resolve()
    binary = upper / "14520871599-14581760000-two-values"
    selector = upper / "1621736621-1628741632-three-values" / "uniform_selector.lean"
    record = load_module("binary_parity_record", binary / "verify_record.py")
    record.require(__debug__, "Use Python with assertions enabled")
    circle = load_module("period_seven_certificate", HERE / "verify_expansion.py")
    kernel = load_module("rational_wheel_kernel", binary / "verify_wheel.py")
    tables = (HERE / "expansion_low.txt", HERE / "expansion_high.txt")
    expansion = circle.verify_expansion(tables, kernel)
    arithmetic = HERE / "ternary_arithmetic.lean"
    source = arithmetic.read_text()
    claimed = Fraction(record.lean_nat(source, "numerator"), record.lean_nat(source, "denominator"))
    price = Fraction(record.lean_nat(source, "expansionNum"), record.lean_nat(source, "expansionDen"))
    period = record.lean_nat(source, "periodLength")
    block_contacts = record.lean_nat(source, "blockContacts")
    record.require(expansion == price and circle.PERIOD == period == 7,
                   "Expansion or period disagrees with the Lean arithmetic")
    edge_count = len((binary / "parity_edges.txt").read_text().split()) // 3
    record.require(block_contacts == edge_count, "Lean and graph sizes disagree")
    density = Fraction(period, 2)
    budget = block_contacts * (12 + (4 + 16*density)/price)
    pins_per_contact = record.verify_all((selector, HERE / "joint_flips.lean", arithmetic))
    mean_pins = block_contacts * pins_per_contact
    record.require(claimed == 1 - mean_pins/budget and budget == Fraction(88872, 43),
                   "The graph mean and circle price disagree with the claimed ceiling")
    older = Fraction(6794901749, 6824337408)
    record.require(Fraction(99, 100) < claimed < older, "Strict record comparison failed")
    dirname = re.fullmatch(r"(\d+)-(\d+)-.+", HERE.name)
    if dirname:
        record.require(claimed == Fraction(int(dirname[1]), int(dirname[2])), "Directory name mismatch")
    print(f"42-contact budget {budget}; mean pins {mean_pins}; "
          f"three-price ceiling {claimed} ({100*float(claimed):.11f}%).", flush=True)


if __name__ == "__main__":
    main()
