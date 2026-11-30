"""Rebuild both record checks and verify the three-price selector and wheel."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


def main():
    here = Path(__file__).resolve().parent
    binary = here.parent / "14520871599-14581760000-two-values" / "verify_record.py"
    spec = spec_from_file_location("binary_parity_record", binary)
    record = module_from_spec(spec)
    spec.loader.exec_module(record)
    selector = here.parent / "1621736621-1628741632-three-values" / "uniform_selector.lean"
    pin_ratio = record.verify_all((selector, here / "ternary_arithmetic.lean"))
    record.verify_wheel_record(here, pin_ratio, "ternary")


if __name__ == "__main__":
    main()
