"""Verify the marked period-seven circle bound and its three-price transfer."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
COUPLED = UPPER / "1048942039-1053609984-three-values"
PREVIOUS = UPPER / "24408386541127-24517013520384-three-values"
REFINED = UPPER / "87177447-87556096-three-values"


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_circles(shared, directory, expansion, *, exposure=None, price_overrides=None):
    previous = load("marked_predecessor", PREVIOUS / "verify_record.py")
    assert sha256(previous.TABLE.read_bytes()).hexdigest() == previous.DIGEST
    wheel = load("marked_wheel", shared.BASE / "verify_wheel.py")
    logs = load("marked_logs", PREVIOUS / "fixed_log.py")
    kernel = SimpleNamespace(enclosed_log=logs.enclosed_log, check_coverage=wheel.check_coverage,
                             check_small_sets=wheel.check_small_sets)
    period = load("marked_period", shared.CIRCLES / "verify_expansion.py")
    four = load("marked_ranges", UPPER / "679671907-682622976-three-values" / "verify_circles.py")
    refined = load("marked_subdivisions", REFINED / "verify_circles.py")
    marker = load("marked_certificate", HERE / "verify_marked.py")
    choices = directory / f"marker_{expansion.numerator}_{expansion.denominator}.txt"
    result = marker.check(shared.CIRCLES / "expansion_low.txt", REFINED / "circle_refinements.txt",
                          previous.TABLE, expansion, four, period, kernel, refined, choices,
                          exposure=marker.zero_exposure if exposure is None else exposure, price_overrides=price_overrides)
    assert result == expansion


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--circles-only", action="store_true")
    runner = load("marked_runner", COUPLED / "verify_record.py")
    runner.run(HERE, F(297, 184), F(24408386541127, 24517013520384), "marked_bound.lean",
               "MarkedCircleBound", cli.parse_args().circles_only, circle_check=check_circles)
