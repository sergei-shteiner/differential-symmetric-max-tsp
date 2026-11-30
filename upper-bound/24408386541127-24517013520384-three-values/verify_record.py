"""Recheck the 92/57 circle table at a larger expansion and transfer it to Max-TSP."""

import argparse
from fractions import Fraction as F
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
COUPLED = UPPER / "1048942039-1053609984-three-values"
TABLE = UPPER / "283815437-285078528-three-values" / "circle_witnesses.txt"
DIGEST = "b11e9d36d01e08963b1798a9f0e4bbcfe23b89f0e6c1eded158b92382a356072"


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_circles(shared, directory, expansion):
    checker = load("retuned_certificate", COUPLED / "verify_coupled.py")
    kernel = load("retuned_cover", shared.BASE / "verify_wheel.py")
    logs = load("retuned_log", HERE / "fixed_log.py")
    period = load("retuned_period", shared.CIRCLES / "verify_expansion.py")
    four = load("retuned_ranges", UPPER / "679671907-682622976-three-values" / "verify_circles.py")
    refinements = load("retuned_refinements", (UPPER / "87177447-87556096-three-values") / "verify_circles.py")

    def small_sets(gap, candidate, xmin):
        assert gap == 7 and candidate == expansion and xmin == F(1, 10**7)
        s = 2*candidate / (2*(gap-1) - candidate*(gap-2))
        assert 0 < s < 1
        terms = [(1, F(8, 5)/(1-xmin)), (1-s, xmin), (s, 6/s)]
        upper = sum(c * logs.enclosed_log(base)[1] for c, base in terms)
        assert upper < 0
        print(f"Small cuts: logarithmic upper bound {float(upper):.12f}.", flush=True)

    exact = SimpleNamespace(check_coverage=kernel.check_coverage, check_small_sets=small_sets,
                            enclosed_log=logs.enclosed_log)
    contents = TABLE.read_bytes()
    assert sha256(contents).hexdigest() == DIGEST
    header, body = contents.split(b"\n", 1)
    assert header == b"# period 7 expansion 92/57"
    with TemporaryDirectory() as tmp:
        renamed = Path(tmp) / "circle_witnesses.txt"
        renamed.write_bytes(f"# period 7 expansion {expansion}\n".encode() + body)
        result = checker.check(shared.CIRCLES / "expansion_low.txt",
                               (UPPER / "87177447-87556096-three-values") / "circle_refinements.txt", renamed,
                               expansion, four, period, exact, refinements)
        assert result == expansion


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--circles-only", action="store_true")
    runner = load("coupled_runner", COUPLED / "verify_record.py")
    runner.run(HERE, F(1978021, 1225513), F(283815437, 285078528), "retuned_bound.lean",
               "RetunedCircleBound", cli.parse_args().circles_only, circle_check=check_circles)
