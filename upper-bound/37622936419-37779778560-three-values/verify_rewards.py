"""Check weighted selector scores in Python and replay the Lean transfer."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
RAILS = HERE.parent / "7163-7188-paired-contacts"
CIRCLES = HERE.parent / "2159-2168-consistency-circles"
sys.path[:0] = [str(RAILS), str(CIRCLES)]
from transfer_rails import SELECTOR, forest, subsets
from verify import main as check_circles
from verify_expansion import DELTA


PROFILES = ((1, 1, 0, 0), (0, 0, 1, 1))
PATHS = ((0, 6, 2, 5, 4, 3, 7, 1), (2, 6, 0, 4, 5, 1, 7, 3))


def check_selector(rail, unit, contact):
    # Credits are integers in units of 1 / unit.
    halves = (rail, rail, unit, unit) if contact else (rail,) * 4
    caps = (1, 1, 2, 2) if contact else (1,) * 4
    internal = {edge: 2 * (unit if contact and 1 not in edge else rail) for edge in SELECTOR}
    budget = 12 * unit + 4 * rail if contact else 16 * rail
    for path, profile in zip(PATHS, PROFILES):
        assert sorted(path) == list(range(8))
        assert {path[0], path[-1]} == {i for i, bit in enumerate(profile) if bit}
        path_score = sum(internal[tuple(sorted(edge))] for edge in zip(path, path[1:]))
        assert path_score + sum(w * bit for w, bit in zip(halves, profile)) == budget

    count = 0
    for edges in subsets(SELECTOR):
        degree = forest(8, edges)
        if degree is None:
            continue
        reward = sum(internal[edge] for edge in edges)
        degrees = (range(1 + min(cap, 2 - degree[i])) for i, cap in enumerate(caps))
        for exterior in product(*degrees):
            score = reward + sum(w * n for w, n in zip(halves, exterior))
            discrepancy = min(sum(w for w, n, bit in zip(halves, exterior, profile)
                                  if n % 2 != bit) for profile in PROFILES)
            assert score + discrepancy <= budget
            count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    r = 1 / (1 + DELTA)
    counts = [check_selector(r.numerator, r.denominator, contact) for contact in (True, False)]
    assert counts == [5304, 3968]
    budget = 45 * (12 + 39 * r)
    ceiling = 1 - Fraction(19509, 2048) / budget
    assert ceiling == Fraction(37622936419, 37779778560) < Fraction(2159, 2168)
    print(f"{counts[0]} contact observations and {counts[1]} checker observations. "
          f"Three-price budget {budget}, ceiling {ceiling}.", flush=True)
    check_circles([RAILS / "transfer_rails.lean", HERE / "weighted_selector.lean",
                   HERE / "ternary_rail.lean"])


if __name__ == "__main__":
    main()
