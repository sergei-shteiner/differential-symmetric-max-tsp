"""Finite periodic checks for the small-set estimate in typed_cuts.md."""

from fractions import Fraction
from itertools import permutations


def period_bound(length, foreign):
    marked = {0, length - 1, *foreign}
    bound = Fraction(0)
    for start in range(length):
        for size in range(1, length + 1):
            hits = sum(i % length in marked for i in range(start, start + size))
            full = sum(i % length == length - 1 for i in range(start, start + size - 1))
            bound = max(bound, hits - full - Fraction(3 * size, length))
    return bound


def check_one_period(length, foreign):
    own = (0, length - 1)
    spare = tuple(sorted(set(range(length)) - set(own) - set(foreign)))
    # Exhaust all type-respecting matches on one period for the smaller
    # example. The two circles exchange own and foreign exposure types.
    for a in permutations(foreign):
        for b in permutations(own):
            for c in permutations(spare):
                mapping = dict(zip(own + foreign + spare, a + b + c))
                for bits in range(1 << length):
                    selected = {v for v in range(length) if bits >> v & 1}
                    if not selected or len(selected) == length:
                        continue
                    other = {mapping[v] for v in selected}
                    touched = int(bool(selected.intersection(own))) + int(bool(other.intersection(own)))
                    runs = sum(sum(v in side and (v - 1) % length not in side
                                   for v in range(length)) for side in (selected, other))
                    assert 2 * length * touched <= 6 * len(selected) + length * runs


if __name__ == "__main__":
    for length, foreign in ((8, (2, 5)), (10, (3, 6))):
        assert period_bound(length, foreign) == 1
        print(f"L={length}: interval excess <= 1; violating cuts need r/s < {Fraction(6, length)}")
    check_one_period(8, (2, 5))
    print("All 96 type-preserving bijections on the eight-site period passed.")
