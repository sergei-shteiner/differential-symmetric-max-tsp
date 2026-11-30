"""Exact transfer-matrix and entropy checks for the 31/5 wheel. Standard library."""
from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "497-498-alternating-wheel"))
from gap_wheel_certificate import log_bounds
from wheel31_rows import ROWS

GAPS = (5, 5, 5, 5, 6)
STATES = [bits for bits in product((0, 1), repeat=3) if not bits[0] == bits[2] != bits[1]]
SCALE = 10**7


def transition(column, position, u, multiplier, z, gamma):
    image = []
    for a, b, c in STATES:
        total = 0
        for f in (0, 1):
            # Every 010 and 101 is disallowed. A run of two is disallowed
            # when the last three checker gaps are all ordinary.
            if b == f != c or (position >= 3 and a == f != b == c):
                continue
            if position == 0:
                weight = u**int(c != f) * multiplier**int(c or f)
            else:
                weight = (u*gamma)**int(c != f)
            total += weight * z**f * column[STATES.index((b, c, f))]
        image.append(total)
    return image


def verify_row(row):
    left, right, low, high = map(F, row[:4])
    u, multiplier, y, z, v = [F(k, SCALE) for k in row[4:9]]
    vector = list(map(F, row[9:]))
    assert F(1, 10000) <= left < right <= F(1, 2) and 0 <= low < high <= F(1, 10)
    assert 0 < u < 1 and 1 <= multiplier <= 1/u and min(y, z, v, *vector) > 0
    assert len(vector) == len(STATES)
    gamma = (1-2*low)**2
    image = vector
    for gap in reversed(GAPS):
        for position in reversed(range(gap)):
            image = transition(image, position, u, multiplier, z, gamma)
    bound = F(ceil(10**9 * max(a/b for a, b in zip(image, vector))), 10**9)
    assert all(a <= bound*b for a, b in zip(image, vector))
    matching_end = low if v >= 1 else high
    upper = []
    for x in (left, right):
        terms = [(F(1, 26), bound), (-F(5, 52), u*multiplier),
                 (F(1, 2), 1+2*u*v*y+y*y), (-x, z*y),
                 (x, x), (1-x, 1-x), (-matching_end, v)]
        upper.append(sum(max(c*edge for edge in log_bounds(base)) for c, base in terms))
    assert max(upper) < -F(1, 10000)
    return (left, right, low, high), max(upper), bound


def check_cover(rectangles):
    x_cuts = sorted({x for r in rectangles for x in r[:2]})
    b_cuts = sorted({b for r in rectangles for b in r[2:]})
    assert (x_cuts[0], x_cuts[-1]) == (F(1, 10000), F(1, 2))
    assert (b_cuts[0], b_cuts[-1]) == (0, F(1, 10))
    for x1, x2 in zip(x_cuts, x_cuts[1:]):
        for b1, b2 in zip(b_cuts, b_cuts[1:]):
            assert sum(l <= x1 <= x2 <= r and lo <= b1 <= b2 <= hi
                       for l, r, lo, hi in rectangles) == 1


def main():
    checked = [verify_row(row) for row in ROWS]
    check_cover([r for r, _, _ in checked])
    largest = max(v for _, v, _ in checked)
    assert 1 - 1 / (2*(36*F(31, 5)+15)) == F(2377, 2382)
    print(f"{len(checked)} positive-vector bounds, {2*len(checked)} entropy endpoints, "
          f"covered rectangle [1/10000,1/2] × [0,1/10]. "
          f"Largest rounded upper bound {ceil(10**6*largest)}/1000000. Ceiling 2377/2382.")


if __name__ == "__main__":
    main()
