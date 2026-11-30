"""Exact entropy and coverage certificate for the eight-checker typed bi-wheel."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "497-498-alternating-wheel"))
from gap_wheel_certificate import log_bounds, multiply
from wires_typed_rows import ROWS


LAMBDA = Q(417, 500)
DELTA = Q(1, 10**10)
WORD = (0, 1, 0, 1, 1, 0, 1, 0)


def period(zx, zy, p, mu, side):
    ans = [[1, 0], [0, 1]]
    for i, t in enumerate(WORD):
        z = (zx, zy)[t ^ side]
        factor = mu if i == 0 else 1
        ans = multiply(ans, [[1, p*z*factor], [p*factor, z*factor]])
    return ans


def spectral_upper(matrix):
    (a, b), (c, d) = matrix
    disc = (a - d)**2 + 4*b*c
    scale = 10**25
    sqrt_upper = Q(isqrt((disc.numerator * scale**2) // disc.denominator) + 1, scale)
    bound = Q(ceil(scale * (a + d + sqrt_upper) / 2), scale)
    assert 2*bound >= a+d and (2*bound - a - d)**2 >= disc
    return bound


def check_period():
    zx, zy, p, mu = map(Q, (2, 3, "1/3", 2))
    for side in (0, 1):
        total = Q(0)
        for bits in product((0, 1), repeat=len(WORD)):
            w = p**sum(bits[i-1] != bit for i, bit in enumerate(bits))
            w *= mu**(bits[0] | bits[-1])
            for i, bit in enumerate(bits):
                w *= (zx, zy)[WORD[i] ^ side]**bit
            total += w
        matrix = period(zx, zy, p, mu, side)
        assert matrix[0][0] + matrix[1][1] == total


def log_sum_upper(terms):
    upper = Q(0)
    for coefficient, value in terms:
        if coefficient:
            lower, higher = log_bounds(value)
            upper += max(coefficient * lower, coefficient * higher)
    return upper


def verify():
    check_period()
    assert (2 * Q(11, 4) / LAMBDA)**417 < 5**500
    assert 40**500 < 10**830
    rectangles = []
    worst = None
    for row in ROWS:
        a, b, c, d, zx, zy, p, mu = map(Q, row)
        assert DELTA <= a < b <= Q(1, 2) and 0 <= c < d <= 1
        assert b <= Q(1, 8) or a >= Q(1, 8)
        assert min(zx, zy) > 0 and 0 < p <= 1 and mu >= 1
        assert p**(2*LAMBDA.numerator) * mu**LAMBDA.denominator <= 1
        roots = [spectral_upper(period(zx, zy, p, mu, i)) for i in (0, 1)]
        for t, r in product((a, b), (c, d)):
            x, y = t*(2-r), t*r
            cap = min(t, Q(1, len(WORD)))
            terms = [(Q(1, 8), root) for root in roots]
            terms += [(-2*LAMBDA*cap, p), (-cap, mu), (-x, zx), (-y, zy)]
            for value in (x, 1-x, y, 1-y):
                terms.append((value/2, value))
            bound = log_sum_upper(terms)
            assert bound < 0, (row[:4], t, r, float(bound))
            worst = bound if worst is None else max(worst, bound)
        rectangles.append((a, b, c, d))
    cuts = sorted({e for a, b, _, _ in rectangles for e in (a, b)})
    assert cuts[0] == DELTA and cuts[-1] == Q(1, 2)
    for left, right in zip(cuts, cuts[1:]):
        reached = Q(0)
        for c, d in sorted((c, d) for a, b, c, d in rectangles if a <= left and right <= b):
            assert c <= reached
            reached = max(reached, d)
        assert reached == 1
    assert 1 - LAMBDA/240 == Q(39861, 40000) < Q(287, 288)
    print(f"{len(rectangles)} rectangles, {4*len(rectangles)} strict vertex bounds; "
          f"largest upper bound < {ceil(worst*10**16) + 1}/10^16.")


if __name__ == "__main__":
    verify()
