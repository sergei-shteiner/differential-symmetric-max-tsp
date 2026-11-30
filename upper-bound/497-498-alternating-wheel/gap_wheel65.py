"""Rational certificate for the density-13/2 wheel in WHEEL.md.

Run with Python 3.9+, without -O. The companion module supplies exact
rational logarithm bounds and 2x2 matrix multiplication.
"""

from fractions import Fraction as Q
from math import ceil

from gap_wheel_certificate import log_bounds, multiply


# x interval, k=2h, t=sqrt(u), y and z. All constants are exact.
ROWS = (
    (".0001", ".001", 2, ".008275", ".009966", ".143492"),
    (".001", ".01", 2, ".021063", ".031418", ".207490"),
    (".01", ".1", 2, ".068535", ".151692", ".331579"),
    (".1", ".25", 2, ".144297", ".452915", ".454012"),
    (".25", ".39", 2, ".206497", ".791938", ".545393"),
    (".39", ".43", 1, ".237716", ".861642", ".755717"),
    (".43", ".45", 1, ".239917", ".899316", ".761167"),
    (".45", ".5", 0, ".254506", ".914579", ".989183"),
)


def spectral_bound(k, t, z):
    u = t**2
    direct = [[1, z*u], [u, z]]
    marked = [[1, z*t**(2-k)], [t**(2-k), z/t**k]]
    period = [[1, 0], [0, 1]]
    for spacing in (6, 5):
        period = multiply(period, marked)
        for _ in range(spacing - 1):
            period = multiply(period, direct)
    vector = [1, 1]
    for _ in range(8):
        vector = [sum(a*b for a, b in zip(row, vector)) for row in period]
    # P v <= upper * v componentwise, exactly. Outward rounding merely
    # shortens the rational argument passed to the logarithm enclosure.
    upper = max(sum(a*b for a, b in zip(row, vector)) / vi
                for row, vi in zip(period, vector))
    return Q(ceil(upper * 10**9), 10**9)


def exponent_upper(x, k, t, y, z, upper):
    u = t**2
    terms = [
        (Q(1, 11), upper),
        (-Q(2-k, 22), u),
        (Q(1, 2), 1 + 2*u*y + y*y),
        (-x, z*y),
        (x, x),
        (1-x, 1-x),
    ]
    return sum(max(coefficient * v for v in log_bounds(value))
               for coefficient, value in terms)


def main():
    endpoint = Q(1, 10000)
    for left, right, k, tv, yv, zv in ROWS:
        a, b, t, y, z = map(Q, (left, right, tv, yv, zv))
        assert a == endpoint and a < b and k in (0, 1, 2)
        assert 0 < t < 1 and min(y, z) > 0
        upper = spectral_bound(k, t, z)
        bound = max(exponent_upper(x, k, t, y, z, upper) for x in (a, b))
        assert bound < -Q(1, 10000)
        print(f"[{a}, {b}]  exponent <= {ceil(10**6 * bound)}/1000000")
        endpoint = b
    assert endpoint == Q(1, 2)


if __name__ == "__main__":
    main()
