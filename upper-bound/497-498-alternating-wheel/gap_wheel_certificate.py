"""Verify the six entropy inequalities in gap_wheel.md using exact rationals."""

from fractions import Fraction as Q
from functools import cache
from math import ceil


# Each row gives the interval endpoints, the contact parameter, and u, y, z.
ROWS = (
    ("1/10000", "1/1000", 1, "1/6000", ".018", ".19"),
    ("1/1000", "1/100", 1, ".001", ".056", ".26"),
    ("1/100", "1/10", 1, ".0055", ".18", ".36"),
    ("1/10", "1/4", 1, ".02", ".45", ".47"),
    ("1/4", "2/5", 1, ".033", ".69", ".53"),
    ("2/5", "1/2", 0, ".061", ".90", ".99"),
)


def multiply(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)]
            for i in range(2)]


def matrix_bound(h, u, z):
    """Return L with trace(P**r) <= 2*L**r for every positive integer r."""
    a = [[1, z * u], [u, z]]
    b = [[1, z * u ** (1 - h)], [u ** (1 - h), z / u**h]]
    p = [[1, 0], [0, 1]]
    for gap in (6, 6, 6, 6, 5):
        p = multiply(p, b)
        for _ in range(gap - 1):
            p = multiply(p, a)

    # Any positive vector gives an upper bound. Power iteration just chooses one.
    v = [1, 1]
    for _ in range(6):
        v = [sum(t * s for t, s in zip(row, v)) for row in p]
    upper = max(sum(t * s for t, s in zip(row, v)) / v[i]
                for i, row in enumerate(p))
    return Q(ceil(10**6 * upper), 10**6)


def unit_log_bounds(value):
    """Enclose log(value) for 1 <= value <= 2 by the atanh expansion."""
    assert 1 <= value <= 2
    t = (value - 1) / (value + 1)
    terms = 16
    lower = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    remainder = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return lower, lower + remainder


@cache
def log_bounds(value):
    assert value > 0
    power = value.numerator.bit_length() - value.denominator.bit_length()
    mantissa = value / Q(2) ** power
    if mantissa < 1:
        power -= 1
        mantissa *= 2
    low, high = unit_log_bounds(mantissa)
    a, b = unit_log_bounds(Q(2))
    return low + min(power * a, power * b), high + max(power * a, power * b)


def entropy_upper(x, h, u, y, z, upper):
    terms = (
        (Q(1, 29), upper),
        (-Q(5 * (1 - h), 58), u),
        (Q(1, 2), 1 + 2 * u * y + y * y),
        (-x, z * y),
        (x, x),
        (1 - x, 1 - x),
    )
    return sum(max(c * low, c * high) for c, t in terms
               for low, high in (log_bounds(t),))


def main():
    previous = Q(1, 10000)
    for left, right, h, su, sy, sz in ROWS:
        a, b, u, y, z = map(Q, (left, right, su, sy, sz))
        assert a == previous and a < b and 0 < u < 1 and y > 0 and z > 0
        upper = matrix_bound(h, u, z)
        maximum = max(entropy_upper(x, h, u, y, z, upper) for x in (a, b))
        # Convexity in x gives the same strict bound on the entire closed interval.
        assert maximum < -Q(1, 10000), (a, b)
        print(f"[{a}, {b}]  exponent <= {ceil(10**6 * maximum)}/1000000")
        previous = b
    assert previous == Q(1, 2)


if __name__ == "__main__":
    main()
