"""Check terminal expansion of two identified circles using exact rational arithmetic."""

import argparse
from fractions import Fraction
from functools import cache
from math import ceil
from pathlib import Path


def unit_log(x):
    """Enclose log(x) on [1,2] by the first 18 terms of the atanh series."""
    assert 1 <= x <= 2
    h = (x - 1) / (x + 1)
    low = 2 * sum(h ** (2 * j + 1) / (2 * j + 1) for j in range(18))
    tail = 2 * h**37 / (37 * (1 - h * h))
    return low, low + tail


@cache
def enclosed_log(x):
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    base = x / Fraction(2)**k
    if base < 1:
        k -= 1
        base *= 2
    low, high = unit_log(base)
    log2_low, log2_high = unit_log(Fraction(2))
    return low + min(k * log2_low, k * log2_high), high + max(k * log2_low, k * log2_high)


def step(vector, z, transition, touch, stub, previous_mark, next_mark):
    result = []
    for a, b in ((0, 0), (0, 1), (1, 0), (1, 1)):
        total = 0
        for c in (0, 1):
            ordinary = int(not previous_mark and a != b) + int(not next_mark and b != c)
            if b and ordinary == 2:
                continue
            weight = z if c else 1
            if b != c:
                weight *= transition
            if next_mark and (b or c):
                weight *= touch
            if b and ordinary == 1:
                weight *= stub
            total += weight * vector[2 * b + c]
        result.append(total)
    return result


def spectral_bound(vector, gaps, z, ell, mu, touch, stub):
    assert len(vector) == 4 and min(vector) > 0
    image = vector
    for gap in reversed(gaps):
        marks = [(False, False)] * (gap - 2) + [(False, True), (True, False)]
        for previous_mark, next_mark in reversed(marks):
            image = step(image, z, 1 / (ell * mu), touch, stub, previous_mark, next_mark)
    upper = max(Fraction(y, v) for y, v in zip(image, vector))
    bound = Fraction(ceil(10**18 * upper), 10**18)
    assert all(y <= bound * v for y, v in zip(image, vector))
    return bound


def check_coverage(boxes):
    """Cover every vertical slice between adjacent x breakpoints up to 1/2."""
    xs = sorted({x for a, b, _, _ in boxes for x in (a, b)})
    assert xs and xs[-1] == Fraction(1, 2)
    for a, b in zip(xs, xs[1:]):
        covered = 0
        intervals = sorted((l, h) for left, right, l, h in boxes if left <= a and b <= right)
        for l, h in intervals:
            assert l <= covered, (a, b, covered, l)
            covered = max(covered, h)
        assert covered == 1
    return xs[0]


def check_small_sets(min_gap, expansion, xmin):
    slope = 2 * expansion / (2 * (min_gap - 1) - expansion * (min_gap - 2))
    assert 0 < slope < 1
    u, v = slope.numerator, slope.denominator
    assert 8**v * (6*v)**u * xmin**(v-u) < u**u * (5*(1-xmin))**v


def verify(path, pin):
    """Return the binary and ternary ceilings for this wheel and pin mean per edge."""
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    lines = Path(path).read_text().splitlines()
    marker, period, expansion_text, scale_text = lines[0].split()
    gaps = tuple(map(int, period))
    expansion, scale = Fraction(expansion_text), int(scale_text)
    k, g = len(gaps), sum(gaps)
    assert marker == "#" and min(gaps) >= 2 and 1 <= expansion < 2 and scale > 0
    boxes = []
    peak = None
    for line in lines[1:]:
        if not line.strip() or line.startswith("#"):
            continue
        row = list(map(int, line.split()))
        assert len(row) == 19
        a, b, l, h, z1, z2, ell, mu, t, r, touch = (Fraction(n, scale) for n in row[:11])
        assert 0 < a < b <= Fraction(1, 2) and 0 <= l < h <= 1
        assert min(z1, z2, t, r) > 0 and min(ell, mu) >= 1 and r <= 1-l
        assert (l > 0 or r == 1) and touch > 0
        assert touch**expansion.denominator >= mu**expansion.numerator
        rho1 = spectral_bound(row[11:15], gaps, z1, ell, mu, touch, t)
        rho2 = spectral_bound(row[15:19], gaps, z2, ell, mu, touch, r)
        side = l if t >= 1 else h
        for x in (a, b):
            terms = [(Fraction(1, g), rho1), (Fraction(1, g), rho2),
                     (expansion*k/g, ell), (-x, z1*z2), (-x*side, t),
                     (x, x), (1-x, 1-x)]
            if l:
                terms.extend([(x*l, l/(1-r)), (x*(1-l), (1-l)/r)])
            upper = 0
            for coefficient, value in terms:
                low, high = enclosed_log(value)
                upper += max(coefficient * low, coefficient * high)
            assert upper < 0, (a, b, l, h, float(upper))
            peak = upper if peak is None else max(peak, upper)
        boxes.append((a, b, l, h))
    xmin = check_coverage(boxes)
    check_small_sets(min(gaps), expansion, xmin)
    density = Fraction(g, 2*k)
    binary = 1 - (pin + (Fraction(1, 3)-pin)*(expansion-1)) / (16*(1+density))
    ternary = 1 - pin / (12 + (4+16*density)/expansion)
    print(f"{len(boxes)} rectangles, x_min={xmin}, largest endpoint <= {ceil(10**15*peak)}/10^15.")
    print(f"Checkers/contact={density}, expansion={expansion}, independent pins/contact={pin}.")
    return binary, ternary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--pins-per-edge", type=Fraction, default=Fraction(9133, 43008))
    args = parser.parse_args()
    for palette, ceiling in zip(("Binary", "Three-price"), verify(args.certificate, args.pins_per_edge)):
        print(f"{palette} ceiling {ceiling} ({100*float(ceiling):.11f}%).")
