"""Certify unit contact expansion for the shorter periodic consistency circles."""

from fractions import Fraction as F
from math import ceil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "7163-7188-paired-contacts"))
from direct_contracted_canonical import apply_step, log_bounds


GAPS = (4, 5, 4, 5, 4)


def spectral_bound(vector, z, ell, mu, stub):
    image = vector
    for gap in reversed(GAPS):
        steps = [(False, False)] * (gap - 2) + [(False, True), (True, False)]
        for previous, following in reversed(steps):
            image = apply_step(image, z, ell, mu, stub, previous, following)
    upper = F(ceil(10**8 * max(a / F(b) for a, b in zip(image, vector))), 10**8)
    assert all(a <= upper * b for a, b in zip(image, vector))
    return upper


def main():
    length = sum(GAPS)
    marks = len(GAPS)
    boxes = []
    bounds = []
    for line in (HERE / "short_circle_certificate.txt").read_text().splitlines():
        if line.startswith("#"):
            continue
        left, right, low, high, *p = map(int, line.split())
        assert len(p) == 13
        left, right, low, high = F(left, 1000), F(right, 1000), F(low, 100), F(high, 100)
        assert 0 < left < right <= F(1, 2) and 0 <= low < high <= 1
        z1, z2, ell, mu, t = (F(a, 10**6) for a in p[:5])
        assert min(z1, z2, t, *p[5:]) > 0 and min(ell, mu) >= 1
        r1 = spectral_bound(p[5:9], z1, ell, mu, t)
        r2 = spectral_bound(p[9:13], z2, ell, mu, 1 - low)
        endpoint = low if t >= 1 else high
        for x in (left, right):
            terms = [(F(1, length), r1), (F(1, length), r2),
                     (F(marks, length), ell), (-x, z1 * z2),
                     (-x * endpoint, t), (x, x), (1 - x, 1 - x)]
            exponent = sum(max(c * y for y in log_bounds(v)) for c, v in terms)
            assert exponent < 0, (x, low, high)
            bounds.append(exponent)
        boxes.append((left, right, low, high))
    xs = sorted({v for l, r, _, _ in boxes for v in (l, r)})
    ys = sorted({v for _, _, l, r in boxes for v in (l, r)})
    assert xs[0] == F(1, 1000) and xs[-1] == F(1, 2) and ys[0] == 0 and ys[-1] == 1
    for x0, x1 in zip(xs, xs[1:]):
        for y0, y1 in zip(ys, ys[1:]):
            assert any(l <= x0 and x1 <= r and a <= y0 and y1 <= b for l, r, a, b in boxes)
    cities = 8 * (1 + F(length, 2 * marks))
    ceiling = 1 - F(4859, 23040) / (2 * cities)
    assert ceiling == F(1174789, 1179648)
    print(f"{len(boxes)} rectangles, {len(bounds)} exponent endpoints, "
          f"largest at most {ceil(10**7 * max(bounds))}/10000000; "
          f"{cities} cities per occurrence, ceiling {ceiling}.")


if __name__ == "__main__":
    main()
