"""Verify the periodic consistency-circle certificate in exact rational arithmetic."""

from fractions import Fraction
from math import ceil
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "497-498-alternating-wheel"))
from gap_wheel_certificate import log_bounds

GAPS = (4, 4, 5, 4, 4, 5, 4, 5)
DELTA = Fraction(247, 1012727)
CERTIFICATE = HERE / "expansion_certificate.txt"
SMALL_X = Fraction(1, 1000)


def log_sum_upper(terms):
    """Each interval from the earlier verifier encloses a natural logarithm."""
    return sum(max(coefficient * endpoint for endpoint in log_bounds(value))
               for coefficient, value in terms)


def step(vector, z, ell, mu, stub, previous_mark, next_mark):
    """Apply one four-state transfer to a positive test vector."""
    result = []
    for previous, center in ((0, 0), (0, 1), (1, 0), (1, 1)):
        entry = 0
        for following in (0, 1):
            ordinary = int(not previous_mark and previous != center)
            ordinary += int(not next_mark and center != following)
            if center and ordinary == 2:
                continue
            weight = z if following else 1
            if following != center:
                weight /= ell * mu
            if next_mark and (center or following):
                weight *= mu
            if center and ordinary == 1:
                weight *= stub
            entry += weight * vector[2*center + following]
        result.append(entry)
    return result


def spectral_bound(vector, z, ell, mu, stub):
    """A rational R with P v <= R v for the whole period."""
    assert len(vector) == 4 and min(vector) > 0
    image = vector
    for gap in reversed(GAPS):
        steps = [(False, False)] * (gap-2) + [(False, True), (True, False)]
        for previous_mark, next_mark in reversed(steps):
            image = step(image, z, ell, mu, stub, previous_mark, next_mark)
    ratios = [Fraction(value, v) for value, v in zip(image, vector)]
    bound = Fraction(ceil(10**8 * max(ratios)), 10**8)
    assert bound > 0 and all(value <= bound*v for value, v in zip(image, vector))
    return bound


def check_rows():
    length, marks = sum(GAPS), len(GAPS)
    mark_frequency = Fraction(marks, length)
    boxes, endpoints = [], []
    for line in CERTIFICATE.read_text().splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        columns = list(map(int, line.split()))
        assert len(columns) == 18
        left, right = (Fraction(v, 1000) for v in columns[:2])
        low, high = (Fraction(v, 100) for v in columns[2:4])
        z1, z2, ell, mu, t, r = (Fraction(v, 10**6) for v in columns[4:10])
        assert SMALL_X <= left < right <= Fraction(1, 2) and 0 <= low < high <= 1
        assert min(z1, z2, t) > 0 and min(ell, mu) >= 1 and 0 < r <= 1-low
        assert low > 0 or r == 1
        size_terms = []
        if low:
            # D(Ber(low) || Ber(1-r)). At r=1-low both logarithms vanish.
            size_terms = [(low, low/(1-r)), (1-low, (1-low)/r)]
        r1 = spectral_bound(columns[10:14], z1, ell, mu, t)
        r2 = spectral_bound(columns[14:18], z2, ell, mu, r)
        endpoint = low if t >= 1 else high
        for x in (left, right):
            terms = [(Fraction(1, length), r1), (Fraction(1, length), r2),
                     (mark_frequency, ell), (DELTA * mark_frequency, ell * mu),
                     (-x, z1*z2), (-x*endpoint, t), (x, x), (1-x, 1-x)]
            terms.extend((x*c, value) for c, value in size_terms)
            upper = log_sum_upper(terms)
            assert upper < 0, (left, right, low, high, upper)
            endpoints.append(upper)
        boxes.append((left, right, low, high))

    xs = sorted({v for left, right, _, _ in boxes for v in (left, right)})
    ys = sorted({v for _, _, low, high in boxes for v in (low, high)})
    assert xs[0] == SMALL_X and xs[-1] == Fraction(1, 2)
    assert ys[0] == 0 and ys[-1] == 1
    for x0, x1 in zip(xs, xs[1:]):
        for y0, y1 in zip(ys, ys[1:]):
            assert any(l <= x0 < x1 <= r and a <= y0 < y1 <= b
                       for l, r, a, b in boxes), (x0, x1, y0, y1)
    return len(boxes), len(endpoints), max(endpoints)


def check_small_sets():
    assert min(GAPS) >= 4 and 0 <= DELTA < 1
    expansion = 1 + DELTA
    # J=2r and T<=r+s/2 imply r/s < t for a violating cut.
    t = expansion / (2 * (2-expansion))
    bound = Fraction(13, 25)
    assert 0 < t <= bound < 1
    # The base 4*(6/t)^t * SMALL_X^(1-t) increases for 0<t<1.
    # Using an upper bound with small denominator keeps the integer test short.
    u, v = bound.numerator, bound.denominator
    assert (4**v * (6*v)**u * SMALL_X.numerator**(v-u)
            < u**u * SMALL_X.denominator**(v-u))


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    check_small_sets()
    boxes, ends, largest = check_rows()
    density = Fraction(sum(GAPS), 2*len(GAPS))
    reward = 45 * 8 * (1+density)
    mean_pins = Fraction(19509, 2048)
    mean_score = (1-DELTA)*mean_pins + DELTA*15
    threshold = 1 - mean_score/(2*reward)
    previous = Fraction(1566361, 1572864)
    assert threshold == Fraction(2159, 2168) < previous
    print(f"{boxes} rectangles, {ends} exact endpoint bounds; "
          f"largest at most {ceil(largest * 10**9)}/10^9.")
    print(f"{density} checkers per contact; expansion {1+DELTA}; "
          f"reward per block per sheet {reward}; ceiling {threshold}.")
    print(f"Strict improvement over {previous}: {previous-threshold}.")


if __name__ == "__main__":
    main()
