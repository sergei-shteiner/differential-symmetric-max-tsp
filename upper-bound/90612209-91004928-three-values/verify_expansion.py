"""Check the low- and high-double circle tables using rational arithmetic."""

from argparse import ArgumentParser
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from math import ceil
from pathlib import Path


PERIOD = 7
SCALE = 10**12
HIGH_TILT = Fraction(61, 50)


def apply_window(vector, z, transition, touch, stub, zero_single, zero_double,
                 raw_zeros, previous_mark, next_mark):
    """Apply one window, distinguishing physical ordinary and raw transitions."""
    result = []
    for previous, center in ((0, 0), (0, 1), (1, 0), (1, 1)):
        total = 0
        for following in (0, 1):
            left = previous != center
            right = center != following
            ordinary = int(left and not previous_mark) + int(right and not next_mark)
            if center and ordinary == 2:
                continue
            weight = z if following else 1
            if right:
                weight *= transition
            if next_mark and (center or following):
                weight *= touch
            if center:
                if ordinary == 1:
                    weight *= stub
            else:
                degree = int(left) + int(right) if raw_zeros else ordinary
                if degree == 1:
                    weight *= zero_single
                if degree == 2:
                    weight *= zero_double
            total += weight * vector[2 * center + following]
        result.append(total)
    return result


def period_bound(vector, z, transition, touch, stub, zero_single, zero_double, raw_zeros):
    """Upper bound on the spectral radius from a positive rational vector."""
    assert len(vector) == 4 and min(vector) > 0
    marks = [(False, False)] * (PERIOD - 2) + [(False, True), (True, False)]
    image = vector
    for previous_mark, next_mark in reversed(marks):
        image = apply_window(image, z, transition, touch, stub, zero_single,
                             zero_double, raw_zeros, previous_mark, next_mark)
    ratio = max(Fraction(x, v) for x, v in zip(image, vector))
    bound = Fraction(ceil(ratio * 10**18), 10**18)
    assert bound > 0 and all(x <= bound * v for x, v in zip(image, vector))
    return bound


def verify_table(path, high, previous_kernel):
    lines = Path(path).read_text().splitlines()
    marker, period, value, scale = lines[0].split()
    expansion = Fraction(value)
    assert marker == '#' and period == str(PERIOD) and int(scale) == SCALE
    assert 1 <= expansion < 2

    boxes = []
    peak = None
    for line_number, line in enumerate(lines[1:], start=2):
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        row = list(map(int, line.split()))
        assert len(row) == 19, (path, line_number)
        a, b, l, h, z1, z2, ell, mu, u, r0, touch = (Fraction(i, SCALE) for i in row[:11])
        assert 0 < a < b <= Fraction(1, 2) and 0 <= l < h <= 1
        assert min(z1, z2, u, r0) > 0 and min(ell, mu) >= 1 and r0 <= 1 - l
        assert (l > 0 or r0 == 1) and touch > 0
        assert touch**expansion.denominator >= mu**expansion.numerator, (path, line_number, 'touch')

        tilt = HIGH_TILT if high else Fraction(1)
        transition = 1 / (ell * mu)
        first = period_bound(row[11:15], z1, transition, touch, u / tilt, 1, tilt**4, False)
        # l*a/(1-a) is a box lower bound for A1/(q-s).
        fraction = l * a / (1 - a)
        single = 1 - fraction / 4 if high else 1
        double = 1 - (Fraction(1, 2) if high else Fraction(3, 4)) * fraction
        assert 0 < double <= single <= 1
        second = period_bound(row[15:19], z2, transition, touch, r0, single, double, True)
        side = l if u >= 1 else h
        for x in (a, b):
            terms = [(Fraction(1, PERIOD), first), (Fraction(1, PERIOD), second),
                     (expansion / PERIOD, ell), (-x, z1*z2), (-x*side, u),
                     (x, x), (1-x, 1-x)]
            if l:
                terms.extend([(x*l, l/(1-r0)), (x*(1-l), (1-l)/r0)])
            upper = sum(max(coefficient * endpoint for endpoint in previous_kernel.enclosed_log(value))
                        for coefficient, value in terms)
            assert upper < 0, (path, line_number, a, b, l, h, ceil(upper * 10**15))
            peak = upper if peak is None else max(peak, upper)
        boxes.append((a, b, l, h))

    xmin = previous_kernel.check_coverage(boxes)
    previous_kernel.check_small_sets(PERIOD, expansion, xmin)
    print(f"{'High' if high else 'Low'} doubles: {len(boxes)} boxes, {2*len(boxes)} endpoints, "
          f"x_min={xmin}, peak <= {ceil(peak * 10**15)}/10^15.")
    return expansion


def verify_expansion(tables, previous_kernel):
    """Verify both complete tables in low/high order and return their common expansion."""
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    low, high = tables
    low_expansion = verify_table(low, False, previous_kernel)
    high_expansion = verify_table(high, True, previous_kernel)
    assert low_expansion == high_expansion
    print(f"Period {PERIOD}, expansion {low_expansion}.")
    return low_expansion


def load_kernel(path):
    spec = spec_from_file_location("previous_wheel_kernel", path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("low", type=Path)
    parser.add_argument("high", type=Path)
    default_kernel = (Path(__file__).resolve().parent.parent /
                      "14520871599-14581760000-two-values" / "verify_wheel.py")
    parser.add_argument("--kernel", type=Path, default=default_kernel)
    args = parser.parse_args()
    verify_expansion((args.low, args.high), load_kernel(args.kernel))
