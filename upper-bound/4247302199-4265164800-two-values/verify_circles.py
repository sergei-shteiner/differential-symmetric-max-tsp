"""Exact four-range cut bound on the binary 61-checker period."""
from fractions import Fraction as F
from functools import cache
from math import ceil, floor, lcm

EXPANSION = F(651, 650)
GAPS = tuple(map(int, "44544544544545"))
RANGES = (
    (F(0), F(1, 100), F(9, 20)),
    (F(1, 100), F(1, 50), F(4, 5)),
    (F(1, 50), F(1, 20), F(1)),
    (F(1, 20), F(1, 2), F(1)),
)
SCALE = 10**18


def period_bound(windows, params, raw, seed):
    """Apply the rational period product with integral matrices and one common divisor."""
    marks = [(False, False), (False, True), (True, False)]
    steps = []
    for left, right in marks:
        columns = [windows.apply_window([int(i == j) for i in range(4)], *params, raw,
                                        left, right) for j in range(4)]
        d = lcm(*(x.denominator for column in columns for x in column))
        matrix = [[int(x * d) for x in row] for row in zip(*columns)]
        assert all(entry >= 0 for row in matrix for entry in row)
        steps.append((matrix, d))
    order = [j for gap in GAPS for j in [*([0] * (gap - 2)), 1, 2]]
    divisor = 1
    matrices = []
    for j in reversed(order):
        matrix, d = steps[j]
        matrices.append(matrix)
        divisor *= d

    def numerator(v):
        for matrix in matrices:
            v = [a*v[0] + b*v[1] + c*v[2] + d*v[3] for a, b, c, d in matrix]
        return v

    assert len(seed) == 4 and min(seed) > 0
    v = seed
    for _ in range(3):
        image = numerator(v)
        scale = max(image)
        assert scale > 0
        v = [max(1, x * SCALE // scale) for x in image]
    image = numerator(v)
    upper = F(max(ceil(F(SCALE*x, y*divisor)) for x, y in zip(image, v)), SCALE)
    assert upper > 0 and all(x <= upper * divisor * y for x, y in zip(image, v))
    return upper


def check(path, old, windows, kernel):
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    lines = path.read_text().splitlines()
    assert lines[0].split() == ["#", "".join(map(str, GAPS)), "20001/20000", str(windows.SCALE)]
    assert sum(GAPS) == 61 and len(GAPS) == 14 and min(GAPS) == 4
    assert RANGES[0][0] == 0 and RANGES[-1][1] == F(1, 2)
    assert all(a[1] == b[0] for a, b in zip(RANGES, RANGES[1:]))
    assert all(0 <= low < high <= F(1, 2) and 0 < tilt <= 1
               for low, high, tilt in RANGES)
    boxes = []
    peaks = [None] * len(RANGES)

    @cache
    def logbox(x):
        low, high = kernel.enclosed_log(x)
        return F(floor(SCALE*low), SCALE), F(ceil(SCALE*high), SCALE)

    def log_upper(terms):
        return sum(c * logbox(v)[int(c >= 0)] for c, v in terms)

    for i, line in enumerate(lines[1:], 2):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        row = list(map(int, line.split()))
        assert len(row) == 19
        a, b, lo, hi, z1, z2, ell, mu, u, r = (F(v, windows.SCALE) for v in row[:10])
        assert 0 < a < b <= F(1, 2) and 0 <= lo < hi <= 1
        assert min(z1, z2, u, r) > 0 and min(ell, mu) >= 1 and r <= 1-lo
        assert lo or r == 1
        boxes.append((a, b, lo, hi))
        frac = lo*a/(1-a)
        tr, touch = 1/(ell*mu), old.upper_power(mu, EXPANSION)
        side = lo if u >= 1 else hi
        first_bounds = {}
        for k, (low, high, tilt) in enumerate(RANGES):
            upper_stub = u * old.upper_power(1/tilt, high)
            first = (z1, tr, touch, upper_stub, F(1), tilt)
            second = (z2, tr, touch, r, 1-low*frac, 1-(1-high)*frac)
            assert 0 < second[-1] <= second[-2] <= 1
            if first not in first_bounds:
                first_bounds[first] = period_bound(windows, first, False, row[11:15])
            rho1 = first_bounds[first]
            rho2 = period_bound(windows, second, True, row[15:19])
            constant = log_upper([(F(1, 61), rho1), (F(1, 61), rho2),
                                  (14*EXPANSION/61, ell)])
            for x in (a, b):
                terms = [(-x, z1*z2), (-x*side, u), (x, x), (1-x, 1-x)]
                if lo:
                    terms += [(x*lo, lo/(1-r)), (x*(1-lo), (1-lo)/r)]
                bound = constant + log_upper(terms)
                assert bound < 0, (i, k, x, float(bound))
                peaks[k] = bound if peaks[k] is None else max(bound, peaks[k])
    xmin = kernel.check_coverage(boxes)
    assert xmin == F(1, 1000) and len(boxes) == 517
    kernel.check_small_sets(min(GAPS), EXPANSION, xmin)
    print(f"{len(boxes)} boxes, {2*len(boxes)*len(RANGES)} endpoints, x_min={xmin}.")
    for (low, high, _), peak in zip(RANGES, peaks):
        print(f"B/A in [{low},{high}]: F <= {ceil(peak*10**15)}/10^15")
    return EXPANSION
