"""Check period-seven terminal expansion by four ranges of the double count."""
from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction as F
from functools import cache
from math import ceil, floor, isfinite


EXPANSION = F(121, 75)
RANGES = ((F(0), F(1, 84), F(7, 10)), (F(1, 84), F(1, 60), F(9, 10)),
          (F(1, 60), F(1, 16), F(1)), (F(1, 16), F(1, 2), F(1)))


@cache
def upper_power(base, exponent):
    """Propose a rational by Decimal arithmetic and prove its direction exactly."""
    with localcontext() as ctx:
        ctx.prec = 72
        d = Decimal(base.numerator) / Decimal(base.denominator)
        e = Decimal(exponent.numerator) / Decimal(exponent.denominator)
        guess = int(((e * d.ln()).exp() * 10**18).to_integral_value(rounding=ROUND_CEILING))
    result = F(guess, 10**18)
    assert result > 0 and result**exponent.denominator >= base**exponent.numerator
    return result


def positive_witness(previous, params, raw, old):
    """Find an approximate positive vector. Only the subsequent rational test certifies it."""
    z, transition, touch, stub, single, double = map(float, params)
    def image(vector):
        for left, right in reversed([(False, False)]*5 + [(False, True), (True, False)]):
            vector = previous.apply_window(vector, z, transition, touch, stub,
                                           single, double, raw, left, right)
        return vector
    columns = [image([float(i == j) for i in range(4)]) for j in range(4)]
    rows = list(zip(*columns))
    vector = list(map(float, old))
    for _ in range(48):
        vector = [sum(a*b for a, b in zip(row, vector)) for row in rows]
        scale = max(vector)
        assert isfinite(scale) and scale > 0
        vector = [x/scale for x in vector]
    return [max(1, round(x * 10**18)) for x in vector]


def check(table, previous, kernel):
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    assert previous.PERIOD == 7
    lines = table.read_text().splitlines()
    assert lines[0].split() == ["#", "7", "129/80", str(previous.SCALE)]
    assert RANGES[0][0] == 0 and RANGES[-1][1] == F(1, 2)
    assert all(a[1] == b[0] for a,b in zip(RANGES, RANGES[1:]))
    assert all(0 <= lo < hi <= F(1, 2) and 0 < tilt <= 1 for lo,hi,tilt in RANGES)
    peaks = [None] * len(RANGES)
    boxes = []
    log_scale = 10**18

    @cache
    def log_box(value):
        lo, hi = kernel.enclosed_log(value)
        return F(floor(lo*log_scale), log_scale), F(ceil(hi*log_scale), log_scale)

    def log_upper(factors):
        return sum(c * log_box(v)[int(c >= 0)] for c, v in factors)

    for line_number, line in enumerate(lines[1:], 2):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        row = list(map(int, line.split()))
        assert len(row) == 19
        a,b,lo,hi,z1,z2,ell,mu,u,r0 = [F(x, previous.SCALE) for x in row[:10]]
        assert 0 < a < b <= F(1, 2) and 0 <= lo < hi <= 1
        assert min(z1,z2,u,r0) > 0 and ell >= 1 and mu >= 1 and r0 <= 1-lo
        assert lo > 0 or r0 == 1
        boxes.append((a,b,lo,hi))
        transition, touch = 1/(ell*mu), upper_power(mu, EXPANSION)
        fraction = lo*a/(1-a)
        side = lo if u >= 1 else hi
        for i,(low,high,tilt) in enumerate(RANGES):
            multiplier = upper_power(1/tilt, high)
            first_params = (z1, transition, touch, u*multiplier, 1, tilt)
            second_params = (z2, transition, touch, r0, 1-low*fraction, 1-(1-high)*fraction)
            assert 0 < second_params[-1] <= 1 and 0 < second_params[-2] <= 1
            def bound(params, raw, seed):
                witness = positive_witness(previous, params, raw, seed)
                return previous.period_bound(witness, *params, raw)
            first = bound(first_params, False, row[11:15])
            second = bound(second_params, True, row[15:19])
            constant = log_upper([(F(1,7),first), (F(1,7),second), (EXPANSION/7,ell)])
            for x in (a,b):
                terms = [(-x,z1*z2), (-x*side,u), (x,x), (1-x,1-x)]
                if lo:
                    terms += [(x*lo,lo/(1-r0)), (x*(1-lo),(1-lo)/r0)]
                upper = constant + log_upper(terms)
                assert upper < 0, (line_number, i, x, float(upper))
                peaks[i] = upper if peaks[i] is None else max(peaks[i], upper)
    xmin = kernel.check_coverage(boxes)
    assert xmin == F(1,10**7)
    kernel.check_small_sets(previous.PERIOD, EXPANSION, xmin)
    for (low, high, _), peak in zip(RANGES, peaks):
        print(f"B/A in [{low}, {high}]: peak <= {ceil(10**15*peak)}/10^15.")
    print(f"Expansion {EXPANSION}: {len(boxes)} boxes in each of {len(RANGES)} ranges, "
          f"{2*len(boxes)*len(RANGES)} endpoints; small sets checked at x <= {xmin}.", flush=True)
    return EXPANSION
