"""Check the 73/12 wheel by exact rational arithmetic."""
from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "497-498-alternating-wheel"))
from gap_wheel_certificate import log_bounds
from wheel73_rows import ROWS

GAPS = (5,)*11 + (6,)
STATES = list(product((0, 1), range(1, 6)))
SCALE = 10**7
RUN_SLOPE = F(13, 200)
BRANCHES = (("center", 0), ("major", 0), ("major", 1), ("tie", 0))


def step(row, position, u, a, z, crossing, extra_zero, extra_one, column):
    mode, preferred = row[:2]
    marked = position == 0
    out = []
    for bit, length in STATES:
        weight = z**bit
        if marked:
            eligible = (bit == preferred) if mode == "major" else bit
            weight *= a**int(eligible)
        total = weight*column[STATES.index((bit, min(length+1, 5)))]
        if length > 1 and not (mode == "tie" and marked):
            touches = position <= length
            protected = mode == "center" or (mode == "major" and bit == preferred)
            permitted = not (length == 2 and (protected or not touches))
            # In the tie branch every marked gap has equal endpoints.
            if mode == "tie" and length == 2 and position != 1:
                permitted = False
            if permitted:
                all_forbidden = length in (2, 3) or (length == 4 and (protected or not touches))
                extra = length-2 if all_forbidden else 0
                # A switch itself always pays u. Its two checker endpoints
                # carry the joint crossing penalty together.
                weight = u*crossing*z**(1-bit)
                if marked and mode != "major":
                    weight *= a
                weight *= (extra_one if bit else extra_zero)**extra
                total += weight*column[STATES.index((1-bit, 1))]
        out.append(total)
    return out


def verify_row(row):
    mode, preferred = row[:2]
    assert (mode, preferred) in BRANCHES or (mode, preferred) == ("plain", 0)
    l, r, p, q = map(F, row[2:6])
    assert F(1, 10000) <= l < r <= F(1, 2) and 0 <= p < q <= F(1, 10)
    u, a, y, z, v = [F(value, SCALE) for value in row[6:11]]
    vec = list(map(F, row[11:]))
    assert len(vec) == 10 and min(*vec, y, z, v) > 0 and 0 < u < 1
    assert (a >= u) if mode == "major" else (1 <= a <= 1/u)
    if p < r:
        gamma = 1-p*(1-p)/(r*(1-r))
        extra_one = 1-p/r
        curvature = p*(1/r**2 + 1/(1-l)**2)
    else:
        gamma = (1-2*p)**2
        extra_one = 1-2*p
        curvature = 0
    extra_zero = 1-p/(1-l)
    crossing = gamma/(1+curvature*RUN_SLOPE)
    assert min(crossing, extra_zero, extra_one) > 0
    image = vec
    for gap in reversed(GAPS):
        for position in reversed(range(gap)):
            image = step(row, position, u, a, z, crossing, extra_zero, extra_one, image)
    bound = F(ceil(10**9 * max(w/t for w, t in zip(image, vec))), 10**9)
    assert all(w <= bound*t for w, t in zip(image, vec))
    match_end = p if v >= 1 else q
    endpoints = []
    for x in (l, r):
        terms = [(F(1, 61), bound), (-F(6, 61), u*a),
                 (F(1, 2), 1+2*u*v*y+y*y), (-x, z*y),
                 (x, x), (1-x, 1-x), (-match_end, v)]
        value = sum(max(c*edge for edge in log_bounds(base)) for c, base in terms)
        endpoints.append(value + curvature*RUN_SLOPE**2/2)
    assert max(endpoints) < -F(1, 100000), (mode, preferred, l, r, p, q, float(max(endpoints)))
    return (l, r, p, q), max(endpoints), bound


def main():
    checked = [verify_row(row) for row in ROWS]
    for branch in BRANCHES:
        rectangles = [rect for row, (rect, _, _) in zip(ROWS, checked)
                      if row[:2] == branch or row[0] == "plain"]
        xs = sorted({x for r in rectangles for x in r[:2]})
        bs = sorted({b for r in rectangles for b in r[2:]})
        assert (xs[0], xs[-1], bs[0], bs[-1]) == (F(1, 10000), F(1, 2), 0, F(1, 10))
        assert all(any(l<=x1<=x2<=r and p<=b1<=b2<=q for l,r,p,q in rectangles)
                   for x1, x2 in zip(xs, xs[1:]) for b1, b2 in zip(bs, bs[1:]))
    largest = max(v for _, v, _ in checked)
    assert F(1)-1/(2*(36*F(73,12)+15)) == F(467,468)
    print(f"{len(checked)} transfer rows and {2*len(checked)} endpoint bounds passed. "
          f"Largest rounded upper bound {ceil(10**6*largest)}/1000000. Ceiling 467/468.")


if __name__ == "__main__":
    main()
