"""Exact rational verifier for the circle with a contact at every fifth gap."""
from fractions import Fraction as F
from math import ceil

from wheel73 import BRANCHES, RUN_SLOPE, SCALE, log_bounds, step
from direct_wheel6_rows import ROWS


def verify_row(row):
    mode, preferred = row[:2]
    assert (mode, preferred) in BRANCHES or (mode, preferred) == ("plain", 0)
    lo, hi, p, q = map(F, row[2:6])
    assert F(1, 10000) <= lo < hi <= F(1, 2) and 0 <= p < q <= F(1, 10)
    u, a, y, z, v = [F(value, SCALE) for value in row[6:11]]
    vec = list(map(F, row[11:]))
    assert len(vec) == 10 and min(*vec, y, z, v) > 0 and 0 < u < 1
    assert (a >= u) if mode == "major" else (1 <= a <= 1/u)

    gamma = (1-2*p)**2
    extra_one = 1-2*p
    extra_zero = 1-p/(1-lo)
    k_zero = k_one = F(0)
    if p < hi:
        gamma = 1-p*(1-p)/(hi*(1-hi))
        extra_one = 1-p/hi
        k_one = p/(hi*(hi-p))
        k_zero = p/((1-lo)*(1-lo-p))
    cross = gamma/((1+k_one*RUN_SLOPE)*(1+k_zero*RUN_SLOPE))
    extra_one /= 1+k_one*RUN_SLOPE
    extra_zero /= 1+k_zero*RUN_SLOPE

    tau = F(1, 10) if mode in ("major", "center") else F(0)
    side_size = 1-lo if mode == "major" and preferred == 0 else hi
    correction = ((k_zero+k_one)*RUN_SLOPE**2 + max(0, side_size-p)*tau**2)/2

    image = vec
    for position in reversed(range(5)):
        credited = mode == "major" or (mode == "center" and position != 0)
        switch = cross/(1+tau) if credited else cross
        image = step(row, position, u, a, z, switch, extra_zero, extra_one, image)
    bound = F(ceil(10**9*max(w/t for w, t in zip(image, vec))), 10**9)
    assert bound > 0 and all(w <= bound*t for w, t in zip(image, vec))
    end = p if v >= 1 else q
    endpoints = []
    for x in (lo, hi):
        terms = [(F(1, 5), bound), (-F(1, 10), u*a),
                 (F(1, 2), 1+2*u*v*y+y*y), (-x, z*y),
                 (x, x), (1-x, 1-x), (-end, v)]
        endpoints.append(correction + sum(max(c*j for j in log_bounds(t)) for c,t in terms))
    assert max(endpoints) < -F(1, 100000), (mode, preferred, lo, hi, p, q, float(max(endpoints)))
    return (lo, hi, p, q), max(endpoints)


def main():
    checks = [verify_row(row) for row in ROWS]
    for branch in BRANCHES:
        rects = [rect for row, (rect, _) in zip(ROWS, checks)
                 if row[:2] == branch or row[0] == "plain"]
        xs = sorted({x for rect in rects for x in rect[:2]})
        ys = sorted({y for rect in rects for y in rect[2:]})
        assert (xs[0], xs[-1], ys[0], ys[-1]) == (F(1, 10000), F(1, 2), 0, F(1, 10))
        for x1, x2 in zip(xs, xs[1:]):
            for y1, y2 in zip(ys, ys[1:]):
                assert any(l<=x1<=x2<=r and p<=y1<=y2<=q for l,r,p,q in rects)
    largest = max(v for _,v in checks)
    ratio = 1 - F(1, 2*(36*6+15))
    assert ratio == F(461, 462)
    print(f"{len(checks)} rational rows, {2*len(checks)} endpoint signs. "
          f"Largest upper bound rounded upward: {ceil(10**6*largest)}/1000000. "
          f"Differential ceiling {ratio}.")


if __name__ == "__main__":
    main()
