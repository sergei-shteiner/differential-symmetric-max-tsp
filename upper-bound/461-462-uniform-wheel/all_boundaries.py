"""Certify a six-contact period with the same forbidden-endpoint test at marked gaps."""
from fractions import Fraction as F
from math import ceil
from wheel31 import ROWS, SCALE, STATES, check_cover, log_bounds

GAPS = (5, 5, 5, 5, 5, 6)


def bound_row(row):
    lo, hi, p, q = map(F, row[:4])
    u, a, y, z, v = [F(t, SCALE) for t in row[4:9]]
    gamma = 1-p*(1-p)/(hi*(1-hi))
    index = {state: i for i, state in enumerate(STATES)}
    steps = []
    for length in GAPS:
        for pos in range(length):
            outgoing = []
            for i, j, k in STATES:
                options = []
                for t in (0, 1):
                    dest = j, k, t
                    if dest not in index or (pos>=3 and i==t!=j==k):
                        continue
                    edge = (u*gamma if k!=t else 1) * (z if t else 1)
                    if pos == 0 and (k or t):
                        edge *= a
                    options.append((index[dest],edge))
                outgoing.append(options)
            steps.append(outgoing)

    def apply(vector):
        for links in reversed(steps):
            vector = [sum(coeff*vector[i] for i,coeff in options) for options in links]
        return vector

    vector = list(map(F,row[9:]))
    for _ in range(2):
        w = apply(vector)
        vector = [F(ceil(10**10*x/w[0]),10**10) for x in w]
    image = apply(vector)
    L = F(ceil(10**9*max(x/y for x,y in zip(image,vector))),10**9)
    assert min(vector)>0 and all(x<=L*y for x,y in zip(image,vector))
    ends = []
    for x in (lo,hi):
        terms = [(F(1,sum(GAPS)), L), (-F(len(GAPS),2*sum(GAPS)),u*a),
                 (F(1,2),1+2*u*v*y+y*y),(-x,z*y),(x,x),(1-x,1-x),
                 (-p if v>=1 else -q,v)]
        ends.append(sum(max(k*b for b in log_bounds(base)) for k,base in terms))
    return (lo,hi,p,q), max(ends)


def main():
    checks = [bound_row(r) for r in ROWS]
    check_cover([rect for rect,_ in checks])
    upper = max(b for _,b in checks)
    assert upper < -F(1,10000)
    d, m = len(GAPS),sum(GAPS)
    ratio = 1-1/(2*(36*F(m+d,d)+15))
    assert ratio == F(473,474)
    print(f"{len(checks)} exact positive-vector and 58 endpoint checks. "
          f"Maximum upper bound rounded upwards {ceil(10**6*upper)}/1000000. "
          f"Differential ceiling {ratio}.")


if __name__ == "__main__":
    main()
