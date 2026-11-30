"""Certify canonical cuts for the two contracted circles with gaps 4, 5."""

from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path
import sys

from direct_contracted_rows import ROWS

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '497-498-alternating-wheel'))
from gap_wheel_certificate import log_bounds


def apply_step(vector, z, ell, mu, stub, old_marked, new_marked):
    image = []
    for a, b in product(range(2), repeat=2):
        total = 0
        for c in range(2):
            ordinary = int(not old_marked and a != b) + int(not new_marked and b != c)
            if b and ordinary == 2:
                continue
            w = z**c * (1/(ell*mu))**(b != c) * mu**(new_marked and (b or c))
            if b and ordinary == 1:
                w *= stub
            total += w * vector[2*b+c]
        image.append(total)
    return image


def block(vector, z, ell, mu, stub):
    # Ordered gap pattern has its two marked edges at indices 2 and 7.
    states = [(False,False)]*2 + [(False,True), (True,False)]
    states += [(False,False)]*3 + [(False,True), (True,False)]
    for old, new in reversed(states):
        vector = apply_step(vector, z, ell, mu, stub, old, new)
    return vector


def check_trace():
    z, ell, mu, stub = F(2), F(3), F(5), F(7,4)
    trace = sum(block([int(k == i) for k in range(4)], z, ell, mu, stub)[i] for i in range(4))
    weight = 0
    marks = {2, 7}
    for s in product(range(2), repeat=9):
        degrees = [int((i-1)%9 not in marks and s[i-1] != b) +
                   int(i not in marks and s[(i+1)%9] != b) for i, b in enumerate(s)]
        if any(b and v == 2 for b, v in zip(s, degrees)):
            continue
        j = sum(a != b for a, b in zip(s, s[1:]+s[:1]))
        t = sum(bool(s[i] or s[(i+1)%9]) for i in marks)
        a = sum(b and v == 1 for b, v in zip(s, degrees))
        weight += z**sum(s)*(1/(ell*mu))**j*mu**t*stub**a
    assert trace == weight


def verify():
    boxes = []
    largest = None
    for left, right, lo, hi, *parameters in ROWS:
        left, right = F(left,1000), F(right,1000)
        lo, hi = F(lo,100), F(hi,100)
        z1,z2,ell,mu,t = [F(v,1000) for v in parameters[:5]]
        assert min(z1,z2,t)>0 and min(ell,mu)>=1 and 0<=lo<hi<=1
        bounds = []
        for v,z,f in [(parameters[5:9],z1,t),(parameters[9:13],z2,1-lo)]:
            assert min(v) > 0
            w = block(v,z,ell,mu,f)
            upper = F(ceil(10**6*max(b/a for a,b in zip(v,w))), 10**6)
            assert all(b <= upper*a for a,b in zip(v,w))
            bounds.append(upper)
        endpoint = lo if t>=1 else hi
        for x in (left,right):
            terms = [(F(1,9),b) for b in bounds]+[(F(2,9),ell),(-x,z1*z2),
                     (-x*endpoint,t),(x,x),(1-x,1-x)]
            exponent = sum(max(c*y for y in log_bounds(v)) for c,v in terms)
            assert exponent < -F(1,100000), (left,right,lo,hi,float(exponent))
            largest = exponent if largest is None else max(largest,exponent)
        boxes.append((left,right,lo,hi))
    xs = sorted({x for l,r,_,_ in boxes for x in (l,r)})
    ys = sorted({y for _,_,a,b in boxes for y in (a,b)})
    assert xs[0] == F(1,1000) and xs[-1] == F(1,2) and ys[0] == 0 and ys[-1] == 1
    for l,r in zip(xs,xs[1:]):
        for a,b in zip(ys,ys[1:]):
            assert any(i<=l and j>=r and h<=a and k>=b for i,j,h,k in boxes)
    print(f'{len(boxes)} rational boxes, {2*len(boxes)} negative endpoint exponents; upper {ceil(10**6*largest)}/1000000')


if __name__ == '__main__':
    check_trace()
    verify()
