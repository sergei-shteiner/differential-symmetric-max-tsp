"""Rational certificate for contracted circles with repeating gaps 4, 5, 5."""

from fractions import Fraction as F
from itertools import combinations, permutations, product


# interval of x, in thousandths; city, length and contact tilts; upper
# Perron root of a fourteen-step block, in millionths.
ROWS = (
    (1, 5, '89/442', '1', '313942/497', 1008069),
    (5, 15, '111/442', '1', '10013/41', 1026312),
    (15, 35, '147/496', '1', '12629/105', 1066029),
    (35, 70, '166/489', '1', '10945/161', 1144019),
    (70, 110, '163/433', '1', '8887/199', 1265578),
    (110, 180, '47/113', '1', '12854/423', 1487754),
    (180, 230, '191/423', '1', '9901/438', 1817241),
    (230, 300, '157/324', '1', '3877/217', 2291251),
    (300, 360, '241/463', '1', '6620/461', 3086400),
    (360, 400, '309/476', '255/134', '2927/512', 3620643),
    (400, 440, '46/55', '1291/277', '637/332', 3896816),
    (440, 470, '363/371', '3905/471', '1', 4257015),
    (470, 500, '415/418', '4131/496', '1', 4654268),
)


def multiply(a, b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def check_rows():
    start = 1
    for left, right, z, ell, mu, u in ROWS:
        assert left == start and right > left
        start = right
        z, ell, mu, u = F(z), F(ell), F(mu), F(u, 1000000)
        assert z > 0 and ell >= 1 and mu >= 1
        p = 1/(ell*mu)
        ordinary = ((1, p*z), (p, z))
        marked = ((1, p*z*mu), (p*mu, z*mu))
        block = ((1, 0), (0, 1))
        for gap in (4, 5, 5):
            for _ in range(gap-1):
                block = multiply(block, ordinary)
            block = multiply(block, marked)
        (a, b), (c, d) = block
        assert u > max(a, d) and (u-a)*(u-d) >= b*c
        for value in (left, right):
            x = F(value, 1000)
            i, n = x.numerator, x.denominator
            assert u**(2*n)*ell**(3*n)*x**(14*i)*(1-x)**(14*(n-i)) < z**(28*i)
    assert start == 500
    print('13 rational rectangles, 26 exponent endpoints verified')


def check_cut_formula():
    # Independently test the exact worst cut deficiency for every local core
    # colouring of two 3-cycles, two contacts on each cycle, all identifications.
    for order in permutations(range(3)):
        circles = (list(range(3)), list(order))
        for marks_a in combinations(range(3), 2):
            for marks_b in combinations(range(3), 2):
                marked = (marks_a, marks_b)
                for core in product(range(2), repeat=3):
                    types = []
                    transitions = 0
                    for circle, marks in zip(circles, marked):
                        for k, u in enumerate(circle):
                            pair = (core[u], core[circle[(k+1)%3]])
                            transitions += pair[0] != pair[1]
                            if k in marks:
                                types.append(pair)
                    best = -100
                    for bits in product(range(2), repeat=len(types)):
                        cost = transitions + 2*sum(a == b and a != t for (a, b), t in zip(types, bits))
                        best = max(best, min(sum(bits), len(bits)-sum(bits))-cost)
                    d = len(types)
                    assert best == min(d//2, d-types.count((0, 0)), d-types.count((1, 1)))-transitions
    print('3-core cut identity verified for all circle orders, labelings, and marked-gap sets')


if __name__ == '__main__':
    check_rows()
    check_cut_formula()
