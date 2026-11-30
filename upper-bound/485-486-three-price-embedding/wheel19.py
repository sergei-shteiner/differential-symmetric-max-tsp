"""Exact certificate for the 19/3 single-circle amplifier. Python standard library."""
from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '497-498-alternating-wheel'))
from gap_wheel_certificate import log_bounds

GAPS = (5, 5, 6)
BETA = F(1, 50)
# Endpoints, regime, j=8h, t,y,z,v, last three vector entries (millionths),
# and the upper bound for the period matrix (billionths).
ROWS = (
    (1, 10000, 1, 1000, 'plain', 8, 344506, 17669, 165530, 1000000, 2520054, 1000000, 2520054, 1000853561),
    (1, 1000, 1, 100, 'plain', 8, 429291, 55745, 238371, 1000000, 2969212, 1000000, 2969212, 1007549484),
    (1, 100, 1, 10, 'plain', 8, 529249, 177756, 337842, 1000000, 3662152, 1000000, 3662152, 1069097992),
    (1, 10, 1, 4, 'plain', 8, 620404, 452001, 446750, 1000000, 4350909, 1000000, 4350909, 1465186710),
    (1, 4, 8, 25, 'plain', 8, 653900, 621378, 496322, 1000000, 4551520, 1000000, 4551520, 1995864441),
    (8, 25, 39, 100, 'plain', 7, 679507, 731734, 577039, 1000000, 3552200, 1000000, 3552200, 2422878592),
    (39, 100, 43, 100, 'low', 3, 723959, 827178, 809569, 562315, 1483685, 1000000, 1483685, 2875190287),
    (39, 100, 43, 100, 'high', 3, 711508, 823656, 805669, 1000000, 1522247, 1000000, 1522247, 2430707299),
    (43, 100, 9, 20, 'low', 2, 730678, 881914, 871418, 517053, 1288123, 1000000, 1288123, 3124548722),
    (43, 100, 9, 20, 'high', 2, 716110, 879026, 868138, 1000000, 1314124, 1000000, 1314124, 2544277554),
    (9, 20, 1, 2, 'low', 0, 737998, 949202, 991272, 474194, 955743, 1000000, 955743, 3382579864),
    (9, 20, 19, 40, 'high', 1, 719196, 922632, 930653, 1000000, 1127999, 1000000, 1127999, 2616393642),
    (19, 40, 1, 2, 'high', 0, 721173, 973522, 996590, 1000000, 977221, 1000000, 977221, 2704162643),
)


def matrices(t, z, j, gamma):
    u = t**8
    direct = ((1, z*u*gamma), (u*gamma, z))
    marked = ((1, z*t**(8-j)), (t**(8-j), z/t**j))
    contact, adjacent, ordinary = [[[0]*4 for _ in range(4)] for _ in range(3)]
    for i in range(4):
        a, b = divmod(i, 2)
        for c in (0, 1):
            dest = 2*b+c
            contact[i][dest] = marked[b][c]
            adjacent[i][dest] = direct[b][c]
            if a == b or b == c:
                ordinary[i][dest] = direct[b][c]
    return contact, adjacent, ordinary


def transfer(row):
    na, da, nb, db, mode, j, ti, yi, zi, vi, *witness = row
    a, b = F(na, da), F(nb, db)
    t, y, z, v = [F(x, 10**6) for x in (ti, yi, zi, vi)]
    vec = [F(1)] + [F(x, 10**6) for x in witness[:3]]
    bound = F(witness[3], 10**9)
    assert 0 < a < b <= F(1, 2) and min(vec) > 0 and y > 0 and z > 0 and bound > 0
    assert mode in ('low', 'high', 'plain') and 0 <= j <= 8 and 0 < t < 1
    assert 0 < v <= 1 and (mode == 'low' or v == 1)
    gamma = (1-2*BETA)**2 if mode == 'high' else 1
    contact, adjacent, ordinary = matrices(t, z, j, gamma)
    word = [matrix for gap in GAPS for matrix in [contact, adjacent]+[ordinary]*(gap-2)]
    # Rightmost matrix acts first on a column vector, with cyclic trace closing
    # the last pair of checker colours to the first pair.
    image = vec
    for matrix in reversed(word):
        image = [sum(entry*weight for entry, weight in zip(line, image)) for line in matrix]
    assert all(value <= bound*weight for value, weight in zip(image, vec))
    m, d, u = sum(GAPS), len(GAPS), t**8
    ends = []
    for x in (a, b):
        terms = [(F(1,m), bound), (-F((8-j)*d, 16*m), u),
                 (F(1,2), 1+2*u*v*y+y*y), (-x, z*y),
                 (x, x), (1-x, 1-x), (-BETA, v)]
        ends.append(sum(max(coef*lim for lim in log_bounds(base)) for coef, base in terms))
    assert max(ends) < -F(1, 25000)
    return a, b, mode, max(ends)


def check_cyclic_word():
    """Independently enumerate all 65,536 checker colourings of one period."""
    t, z, j, gamma = F(1, 2), F(3, 2), 3, F(2, 3)
    scale = 768
    length = sum(GAPS)
    marked = [i in (0, 5, 10) for i in range(length)]
    a = ((1, z*t**8*gamma), (t**8*gamma, z))
    b = ((1, z*t**(8-j)), (t**(8-j), z/t**j))
    def scaled_integer(value):
        result = scale*value
        assert result.denominator == 1
        return result.numerator

    weights = [tuple(tuple(scaled_integer(entry) for entry in line) for line in (b if mark else a))
               for mark in marked]
    direct = 0
    for colours in product((0, 1), repeat=length):
        weight = 1
        for i in range(length):
            u, v, w = colours[i-1], colours[i], colours[(i+1) % length]
            if not marked[i-1] and not marked[i] and u == w and u != v:
                weight = 0
                break
            weight *= weights[i][v][w]
        direct += weight
    contact, adjacent, ordinary = matrices(t, z, j, gamma)
    word = [m for gap in GAPS for m in [contact, adjacent]+[ordinary]*(gap-2)]
    word = [[[scaled_integer(value) for value in line] for line in matrix] for matrix in word]
    trace = 0
    for start in range(4):
        column = [int(start == i) for i in range(4)]
        for matrix in reversed(word):
            column = [sum(x*y for x, y in zip(line, column)) for line in matrix]
        trace += column[start]
    assert trace == direct


def main():
    check_cyclic_word()
    rows = [transfer(row) for row in ROWS]
    for target in ('low', 'high'):
        point = F(1, 10000)
        for a, b, mode, _ in rows:
            if mode in (target, 'plain'):
                assert point == a
                point = b
        assert point == F(1, 2)
    assert F(1)-F(1, 2*(8*(3*(len(GAPS)+3*F(sum(GAPS),2))/len(GAPS))+27)) == F(485,486)
    print(f'{len(rows)} rational matrix bounds; {2*len(rows)} entropy endpoints; '
          f'largest upper bound rounded up: {ceil(10**6*max(row[-1] for row in rows))}/1000000; '
          'differential ceiling 485/486')

if __name__ == '__main__':
    main()
