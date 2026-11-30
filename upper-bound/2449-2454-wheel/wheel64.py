"""Exact certificates for all cut-density intervals in the 32/5 wheel."""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "497-498-alternating-wheel"))
from gap_wheel_certificate import log_bounds, multiply

# Endpoint fractions, matching regime, k=4h; then t, y, z, v and the
# witness-vector second coordinate in millionths, and L in billionths.
ROWS = (
    (1,10000,1,1000,'plain',4,117110,17623,167505,1000000,1467592,1001377790),
    (1,1000,1,100,'plain',4,183086,55834,241680,1000000,1794914,1012622196),
    (1,100,1,10,'plain',4,278701,177801,341197,1000000,2366523,1117899163),
    (1,10,1,4,'plain',4,381996,452258,448885,1000000,3121158,1886026463),
    (1,4,39,100,'plain',3,459691,674276,617043,1000000,2170761,3426351066),
    (39,100,43,100,'low',2,512856,828622,758053,474600,1623778,6152891223),
    (39,100,43,100,'high',2,492170,824713,750464,1000000,1660867,4533673354),
    (43,100,9,20,'low',1,528441,882928,870931,416886,1221850,6862515260),
    (43,100,9,20,'high',1,504023,879518,866925,1000000,1237245,4683849702),
    (9,20,1,2,'low',0,537568,949655,991673,386789,955172,7810519942),
    (9,20,37,80,'high',1,504676,910808,870921,1000000,1274115,4979107993),
    (37,80,19,40,'high',0,511067,935332,991917,1000000,943343,4899250434),
    (19,40,1,2,'high',0,510832,973640,996772,1000000,976974,5202272055),
)
GAPS = (6, 5, 6, 5, 5)
BETA = F(1, 64)


def verify(row):
    a, b, c, d, mode, k, *scaled = row
    left, right = F(a,b), F(c,d)
    t, y, z, tilt, vector = (F(n,10**6) for n in scaled[:-1])
    bound = F(scaled[-1],10**9)
    u = t**4
    assert mode in ('plain','low','high') and 0 < left < right <= F(1,2)
    assert 0 <= k <= 4 and 0 < t < 1 and min(y,z,vector,bound) > 0
    assert 0 < tilt <= 1 and (mode == 'low' or tilt == 1)
    gamma = (1-2*BETA)**2 if mode == 'high' else 1
    ordinary = [[1,z*u*gamma],[u*gamma,z]]
    marked = [[1,z*t**(4-k)],[t**(4-k),z/t**k]]
    period = [[1,0],[0,1]]
    for gap in GAPS:
        period = multiply(period, marked)
        for _ in range(gap - 1):
            period = multiply(period, ordinary)
    assert period[0][0]+vector*period[0][1] <= bound
    assert period[1][0]+vector*period[1][1] <= vector*bound

    m, contacts = sum(GAPS), len(GAPS)
    results = []
    for x in (left, right):
        terms = [(F(1,m),bound), (-F((4-k)*contacts, 8*m),u),
                 (F(1,2),1+2*u*tilt*y+y*y), (-x,z*y),
                 (x,x), (1-x,1-x), (-BETA,tilt)]
        results.append(sum(max(power*tick for tick in log_bounds(base))
                           for power,base in terms))
    assert max(results) < -F(1,20000)
    return left,right,mode,max(results)


def main():
    rows = [verify(row) for row in ROWS]
    for specific in ('low','high'):
        point = F(1,10000)
        for a,b,mode,_ in rows:
            if mode in ('plain',specific):
                assert a == point
                point = b
        assert point == F(1,2)
    print(f'{len(rows)} matrix witnesses, {2*len(rows)} endpoint bounds; '
          f'largest upper bound rounded up: {ceil(10**6*max(row[3] for row in rows))}/1000000')


if __name__ == '__main__':
    main()
