"""Exact rational certificate for seven-gap rails at circle cost 67/100."""
from fractions import Fraction as F
from functools import cache
from direct_contracted import multiply
from transfer_split_medium_rows import ROWS as SEVEN
from transfer_split_eight_rows import ROWS as EIGHT

CUT = F(1, 10**12)


def log_mantissa(x):
    assert 1 <= x <= 2
    # Snap outwards to dyadics before the atanh series.
    scale = 2**85
    a = F(x*scale).__floor__()
    b = F(x*scale).__ceil__()

    def bounds(m):
        t = (F(m, scale) - 1) / (F(m, scale) + 1)
        t2 = t*t
        power = t
        total = F(0)
        for i in range(32):
            total += power / (2*i+1)
            power *= t2
        return 2*total, 2*total+2*power/(65*(1-t2))

    return bounds(a)[0], bounds(b)[1]


@cache
def log_bounds(x):
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2)**k:
        k -= 1
    l, u = log_mantissa(x / F(2)**k)
    l2, u2 = log_mantissa(F(2))
    return l + k*(l2 if k >= 0 else u2), u + k*(u2 if k >= 0 else l2)


def check(spacing, circle_cost, kappa, rows):
    # For both parameter sets, 4(2e/kappa)^kappa < 32 follows from
    # e<3, kappa >= 3/4 and kappa<1; exponentiate the remaining inequality.
    assert F(3,4) <= kappa < 1
    assert 32**kappa.denominator * CUT**(kappa.denominator-kappa.numerator) < 1
    where = CUT
    for row in rows:
        left, right, z, ell, mu, p, upper = map(F, row)
        assert left == where and right > left
        assert z > 0 and ell >= 1 and mu >= 1 and p > 0
        assert p**circle_cost.denominator * (ell*mu)**circle_cost.numerator >= 1
        a = ((1, p*z), (p,z))
        b = ((1,p*z*mu),(p*mu,z*mu))
        block = ((1,0),(0,1))
        for _ in range(spacing-1):
            block = multiply(block, a)
        (a11,a12),(a21,a22) = multiply(block,b)
        assert upper > max(a11,a22) and (upper-a11)*(upper-a22) >= a12*a21
        for x in (left,right):
            hi = ((2*log_bounds(upper)[1]+log_bounds(ell)[1])/spacing
                  -2*x*log_bounds(z)[0] + x*log_bounds(x)[1]
                  +(1-x)*log_bounds(1-x)[1])
            assert hi < 0, (x,float(hi))
        where = right
    assert where == F(1,2)
    print(f"spacing={spacing}, c={circle_cost}: {len(rows)} rational intervals, {2*len(rows)} strict entropy endpoints, and the small-cut bound checked.")


if __name__ == "__main__":
    check(7, F(67,100), F(100,119), SEVEN)
    c = F(599,1000)
    check(8, c, 2/(1+7*(2*c-1)), EIGHT)
