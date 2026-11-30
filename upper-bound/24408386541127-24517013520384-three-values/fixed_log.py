"""An exact rational enclosure for log, with integer arithmetic on a binary grid."""
from fractions import Fraction
from functools import cache

BITS = 112
SCALE = 1 << BITS
TERMS = 30


def ceildiv(n, d):
    return -(-n // d)


def unit_log(a, b):
    """Bound SCALE*log(a/b) for 1 ≤ a/b ≤ 2, returning integer endpoints."""
    assert 0 < b <= a <= 2*b
    if a == b:
        return 0, 0
    # h=(a-b)/(a+b), represented by its lower and upper grid points.
    numerator = (a-b) * SCALE
    t_lo, t_hi = numerator//(a+b), ceildiv(numerator, a+b)
    sq_lo = t_lo*t_lo >> BITS
    sq_hi = ceildiv(t_hi*t_hi, SCALE)
    low = high = 0
    p_lo, p_hi = t_lo, t_hi
    for j in range(1, 2*TERMS, 2):
        low += p_lo//j
        high += ceildiv(p_hi, j)
        p_lo = p_lo*sq_lo >> BITS
        p_hi = ceildiv(p_hi*sq_hi, SCALE)
    # The atanh tail after x^(2N-1)/(2N-1) is bounded by
    # x^(2N+1)/((2N+1)*(1-x²)); here x≤1/3, hence 1/(1-x²)≤9/8.
    first_omitted = 2*TERMS+1
    tail = ceildiv(18*SCALE, 8*first_omitted*3**first_omitted)
    return 2*low, 2*high+tail


LOG_TWO = unit_log(2, 1)


@cache
def enclosed_log(x):
    """Return exact Fraction endpoints for the natural log of a positive rational."""
    assert x > 0
    a, b = x.numerator, x.denominator
    k = a.bit_length() - b.bit_length()
    if k >= 0:
        b <<= k
    else:
        a <<= -k
    if a < b:
        a *= 2
        k -= 1
    lo, hi = unit_log(a, b)
    if k >= 0:
        lo, hi = lo+k*LOG_TWO[0], hi+k*LOG_TWO[1]
    else:
        lo, hi = lo+k*LOG_TWO[1], hi+k*LOG_TWO[0]
    return Fraction(lo,SCALE), Fraction(hi,SCALE)
