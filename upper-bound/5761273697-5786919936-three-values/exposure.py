"""Finite-population prefix tilts for the nested D, O, M exposures."""
from fractions import Fraction as F
from functools import cache
from math import ceil, floor


def exact_exposure(enclosed_log):
    """Build the (v,z,alpha,t_D,t_A) hook for the shared period-seven verifier."""

    @cache
    def log_interval(x):
        low, high = enclosed_log(x)
        return F(floor(low*10**18),10**18), F(ceil(high*10**18),10**18)

    def L(w,t):
        assert 0 <= t < 1-w
        return (1-w-t)/((1-t)*(1-w))

    def integral(hi,lo,t):
        assert 0 <= lo <= hi < 1 and 0 <= t < 1-hi
        if hi == lo or not t:
            return F(0)
        # I_hi-I_lo. The common log(1-t) terms cancel exactly.
        return ((1-lo)*log_interval(1-t/(1-lo))[1]
                -(1-hi)*log_interval(1-t/(1-hi))[0])

    @cache
    def exposure(v,z,lower,td,ta):
        assert 0 <= v <= z < 1 and 0 <= lower <= 1-v
        w = min(z,v+lower)
        to = F(21,200) if td or ta else F(0)
        all_step = L(v,ta)
        ordinary_step = L(w,to)/L(v,to)
        double_step = L(z,td)/L(w,td)
        single = (1-v)*all_step
        double = (1-z)*all_step*ordinary_step*double_step
        ordinary = ((1-v-lower)/(1-v))*ordinary_step
        cost = integral(v,F(0),ta)+integral(w,v,to)+integral(z,w,td)
        assert 0 < double <= single <= 1 and 0 <= ordinary <= 1 and cost >= 0
        return single,double,ordinary,cost

    return exposure
