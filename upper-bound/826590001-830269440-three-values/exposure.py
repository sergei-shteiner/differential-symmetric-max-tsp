"""Finite-population discounts for three nested forbidden sets of zero checkers."""
from fractions import Fraction


def nested_exposure(v, z, lower, td, ta):
    j, k = v/(1-v), z/(1-z)
    # The weakest forbidden mass is v, the strongest z. Capping the middle
    # slope at k separates the three nonnegative prefix-square penalties.
    ordinary = (1-v-lower)/(1-v)
    extra = min(k-j, (v+lower)/(1-v-lower)-j) if ordinary else k-j
    assert 0 <= extra <= k-j
    middle_tilt = Fraction(21, 200) if lower else 0
    single = (1-v)/(1+j*ta)
    middle_factor = 1+extra*middle_tilt
    double = (1-z)/((1+j*ta)*(1+(k-j-extra)*td)*middle_factor)
    compensation = (j*ta**2 + extra*middle_tilt**2 + (k-j-extra)*td**2)/2
    return single, double, ordinary/middle_factor, compensation
