"""Exact arithmetic for the ordinary and patched clipped tours."""
from fractions import Fraction as F
from math import isqrt


ALPHA = F(4, 5)
K = F(63, 2)


def guarantee(n, eta):
    theta_limit = 4*ALPHA-3+3*eta
    d = isqrt(int(4*(1-ALPHA)*theta_limit*n/ALPHA))
    if n < 21 or n <= 3+2*d or not d:
        return None
    loss = 3*(1-eta)/(4*(n-3)) + F(123, 4*(n+12))
    assert loss <= K/n
    theta = theta_limit+4*K/n
    sigma = F(d+1,n-3-2*d)
    beta = F(4*(n-1),d*(n-3))
    if theta*beta >= 1:
        return None
    r = (ALPHA*(1-sigma)-theta*beta)/(1-theta*beta)
    if not (0 <= r <= 1 and (1-sigma)/4 >= (1-r)*beta):
        return None
    assert r+(1-r)*theta*beta == ALPHA*(1-sigma)
    assert ALPHA-r == (ALPHA*sigma + (1-ALPHA)*theta*beta)/(1-theta*beta)
    # Normalize H=1. The checks include both intersection slopes,
    # an independent evaluation of the cover losses, and all breakpoints.
    points = {F(0), F(1), min(theta,1), min(theta/2,1), min((1+theta)/2,1)}
    for mu in points:
        patch = F(3,4)*(1-eta)*(1-F(1,n-3))+mu/4-F(123,4*(n+12))
        bounded = ALPHA + (mu-theta)/4
        assert patch >= bounded
        A = (1-sigma)*max(ALPHA,patch,mu)
        assert A >= r+(1-r)*beta*mu
    return d, theta, r


if __name__ == '__main__':
    count = 0
    for eta in (F(1,1000), F(1,100), F(1,12), F(1,5)):
        for n in list(range(21,2400,3))+[10000,100000,1000000,10**9]:
            count += guarantee(n,eta) is not None
    d, theta, million = guarantee(10**6,F(1,1000))
    assert (d,theta,million) == (450,F(101563,500000),F(452903676723740289,566642085507490289))
    print(f'{count} admissible finite patching bounds; n=1000000, eta=1/1000, '
          f'd={d}, theta={theta}, ratio={million} ({100*float(million):.10f}%).')
