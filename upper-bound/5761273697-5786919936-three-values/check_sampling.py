"""Check the prefix bound without logarithms against exact finite populations."""
from fractions import Fraction as F


def shifted_probability(n, forbidden, tilt):
    w = F(forbidden, n)
    return (1-w-tilt)/((1-w)*(1-tilt))


def check_prefixes():
    cases = 0
    for n in range(1, 21):
        for high in range(n):
            for low in range(high+1):
                for proposed in (F(0), F(1,250), F(21,200), F(4,25)):
                    tilt = min(proposed, F(n-high, 2*n))
                    factor = shifted_probability(n,high,tilt)/shifted_probability(n,low,tilt)
                    # exp(N*(I_high-I_low)); all powers are integers.
                    correction = (1-tilt*n/(n-low))**(n-low) / (1-tilt*n/(n-high))**(n-high)
                    observed = F(1)
                    for length in range(n-high+1):
                        assert observed <= correction*factor**(length-1)
                        if length < n-high:
                            i = F(length,n)
                            observed *= shifted_probability(n,high,i)/shifted_probability(n,low,i)
                        cases += 1
    return cases


if __name__ == '__main__':
    print(f'{check_prefixes()} exact finite-population prefix bounds, including the endpoint and empty prefix.')
