"""Check the prefix identity used by the ordinary-single depletion bound."""
from fractions import Fraction


def check_prefixes():
    tested = 0
    for n in range(1, 10):
        for forbidden_double in range(n):
            k = Fraction(forbidden_double, n-forbidden_double)
            for forbidden_single in range(forbidden_double+1):
                j = Fraction(forbidden_single, n-forbidden_single)
                for forbidden_ordinary in range(forbidden_single, n+1):
                    q = k-j if forbidden_ordinary == n else min(k, Fraction(forbidden_ordinary, n-forbidden_ordinary))-j
                    assert 0 <= q <= k-j
                    for d in range(n+1):
                        for e in range(d,n+1):
                            for t in range(e,n+1):
                                direct = k*sum(range(d)) + (j+q)*sum(range(d,e)) + j*sum(range(e,t))
                                prefix = j*t*(t-1) + (k-j-q)*d*(d-1) + q*e*(e-1)
                                assert 2*direct == prefix
                                assert j*t + (k-j-q)*d + q*e <= k*n
                                tested += 1
    print(f'Checked all three prefix lengths and the finite remainder in {tested} cases.')


if __name__ == '__main__':
    check_prefixes()
