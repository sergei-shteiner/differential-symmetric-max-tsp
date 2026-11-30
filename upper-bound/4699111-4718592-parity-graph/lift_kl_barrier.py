"""Integral certificates for both thresholds in the affine information bound."""
from fractions import Fraction as F
from itertools import product


def main():
    # 16 h(1/16)=log R.
    R = F(16**16,15**15)
    assert R**3 > 2**16
    assert R**112 > 2**600
    # 1/32 < log(32/31) follows from log(1+x)>x/(1+x).
    # Lower bound 8*(h(1/8)-1/32) by log Q.
    Q = F(8**8, 7**7) * F(31,32)**8
    assert Q**3 > 2**8
    assert Q**9 > 2**35
    rows = [(a,b,a^b) for a,b in product(range(2),repeat=2)]
    assert all(sum(col)==2 for col in zip(*rows))
    assert all(not (a^b^c) for a,b,c in rows)
    print("Both entropy thresholds and exact parity discrepancy verified.")


if __name__ == "__main__":
    main()
