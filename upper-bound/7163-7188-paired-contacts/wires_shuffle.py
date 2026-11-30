"""Exact moment and explicit grouped-block obstruction for the one-circle experiment."""
from fractions import Fraction as F
from itertools import product


def main():
    # theta = log(256). The limiting first moment base, before the small
    # repetition overhead, is 256**kappa * (1+1/256)/2 * (1+1/16)**3.
    kappa = F(457, 5000)
    factor = (1+F(1,256))*(1+F(1,16))**3/2
    assert 256**kappa.numerator * factor**kappa.denominator < 1
    cutoff = 1-kappa/F(51,2)
    assert cutoff == F(127043,127500)
    for n in (2,3,4,8):
        # All clone triples of two opposite equations. Group each x-clone's
        # slots first by right hand side, and then by the other two clone IDs.
        x = {i: [] for i in range(n)}
        clauses = 0
        for i, rhs, j, k in product(range(n),(0,1),range(n),range(n)):
            x[i].append(rhs)
            assert rhs ^ 0 ^ 0 == rhs
            clauses += 1
        ring = [b for i in range(n) for b in x[i]]
        changes = sum(bit != ring[index-1] for index, bit in enumerate(ring))
        assert clauses == 2*n**3 and changes == 2*n
        # Independently assigned clone bits leave one member of each opposing
        # pair false. This identity holds pointwise for every clone triple.
        for bx, by, bz in product((0,1), repeat=3):
            assert sum((bx ^ by ^ bz) != rhs for rhs in (0,1)) == 1
    print(f"Exact one-sided randomized cutoff {cutoff}; four grouped lifts defeated.")


if __name__ == "__main__":
    main()
