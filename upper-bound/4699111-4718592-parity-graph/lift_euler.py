"""Finite checks for the deterministic per-role occurrence-cycle proof."""
from fractions import Fraction as F
from itertools import product, permutations


def complete_euler(d):
    # Euler tour of all ordered pairs, including loops.
    next_head = [0] * d
    path = [0]
    walk = []
    while path:
        v = path[-1]
        if next_head[v] < d:
            w = next_head[v]
            next_head[v] += 1
            path.append(w)
        else:
            walk.append(path.pop())
    word = tuple(reversed(walk))[:-1]
    assert set(zip(word, word[1:]+word[:1])) == set(product(range(d), repeat=2))
    return word


def changes(w):
    return sum(a != b for a,b in zip(w, w[1:]+w[:1]))


def main():
    for d in range(1,5):
        circle = complete_euler(d)
        for target in product(range(2), repeat=d):
            tape = tuple(target[i] for i in circle)
            k = sum(target)
            assert changes(tape) == 2*k*(d-k)
            assert 2*k*(d-k) >= d*min(k,d-k)
            if d <= 3:
                for obs in product(range(2), repeat=d*d):
                    mismatch = sum(a != b for a,b in zip(tape,obs))
                    assert changes(tape) <= 2*mismatch + changes(obs)
    # Polarization on a representative monomial. Linearity covers sums.
    xs = list(product((-1,1),repeat=3))
    for X,Y,Z in product(xs,repeat=3):
        multilinear = sum(X[i]*Y[j]*Z[k] for i,j,k in permutations(range(3)))
        rhs = 0
        for a,b,c in xs:
            vec = [a*x+b*y+c*z for x,y,z in zip(X,Y,Z)]
            rhs += a*b*c*vec[0]*vec[1]*vec[2]
        assert 8*multilinear == rhs
    # Avoid an appeal to rounded logarithms in the existence estimates.
    assert (16*3)**4 * 2**128 < 3**96
    assert 3 * 2**32 < 16**23
    B = F(1,2)
    for expected in (20,176):
        B = 16 + 8*B
        assert B == expected
    assert F(1,2) * F(1,2) * F(1,4)**2 / (2*B) == F(1,22528)
    print("Euler pair coverage, local switches, polarization and gap arithmetic passed.")


if __name__ == "__main__":
    main()
