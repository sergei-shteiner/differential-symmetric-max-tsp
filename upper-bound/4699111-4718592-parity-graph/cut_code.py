"""Independent finite tests for matching signatures and local cut-code circles."""
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random


def hamming_transform(initial, penalty):
    scores = initial.copy()
    for i in range((len(scores)-1).bit_length()):
        bit = 1 << i
        for word in range(len(scores)):
            if word & bit:
                other = word ^ bit
                x, y = scores[word], scores[other]
                scores[word] = min(x, y + penalty)
                scores[other] = min(y, x + penalty)
    return scores


def matching_signature(k, private, weights):
    n = k + private
    bad = -10**8

    @cache
    def opt(mask):
        if not mask:
            return 0
        u = (mask & -mask).bit_length()-1
        tail = mask ^ (1<<u)
        best = bad
        for v in range(u+1,n):
            if tail>>v & 1 and (u,v) in weights:
                rest = opt(tail ^ (1<<v))
                if rest != bad:
                    best = max(best, rest + weights[u,v])
        return best

    hidden = ((1<<private)-1) << k
    scores = [opt(hidden | s) for s in range(1<<k)]
    ceiling = max(scores)
    return {s for s,w in enumerate(scores) if w == ceiling and w != bad}


def weighted_tests():
    rng = Random(91034)
    count = nonconstant = 0
    for k, p in ((3,2),(4,2),(5,2),(5,3),(6,2)):
        e = list(combinations(range(k+p),2))
        for trial in range(750):
            weights = {}
            for u,v in e:
                if rng.randrange(4):
                    # In each third graph all feasible signatures earn the
                    # same value; the other graphs have genuine weight gaps.
                    weights[u,v] = (int(u>=k)+int(v>=k) if trial%3==0
                                    else rng.randrange(-2,3))
            if trial%3 == 1 and p == 2 and (k%2 == 0 or k == 3):
                # Price additional edges below a planted degree-tight family.
                # Every selected matching covers both private vertices, so
                # the private endpoint potentials add the same constant.
                planted = (list(combinations(range(3),2)) if k == 3 else
                           [(j,j+1) for j in range(0,k,2)])
                planted.append((k,k+1))
                weights = {(u,v): int(u>=k)+int(v>=k)-rng.randrange(3)
                           for u,v in weights}
                for u,v in planted:
                    weights[u,v]=int(u>=k)+int(v>=k)
            sig = matching_signature(k,p,weights)
            # Either a complementary pair or a balanced even-parity three-bit
            # subspace gives a directly witnessed balanced law.
            has_pair = any(s ^ ((1<<k)-1) in sig for s in sig)
            triangle = k == 3 and {0,3,5,6} <= sig
            if not (has_pair or triangle):
                continue
            d = hamming_transform([0 if s in sig else k+1 for s in range(1<<k)],1)
            assert 4*sum(d) <= k*(1<<k)
            count += 1
            nonconstant += int(trial%3 != 0)
    assert count > 300 and nonconstant > 30, (count, nonconstant)
    return count, nonconstant


def cut_tests(n, cyclic=True):
    edges = list(combinations(range(n),2)); k=len(edges); size=1<<k
    costly = 1000
    current=[costly]*size; current[0]=0
    code={0}
    for v in range(n):
        indexes=[i for i,e in enumerate(edges) if v in e]
        choices=[]
        full=sum(1<<i for i in indexes)
        code |= {x^full for x in tuple(code)}
        for bits in product((0,1),repeat=len(indexes)):
            delta=sum(bit<<i for bit,i in zip(bits,indexes))
            start = 0 if cyclic else 1
            switches=sum(bits[j]!=bits[j-1] for j in range(start,len(bits)))
            choices.append((delta,3*switches))
        new=[costly]*size
        for x,val in enumerate(current):
            if val==costly:
                continue
            for change,price in choices:
                y=x^change
                new[y]=min(new[y],val+price)
        current=new
    assert {w for w,c in enumerate(current) if c==0} == code
    repair = hamming_transform(current,5)
    true = hamming_transform([0 if w in code else costly for w in range(size)],1)
    assert all(0 <= z <= 5*t for z,t in zip(repair,true))
    return Fraction(sum(true),size*k), Fraction(sum(repair),6*size*k)


def quotient_sum(n):
    """Integer min-plus DP on cycle syndromes, using an exact NumPy array."""
    import numpy as np
    edges = list(combinations(range(n),2))
    chords = [e for e in edges if e[0] != 0]
    def syndrome(e):
        u,v = e
        if u != 0:
            return 1 << chords.index(e)
        return sum(1<<i for i,chord in enumerate(chords) if v in chord)
    generators = {syndrome(e): 5 for e in edges}
    for v in range(n):
        mask = 0
        neighbours = [w for w in range(n) if w!=v]
        for w in neighbours[:-1]:
            mask ^= syndrome(tuple(sorted((v,w))))
            generators[mask] = 3
    size = 1 << len(chords)
    index = np.arange(size,dtype=np.int32)
    assert 5*len(edges) < 30000
    cost = np.full(size,30000,dtype=np.int16)
    cost[0] = 0
    for delta, price in generators.items():
        cost = np.minimum(cost, cost[index ^ delta] + price)
    assert int(cost.max()) <= 5*len(edges)
    return int(cost.sum()), size


def main():
    exact, varied = weighted_tests()
    print(f"Balanced optimal matching signatures: {exact}; {varied} from varied edge prices.")
    for n in (3,4,5,6):
        actual, relaxed=cut_tests(n)
        print(f"K{n}: average true distance per input {actual}; circular lower-loss functional {relaxed}.")
        total, size = quotient_sum(n)
        assert cut_tests(n,cyclic=False)[1] == Fraction(total,6*size*comb(n,2))
    total, size = quotient_sum(8)
    assert (total, size) == (41189971, 2097152)
    lifted = Fraction(total,6*size*28)
    assert 1-lifted/56 == Fraction(19688816045,19730006016)
    print(f"K8 path loss per input {lifted}; finite lifted cutoff {1-lifted/56}.")
    q=Fraction(13,6)
    assert q**30 * ((1+q**-5)/2 * (1+q**-3)**2)**48 < 1
    assert 1-Fraction(5,48)/56 == Fraction(2683,2688)


if __name__ == "__main__":
    main()
