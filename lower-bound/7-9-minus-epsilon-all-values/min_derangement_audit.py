"""Exact edge probabilities for the centred minimum-tour construction."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import defaultdict


def types(n, first=2):
    if n == 0:
        yield []
    for x in range(first, n+1):
        for rest in types(n-x, x):
            yield [x]+rest


def options(cycle, mode):
    s = len(cycle)
    if not s % 2:
        yield [cycle[i:i+2] for i in range(0, s, 2)], F(1)
        return
    for i in range(s):
        word = cycle[i:] + cycle[:i]
        if mode == 1:
            paths = [word[:1], *[word[j:j+2] for j in range(1, s, 2)]]
        else:
            paths = [word[:3], *[word[j:j+2] for j in range(3, s, 2)]]
        yield paths, F(1,s)


def check(sizes):
    n = sum(sizes)
    cycles, odd = [], []
    lo = 0
    for size in sizes:
        if size % 2:
            odd.append(len(cycles))
        cycles.append(list(range(lo, lo+size)))
        lo += size
    joins = defaultdict(F)
    probability = F()
    for signs in product((1,-1), repeat=(len(odd)+1)//2):
        weight = F(1, 2**(len(odd)//2))
        modes = [0]*len(cycles)
        for i, c in enumerate(odd):
            modes[c] = signs[i//2]*(-1 if i%2 else 1)
        if n%2:
            a = F(n-1, 2*(n-2))
            weight *= a if signs[-1] == 1 else 1-a
        for outcomes in product(*[list(options(c,m)) for c,m in zip(cycles,modes)]):
            paths = []
            event = weight
            for part, chance in outcomes:
                paths.extend(part)
                event *= chance
            probability += event
            p = len(paths)
            assert p >= 2
            numerator = defaultdict(int)
            for first, second in combinations(paths,2):
                for u in (first[0], first[-1]):
                    for v in (second[0], second[-1]):
                        numerator[min(u,v),max(u,v)] += 1
            if n <= 7:
                counts = defaultdict(int)
                total = 0
                for tail in permutations(range(1,p)):
                    order = (0,*tail)
                    for bits in product((0,1),repeat=p):
                        oriented = [paths[i][::(-1 if bits[i] else 1)] for i in order]
                        total += 1
                        assert sorted(sum(oriented,[])) == list(range(n))
                        for i,path in enumerate(oriented):
                            u,v=path[-1],oriented[(i+1)%p][0]
                            counts[min(u,v),max(u,v)] += 1
                assert counts.keys() == numerator.keys()
                assert all(2*(p-1)*count == total*numerator[e] for e,count in counts.items())
            for e, amount in numerator.items():
                joins[e] += event * F(amount,2*(p-1))
    assert probability == 1
    assert max(joins.values()) <= F(1,n-2)


def fixed_centres(sizes):
    n = sum(sizes)
    odd = sum(x % 2 for x in sizes)
    index = [sum(sizes[:j]) for j, size in enumerate(sizes) if size % 2]
    mass = 0
    moments = defaultdict(int)
    for signs in product([False,True],repeat=odd):
        q = [1]*n
        for pivot,near in zip(index,signs):
            q[pivot] = 2*near
        paths, rem = divmod(sum(q),2)
        assert rem == 0 and paths >= 2
        mass += 2*(paths-1)
        for i,j in combinations(range(n),2):
            moments[i,j] += q[i]*q[j]
    assert mass == (n-2)*2**odd
    assert all(value*(n-2) == mass for value in moments.values())


if __name__ == "__main__":
    partitions = [t for n in range(4,13) for t in types(n)]
    for t in partitions:
        check(t)
        fixed_centres(t)
    print(f"Verified {len(partitions)} derangement cycle types through 12 vertices.")
