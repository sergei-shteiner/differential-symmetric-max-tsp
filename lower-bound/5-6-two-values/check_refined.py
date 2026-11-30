"""Independent constructive test of the clean-gap bounds and the 5/6 transfer.

Cycle edges on the given core have arbitrary bits. The completion is tested
with adversarial zero prices on all unspecified pairs other than C-C and C-B.
The result for extra high edges follows by monotonicity of the construction's
required lower bound when the original core bits are kept fixed.
"""
from random import Random


def arcs(tour):
    return [(v, tour[(i+1) % len(tour)]) for i, v in enumerate(tour)]


def score(tour, high):
    assert len(set(tour)) == len(tour)
    return sum(high(u,v) for u,v in arcs(tour))


def insert_groups(tour, gaps):
    out = []
    for i, v in enumerate(tour):
        out.append(v)
        out.extend(gaps.get(i, []))
    return out


def clean(tour, clique, bad, high):
    if not clique:
        return list(tour)
    available = [i for i,(u,v) in enumerate(arcs(tour))
                 if u not in bad and v not in bad and not high(u,v)]
    if not available:
        return insert_groups(tour, {0: clique})
    groups = {i: [v] for i,v in zip(available,clique)}
    groups[available[0]].extend(clique[len(groups):])
    return insert_groups(tour,groups)


def append_block(tour, block):
    return list(tour) + list(block)


def fixture(s, a_mask, high_mask, c):
    bad = {i for i in range(s) if (a_mask >> i)&1}
    core = list(range(s))
    clique = list(range(s,s+c))
    a = len(bad)
    assert a <= c
    n = s+c
    high_arcs = {frozenset((u,v)) for i,(u,v) in enumerate(arcs(core)) if (high_mask >> i)&1}
    def high(u,v):
        if u>=s or v>=s:
            return u not in bad and v not in bad
        return frozenset((u,v)) in high_arcs
    q = score(core,high)
    P = q+2*c
    d = sum((u in bad)+(v in bad) for u,v in arcs(core) if high(u,v))
    current = clean(core,clique,bad,high)
    base = score(current,high)
    assert base >= min(P,n-2*a+d)-2

    z = {v for v in bad if not high(core[v-1],v) and not high(v,core[(v+1)%s])}
    def without(omit):
        remaining = [v for v in core if v not in omit]
        if len(remaining)>=3:
            partial_tour = clean(remaining,clique,bad-omit,high)
            full = append_block(partial_tour, sorted(omit))
        else:
            # There are at most two B vertices. For n>=6 we necessarily
            # have c>=|B|, apart from the trivial a=c=0 case (s<=2).
            good = [v for v in core if v not in bad]
            if len(good)>c or len(good)+c<3:
                assert n<=5
                return None
            full = []
            for i,v in enumerate(clique):
                full.append(v)
                if i<len(good):
                    full.append(good[i])
            full = append_block(full, sorted(bad))
        assert sorted(full) == list(range(n))
        return score(full,high)
    removed_all = without(bad)
    if removed_all is not None:
        assert removed_all >= min(P-d,n-a)-1
        assert 2*max(base,removed_all) >= min(2*P,2*(n-a),P+n-2*a)-4
    removed_zero = without(z)
    if removed_zero is not None:
        assert removed_zero >= min(P,n-a)-3
    return n


def thresholds():
    # m<=c-a+2 and M-m=D. Eliminate all integer variables except
    # a and m; using the smallest possible c is worst for the P branch.
    for delta in range(77,211):
        for m in range(45):
            for a in range(12):
                c = max(a, m+a-2)
                M = m+delta
                assert 81*(6*M+2*c-14)>=7*(67*M+14*m)
                if delta>=138:
                    assert 6*(6*M+2*c-21)>=7*(5*M+m)
                assert 7*6*M+12*(4*M+m+a+3)+(13*M+2*m-12*a-32)>=67*M+14*m
                assert (4*M+m+a+3)+(M-a-3)==5*M+m


if __name__ == '__main__':
    thresholds()
    count = 0
    for s in range(3,8):
        for am in range(1<<s):
            a = am.bit_count()
            for hm in range(1<<s):
                for c in sorted({a,max(a,s//2),max(a,s),max(a,s+1)}):
                    fixture(s,am,hm,c)
                    count += 1
    random = Random(538141)
    largest = 0
    for _ in range(400):
        s = random.randrange(8,70)
        am, hm = random.getrandbits(s), random.getrandbits(s)
        c = random.randrange(am.bit_count(),s+10)
        largest = max(largest,fixture(s,am,hm,c))
    print(f"{count} exhaustive labelled core patterns and clique sizes; 400 larger "
          f"constructions through {largest} cities; 67/81 and 5/6 threshold checks passed.")
