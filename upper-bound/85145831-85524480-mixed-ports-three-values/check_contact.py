"""Rebuild the weighted mixed-port certificate, including both exact endpoints."""
from itertools import product

EDGES = [(0,4),(0,6),(1,5),(1,7),(2,5),(2,6),(3,4),(3,7),(4,5)]
HEAVY = {0,1,4,5,8}
MODES = [(1,1,0,0),(0,0,1,1)]
PATHS = [(0,6,2,5,4,3,7,1),(2,6,0,4,5,1,7,3)]


def forests():
    for mask in range(512):
        roots = list(range(8))
        degree = [0]*8
        for i,(u,v) in enumerate(EDGES):
            if not mask >> i & 1:
                continue
            degree[u] += 1
            degree[v] += 1
            while roots[u] != u:
                u = roots[u]
            while roots[v] != v:
                v = roots[v]
            if u == v:
                break
            roots[u] = v
        else:
            if max(degree) <= 2:
                yield mask,degree


def discrepancies(d, mode):
    mismatch = [int(x % 2 != y) for x,y in zip(d,mode)]
    return mismatch[0]+mismatch[2], mismatch[1]+mismatch[3]


def main():
    profiles = 0
    legal = list(forests())
    for mask,degree in legal:
        for d in product(range(3),range(2),range(3),range(2)):
            if any(a+b>2 for a,b in zip(degree,d)):
                continue
            es,er = min(discrepancies(d,mode) for mode in MODES)
            expensive = sum(mask >> i & 1 for i in HEAVY)
            assert 2*expensive + d[0]+d[2]+es <= 9
            assert 2*mask.bit_count() + sum(d)+es+er <= 16
            profiles += 1
    assert profiles == 5303
    for p,m in zip(PATHS, MODES):
        e = [EDGES.index(tuple(sorted(x))) for x in zip(p,p[1:])]
        assert sorted(p) == list(range(8)) and set((p[0],p[-1])) == {i for i,v in enumerate(m) if v}
        assert sum(i in HEAVY for i in e) == 4 and len(e) == 7
    print(f"{profiles} mixed contact states, both coefficient inequalities, two spanning paths")
    return legal


if __name__ == '__main__':
    main()
