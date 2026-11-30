"""Finite tests of threshold recognition, weighted port lifting and the comparator."""
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random


def edge(u, v):
    return min(u,v), max(u,v)


def joins(tour):
    return tuple(edge(v,tour[i-1]) for i,v in enumerate(tour))


@lru_cache(maxsize=None)
def tours(n):
    return [(0,*p) for p in permutations(range(1,n)) if p[0]<p[-1]]


def sizes(weight, n, threshold):
    """Cardinalities of the first side over all feasible two-colourings."""
    adj = [[] for _ in range(n)]
    for (u,v), w in weight.items():
        if w != threshold:
            parity = int(w>threshold)
            adj[u].append((v,parity))
            adj[v].append((u,parity))
    colours = {}
    possible = {0}
    for v in range(n):
        if v in colours:
            continue
        todo = [v]
        colours[v] = 0
        parts = [0,0]
        while todo:
            u = todo.pop()
            parts[colours[u]] += 1
            for z, parity in adj[u]:
                target = colours[u]^parity
                if z in colours and colours[z] != target:
                    return set()
                if z not in colours:
                    colours[z] = target
                    todo.append(z)
        possible = {k+t for k in possible for t in parts}
    return possible


def check_recognition():
    count = 0
    for n in (3,4):
        pairs = list(combinations(range(n),2))
        for values in product((-2,0,2),repeat=len(pairs)):
            weight = dict(zip(pairs,values))
            for t in range(-3,4):
                valid = set()
                for bits in product(range(2),repeat=n):
                    if all(w==t or (bits[u]!=bits[v])==(w>t) for (u,v),w in weight.items()):
                        valid.add(sum(bits))
                assert sizes(weight,n,t)==valid
                count += 1
    return count


def normalize(tour, c):
    order = list(tour)
    while True:
        links = [edge(v,order[(i+1)%len(order)]) for i,v in enumerate(order)]
        xx = next((i for i,(u,_) in enumerate(links) if u>=c),None)
        cc = next((i for i,(_,v) in enumerate(links) if v<c),None)
        if xx is None or cc is None:
            return order
        i,j = sorted((xx,cc))
        other = order[:i+1]+order[i+1:j+1][::-1]+order[j+1:]
        assert {e for e in joins(order) if e[0]<c<=e[1]} <= set(joins(other))
        order = other


def price(tour, cost):
    return sum(cost[e] for e in joins(tour))


def contract(order, c):
    start = next(i for i,v in enumerate(order) if v<c)
    runs = []
    for v in order[start:]+order[:start]:
        if v>=c and runs[-1][-1]>=c:
            runs[-1].append(v)
        else:
            runs.append([v])
    blocks = sorted(runs,key=lambda p:p[0]>=c)
    path = [blocks.index(p) for p in runs]
    ports = {}
    for i, j in enumerate(path):
        if len(blocks[j])>1:
            ports[j] = {path[i-1]:blocks[j][0],path[(i+1)%len(path)]:blocks[j][-1]}
    return blocks, path, ports


def orient(order, blocks, ports, demanded):
    full = []
    for i,j in enumerate(order):
        segment = blocks[j]
        prev, nxt = order[i-1], order[(i+1)%len(order)]
        if j in ports:
            first = ports[j][prev] if edge(j,prev) in demanded else None
            last = ports[j][nxt] if edge(j,nxt) in demanded else None
            if first == segment[-1] or last == segment[0]:
                segment = segment[::-1]
            assert first is None or first==segment[0]
            assert last is None or last==segment[-1]
        full += segment
    assert sorted(full)==list(range(len(full)))
    return full


def check_fixture(n, c, mode, rng):
    # For c<=n/2 the general two-sided theorem is used. For c>n/2 the
    # zero majority-side clique remains uncontracted at arbitrary deficit.
    values = {}
    for u,v in combinations(range(n),2):
        if u<c<=v:
            values[u,v] = rng.randrange(2) if mode=='binary' else rng.randrange(32)
        elif v<c and c>n-c:
            values[u,v] = 0
        else:
            values[u,v] = -rng.randrange(6 if mode=='binary' else 41)
    candidates = tours(n)
    scores = [price(t,values) for t in candidates]
    M, m = max(scores), min(scores)
    opt = normalize(candidates[scores.index(M)], c)
    assert price(opt,values)==M
    blocks, contracted, ports = contract(opt,c)
    N = len(blocks)
    f = sum(values[e] for e in joins(opt) if e[0]>=c)
    assert N==n-max(n-2*c,0)
    if N-c==1 or N<3:
        if c==n-1:
            assert M==sum(sorted((values[u,c] for u in range(c)),reverse=True)[:2])
        return 0,0
    h = {}
    for i,j in combinations(range(N),2):
        accepted = i<c<=j and (j not in ports or i in ports[j])
        h[i,j] = values[edge(blocks[i][0],ports[j][i] if j in ports else blocks[j][0])] if accepted else 0
    rewards = [price(t,h) for t in tours(N)]
    H = max(rewards)
    assert M==H+f and H==price(contracted,h)
    comparisons = 0
    crossing = [e for e in joins(contracted) if e[0]<c<=e[1]]
    for e,g in combinations(crossing,2):
        left,right = e
        other,far = g
        if left==other or right==far:
            continue
        # Both selected actual crossing links are retained, including zero links.
        group = [left]+[u for u in range(c) if u not in (left,other)]+[other,far]
        group += [u for u in range(c,N) if u not in (right,far)]+[right]
        full = orient(group,blocks,ports,{e,g})
        t = h[e]+h[g]
        assert m<=price(full,values)<=f+t
        for p,q in ((4,5),(6,7)):
            lower = q*f+p*(H-t)+q*t
            assert lower>=p*M+(q-p)*m
        comparisons += 1
    assert comparisons
    for block_tour, reward in zip(tours(N),rewards):
        repaired = normalize(block_tour,c)
        demanded = {e for e in joins(repaired) if h[e]>0}
        full = orient(repaired,blocks,ports,demanded)
        assert price(full,values)>=f+reward
    return comparisons,len(rewards)


if __name__=='__main__':
    rng = Random(555710)
    rec = check_recognition()
    comparisons = lifts = fixtures = 0
    for n in range(3,9):
        for c in range(1,n):
            for mode in ('binary','many','many'):
                m,t = check_fixture(n,c,mode,rng)
                comparisons += m
                lifts += t
                fixtures += 1
    print(f'{rec} exhaustive threshold/instance pairs; {fixtures} signed fixtures; '
          f'{comparisons} costed short comparators; {lifts} block-tour lifts.')
