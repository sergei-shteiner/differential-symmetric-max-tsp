"""Finite exact checks for the binary clique algorithm. Standard library only."""
from itertools import combinations, permutations
from random import Random


def edge(u, v):
    return min(u, v), max(u, v)


def links(tour):
    return {edge(tour[i-1], v) for i, v in enumerate(tour)}


def tours(vertices):
    for tail in permutations(vertices[1:]):
        if tail[0] < tail[-1]:
            yield (vertices[0], *tail)


def close(n, high):
    high = set(high)
    while True:
        degree = [sum(v in e for e in high) for v in range(n)]
        missing = (e for e in combinations(range(n), 2)
                   if e not in high and degree[e[0]] + degree[e[1]] >= n)
        e = next(missing, None)
        if e is None:
            return high
        high.add(e)


def partition(n, high):
    low = [{j for j in range(n) if i != j and edge(i, j) not in high} for i in range(n)]
    mate = {}
    def place(i, reached):
        for j in sorted(low[i] - reached):
            reached.add(j)
            if j not in mate or place(mate[j], reached):
                mate[j] = i
                return True
        return False

    for i in range(n):
        place(i, set())
    left = set(range(n)) - set(mate.values())
    right = set()
    queue = list(left)
    for i in queue:
        for j in low[i] - right:
            if mate.get(j) == i:
                continue
            assert j in mate
            right.add(j)
            if mate[j] not in left:
                left.add(mate[j])
                queue.append(mate[j])
    cover_left = set(range(n)) - left
    assert len(cover_left) + len(right) == len(mate)
    assert all(i in cover_left or low[i] <= right for i in range(n))
    A = cover_left & right
    C = set(range(n)) - cover_left - right
    B = set(range(n)) - A - C
    assert all(edge(i, j) in high for i in C for j in C | B if i != j)
    assert len(C) - len(A) == n - len(mate)
    return A, B, C


def aux2(e, high, C):
    return sum(v not in C for v in e) if e in high else 0


def complete(tour, high, C):
    """Retain the positive auxiliary path forest and merge its open core ends."""
    n = len(tour)
    marked = {e for e in links(tour) if aux2(e, high, C)}
    if len(marked) == n:
        assert links(tour) <= high
        return tour
    cut = next(i for i, v in enumerate(tour) if edge(tour[i-1], v) not in marked)
    tour = list(tour[cut:]) + list(tour[:cut])
    paths = [[tour[0]]]
    for v, w in zip(tour, tour[1:]):
        if edge(v, w) not in marked:
            paths.append([])
        paths[-1].append(w)
    score2 = sum(aux2(e, high, C) for e in marked)
    initial_slots = sum(p[0] not in C for p in paths) + sum(p[-1] not in C for p in paths)
    assert initial_slots == 2*(n-len(C)) - score2
    merged = 0
    while True:
        candidates = [i for i, p in enumerate(paths) if p[0] not in C or p[-1] not in C]
        if len(candidates) < 2:
            break
        i, j = candidates[:2]
        left, right = paths[i], paths[j]
        if left[-1] in C:
            left = left[::-1]
        if right[0] in C:
            right = right[::-1]
        paths[i] = left + right
        paths.pop(j)
        merged += 1
    assert initial_slots <= 2*merged + 2
    result = sum(paths, [])
    assert len(set(result)) == n and marked <= links(result)
    assert 2*len(links(result) & high) >= 2*len(C) + score2 - 2
    return tuple(result)


def insert(core, A, B, C, high):
    """Open actual low B--B gaps, or put all clique cities in one run."""
    core = tuple(core)
    clique = sorted(C)
    if len(core) < 3:
        if len(clique) < len(core) or len(clique) < 3:
            return None
        result = []
        for i, v in enumerate(clique):
            result.append(v)
            if i < len(core):
                result.append(core[i])
        return tuple(result)
    clean = [i for i, v in enumerate(core) if v in B and core[i-1] in B
             and edge(core[i-1], v) not in high]
    runs = [[] for _ in core]
    if clean:
        for i, v in enumerate(clique):
            runs[clean[min(i, len(clean)-1)]].append(v)
    else:
        runs[0] = clique
    result = tuple(x for i, v in enumerate(core) for x in (*runs[i], v))
    assert len(set(result)) == len(result) == len(core) + len(C)
    q = len(links(core) & high)
    assert len(clean) >= len(core)-q-2*len(A)
    gain = len(links(result) & high)
    if clean:
        assert gain >= min(q+2*len(C), len(result)-2*len(A))
    else:
        assert gain >= len(result)-2*len(A)-2
    return result



def refined(core, A, B, C, high):
    q = len(links(core) & high) if len(core) >= 3 else 0
    remove = {v for i, v in enumerate(core) if v in A
              and edge(core[i-1], v) not in high and edge(v, core[(i+1) % len(core)]) not in high}
    remain = [v for v in core if v not in remove]
    if len(remain) >= 3:
        partial = insert(remain, A-remove, B, C, high)
        result = (*partial, *sorted(remove))
        assert len(links(remain) & high) >= q
        assert len(links(result) & high) >= min(q+2*len(C)-1, len(result)-len(A)-3)
    else:
        partial = insert(sorted(B), set(), B, C, high)
        if partial is None:
            return None
        result = (*partial, *sorted(A))
        assert len(links(result) & high) >= len(result)-len(A)-1
    assert set(result) == A | B | C and len(result) == len(set(result))
    return result

def finite(n, raw, cyclic, cycle_edges, derangements):
    high = close(n, raw)
    real = [len(es & high) for es in cycle_edges]
    m, M = min(real), max(real)
    assert max(len(es & raw) for es in cycle_edges) == M
    assert min(len(es & raw) for es in cycle_edges) <= m
    A, B, C = partition(n, high)
    c, a = len(C), len(A)
    b = min(sum(edge(i, j) in high for i, j in enumerate(p)) for p in derangements)
    assert b <= c-a+1 and m <= b+1 and m <= 2*c+1
    gs = [sum(aux2(e, high, C) for e in es) for es in cycle_edges]
    G2 = max(gs)
    assert 2*(M-c) <= G2
    first = n
    for t, score2 in zip(cyclic, gs):
        if 5*score2 < 4*G2 + min(20, G2):
            continue
        best_tour = complete(t, high, C)
        first = min(first, len(links(best_tour) & high))
    core = sorted(A | B)
    if len(core) >= 3:
        choices = list(tours(core))
        Q = max(len(links(t) & high) for t in choices)
        assert M <= Q+2*c
        second = n
        for t in choices:
            if 7*len(links(t) & high) < 6*Q+min(7, Q):
                continue
            result = refined(t, A, B, C, high)
            second = min(second, M if result is None else len(links(result) & high))
        assert 7*second >= min(6*Q+min(7,Q)+14*c-7, 7*(M-a-3))
    else:
        result = refined(core, A, B, C, high)
        second = M if result is None else len(links(result) & high)
        assert second >= M-a-3
    if M-m >= 6:
        assert 6*max(first, second) >= 5*M+m



def run():
    rng = Random(911)
    matrices = 0
    for n in range(3, 8):
        es = list(combinations(range(n), 2))
        cyclic = list(tours(tuple(range(n))))
        cycle_edges = list(map(links, cyclic))
        derangements = [p for p in permutations(range(n)) if all(i != j for i, j in enumerate(p))]
        masks = range(1 << len(es)) if n <= 5 else [rng.getrandbits(len(es)) for _ in range(32)]
        for mask in masks:
            finite(n, {e for i, e in enumerate(es) if mask >> i & 1}, cyclic, cycle_edges, derangements)
            matrices += 1
    tested = 0
    for n in (10, 20, 33, 54):
        for _ in range(40):
            cities = list(range(n))
            rng.shuffle(cities)
            c = rng.randrange(1, n-2)
            a = rng.randrange(0, min(c, n-c-1)+1)
            C, A, B = set(cities[:c]), set(cities[c:c+a]), set(cities[c+a:])
            high = {e for e in combinations(cities, 2) if rng.random() < 0.35}
            high = {edge(*e) for e in high}
            high.update(edge(u, v) for u in C for v in C | B if u != v)
            for _ in range(5):
                rng.shuffle(cities)
                complete(cities, high, C)
                core = [v for v in cities if v not in C]
                refined(core, A, B, C, high)
                tested += 1
    print(f'{matrices} exact finite binary instances; {tested} larger constructive exchange and insertion tests.')


if __name__ == '__main__':
    run()
