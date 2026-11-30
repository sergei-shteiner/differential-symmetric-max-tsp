"""Build and verify a shared long-cycle closure for arbitrary state matchings."""
from collections import deque
from itertools import combinations
from random import Random


def close_heads(neighbors, girth):
    n = len(neighbors)
    assert n % 2 == 0 and girth >= 3
    current = [set(ns) for ns in neighbors]
    partners = {}

    def link(a,b):
        current[a].add(b)
        current[b].add(a)
        partners[a],partners[b] = b,a

    def ball(root):
        seen = {root}
        layer = seen
        for _ in range(girth-1):
            layer = {v for u in layer for v in current[u]} - seen
            seen.update(layer)
        return seen

    unpaired = set(range(n))
    while unpaired:
        x = min(unpaired)
        forbidden = ball(x)
        eligible = unpaired - forbidden
        if eligible:
            y = min(eligible)
            link(x,y)
        else:
            y = min(unpaired - {x})
            forbidden.update(ball(y))
            free = next(((a,b) for a,b in sorted(partners.items())
                         if a<b and a not in forbidden and b not in forbidden),None)
            if free is None:
                raise ValueError("More heads needed for this girth on this input")
            a,b = free
            current[a].remove(b)
            current[b].remove(a)
            link(x,a)
            link(y,b)
        unpaired -= {x,y}
    return partners


def verify(neighbors, partners, girth):
    assert set(partners) == set(range(len(neighbors)))
    for a,b in partners.items():
        assert a != b and partners[b] == a and b not in neighbors[a]
        if a>b:
            continue
        # Delete this matching edge and independently BFS for a short alternate path.
        dist = {a:0}
        queue = deque([a])
        while queue:
            u = queue.popleft()
            if dist[u] == girth-2:
                continue
            edges = set(neighbors[u])
            if u not in (a,b):
                edges.add(partners[u])
            for v in edges - dist.keys():
                dist[v] = dist[u]+1
                queue.append(v)
        assert b not in dist


def main():
    rng = Random(461)
    checked = 0
    for n in (80,160):
        for _ in range(5):
            order = list(range(n))
            neighbors = [set() for _ in order]
            for d in (0,1):
                rng.shuffle(order)
                for a,b in zip(order[::2],order[1::2]):
                    neighbors[a].add(b)
                    neighbors[b].add(a)
            for g in (3,4,5):
                verify(neighbors, close_heads(neighbors,g),g)
                checked += 1
    # Every undirected graph on six heads, with a larger independent reservoir.
    pairs = list(combinations(range(6),2))
    for mask in range(1<<len(pairs)):
        ns = [set() for _ in range(16)]
        for i,(a,b) in enumerate(pairs):
            if mask>>i&1:
                ns[a].add(b)
                ns[b].add(a)
        verify(ns,close_heads(ns,3),3)
    print(f"{checked} medium graphs/girths and all {1<<len(pairs):,} six-head graphs "
          "with a ten-head reservoir passed independent cut-edge BFS.")


if __name__ == "__main__":
    main()
