"""Construct complementary halfway profiles by exchanging alternating trails."""
from collections import defaultdict, deque
from random import Random


def connected_edge_sets(edges):
    at = defaultdict(list)
    for e in edges:
        for v in e:
            at[v].append(e)
    unseen = set(edges)
    while unseen:
        root = unseen.pop()
        group, stack = {root}, [root]
        while stack:
            current = stack.pop()
            for v in current:
                for other in at[v]:
                    if other in unseen:
                        unseen.remove(other)
                        group.add(other)
                        stack.append(other)
        yield group


def trail_partition(red, blue):
    """Partition the exclusive edge sets by pairing opposite colors at vertices."""
    by = [defaultdict(list), defaultdict(list)]
    for i, color in enumerate((red, blue)):
        for e in sorted(color):
            for v in e:
                by[i][v].append(e)
    links = defaultdict(list)
    for v in by[0]:
        for a, b in zip(by[0][v], by[1][v]):
            links[a].append(b)
            links[b].append(a)
    unseen = red | blue
    while unseen:
        start = unseen.pop()
        block, stack = {start}, [start]
        while stack:
            for j in links[stack.pop()]:
                if j in unseen:
                    unseen.remove(j)
                    block.add(j)
                    stack.append(j)
        yield block


def halfway_modes(modes, signal_edges, weights):
    a, b = modes
    red, blue = a - b, b - a
    d = len(signal_edges)
    assert signal_edges <= red | blue
    exchange, count = set(), 0
    for trail in trail_partition(red, blue):
        increment = len(trail & signal_edges)
        assert increment <= 2
        if 2*count < d and abs(2*(count+increment)-d) <= abs(2*count-d):
            exchange.update(trail)
            count += increment
    assert abs(2*count - d) <= 2
    results = [a ^ exchange, b ^ exchange]
    removed = 0
    for result in results:
        degree = defaultdict(int)
        for e in result:
            for v in e:
                degree[v] += 1
        assert max(degree.values(), default=0) <= 2
        for group in connected_edge_sets(result.copy()):
            vertices = {v for e in group for v in e}
            if len(vertices) == len(group):
                assert group.isdisjoint(signal_edges)
                cheapest = min(group, key=lambda e: weights[e])
                result.remove(cheapest)
                removed += weights[cheapest]
    return results, count, removed


def girth(edges):
    at = defaultdict(set)
    for u, v in edges:
        at[u].add(v)
        at[v].add(u)
    minimum = None
    for u, v in edges:
        visited = {u}
        queue = deque([(u, 0)])
        while queue:
            city, distance = queue.popleft()
            for nxt in at[city]:
                if (city, nxt) == (u, v) or nxt in visited:
                    continue
                if nxt == v:
                    minimum = min(minimum or distance+2, distance+2)
                    queue.clear()
                    break
                visited.add(nxt)
                queue.append((nxt, distance+1))
    return minimum


def random_mode(cities, active, rng):
    chosen = {(v, cities+v) for v in active}
    degree = [int(v in active) for v in range(cities)]
    labels = list(range(cities))
    pairs = [(u,v) for u in range(cities) for v in range(u+1,cities)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if degree[u] >= 2 or degree[v] >= 2 or labels[u] == labels[v]:
            continue
        source, target = labels[u], labels[v]
        labels = [target if c == source else c for c in labels]
        degree[u] += 1
        degree[v] += 1
        chosen.add((u, v))
    return chosen


def main():
    rng = Random(318211)
    for i in range(512):
        d = rng.randrange(1, 26)
        n = d + rng.randrange(2, 15)
        flags = {v for v in range(d) if rng.randrange(2)}
        modes = [random_mode(n, flags, rng), random_mode(n, set(range(d))-flags, rng)]
        signals = {(v,n+v) for v in range(d)}
        support = (modes[0] | modes[1]) - signals
        weights = {e: rng.randrange(1,3) for e in support}
        results, count, removed = halfway_modes(modes, signals, weights)
        full_energy = sum(weights[e] for mode in modes for e in mode - signals)
        residual = sum(weights[e] for mode in results for e in mode - signals)
        assert residual + removed == full_energy
        assert len((modes[0] ^ results[0]) & signals) == count
        assert len((modes[1] ^ results[1]) & signals) == count
        assert sum(len(f & signals) for f in results) == d
        assert all(girth(mode) is None for mode in results)
        g = girth(support)
        assert removed == 0 if g is None else g * removed <= full_energy
    print("512 complementary halfway exchanges, degree/forest checks and girth bounds passed.")


if __name__ == "__main__":
    main()
