"""Complete a triangle-free simple 2-matching to a long-cycle cover."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random


def edge(u, v):
    return (u, v) if u < v else (v, u)


def components(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    assert max(map(len, adj)) <= 2
    paths, cycles = [], []
    seen = set()
    for start in sorted(range(n), key=lambda v: len(adj[v])):
        if start in seen:
            continue
        is_cycle = len(adj[start]) == 2
        current = start
        vertices = []
        while current not in seen:
            seen.add(current)
            vertices.append(current)
            next_vertices = [u for u in adj[current] if u not in seen]
            if not next_vertices:
                break
            current = next_vertices[0]
        (cycles if is_cycle else paths).append(vertices)
    return paths, cycles


def close_paths(paths):
    return {edge(p[-1], q[0]) for p, q in zip(paths, paths[1:] + paths[:1])}


def complete(n, used, weights):
    assert n >= 4
    paths, cycles = components(n, used)
    assert all(len(c) >= 4 for c in cycles)
    result = set(used)
    loose = sum(map(len, paths))
    if not loose:
        return result
    if loose < 4:
        cycle_edges = [(weights[edge(u, v)], edge(u, v), k, i)
                       for k, c in enumerate(cycles)
                       for i, (u, v) in enumerate(zip(c, c[1:] + c[:1]))]
        _, removed, k, i = min(cycle_edges)
        result.remove(removed)
        c = cycles[k]
        paths.append(c[i+1:] + c[:i+1])
    result.update(close_paths(paths))
    return result


def check(n, used, weights):
    before = sum(weights[e] for e in used)
    result = complete(n, used, weights)
    paths, cycles = components(n, result)
    assert not paths and all(len(c) >= 4 for c in cycles)
    after = sum(weights[e] for e in result)
    assert (n-3)*after >= (n-4)*before


def main():
    count = 0
    for n in (4, 5, 6):
        all_edges = list(combinations(range(n), 2))
        weights = {e: (13*e[0] + 43*e[1]) % 9 for e in all_edges}
        for mask in range(1 << len(all_edges)):
            used = [e for i, e in enumerate(all_edges) if mask >> i & 1]
            degree = Counter(v for e in used for v in e)
            if any(d > 2 for d in degree.values()):
                continue
            if any(len(c) < 4 for c in components(n, used)[1]):
                continue
            check(n, used, weights)
            count += 1
    rng = Random(1129)
    for n in (7, 8, 11, 23, 50):
        for _ in range(100):
            vertices = list(range(n))
            rng.shuffle(vertices)
            edges = set()
            while vertices:
                k = min(rng.randint(1, 8), len(vertices))
                part, vertices = vertices[:k], vertices[k:]
                edges.update(edge(u, v) for u, v in zip(part, part[1:]))
                if k >= 4 and rng.randrange(2):
                    edges.add(edge(part[0], part[-1]))
            weights = {e: rng.randrange(1000) for e in combinations(range(n), 2)}
            check(n, edges, weights)
    epsilon = Fraction(1, 400)
    n = 10000
    xi = 3*epsilon/4 + Fraction(33, n-3)
    assert xi < Fraction(1, 180)
    assert Fraction(7,9) - 4*xi/3 > Fraction(77,100)
    print(f"{count} exhaustive and 500 larger 2-matchings; finite 77% bound checked.")


if __name__ == "__main__":
    main()
