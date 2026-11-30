"""Exact binary syndrome losses for small cubic bipartite base graphs."""

from fractions import Fraction
from itertools import combinations
from random import Random

import networkx as nx


def expected_loss(graph):
    vertices = list(graph)
    n = len(vertices)
    adj = [sum(1 << vertices.index(w) for w in graph[v]) for v in vertices]
    matches = bytearray(1 << n)
    total = 0
    for mask in range(1, 1 << n):
        v = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << v)
        best = matches[rest]
        for w in iter_bits(adj[v] & rest):
            best = max(best, 1 + matches[rest ^ (1 << w)])
        matches[mask] = best
        if mask.bit_count() % 2 == 0:
            total += mask.bit_count() - best
    return Fraction(total, (1 << (n-1)) * graph.number_of_edges())


def iter_bits(x):
    while x:
        v = x & -x
        yield v.bit_length() - 1
        x -= v


def random_bipartite_graph(n, rng):
    # Start from a spanning cycle to enforce connectivity, add one matching.
    while True:
        graph = nx.cycle_graph(2*n)
        right = list(range(1,2*n,2))
        rng.shuffle(right)
        pairs = list(zip(range(0,2*n,2),right))
        if all(not graph.has_edge(a,b) for a,b in pairs):
            graph.add_edges_from(pairs)
            if nx.edge_connectivity(graph) == 3:
                return graph


def main():
    rng = Random(31)
    for n in range(3,8):
        scores = [expected_loss(random_bipartite_graph(n,rng)) for _ in range(12)]
        print(2*n, min(scores), max(scores), float(max(scores)))


if __name__ == '__main__':
    main()
