"""Finite checks for the two-price theorem. Run with Python, NumPy and NetworkX."""

from itertools import combinations, permutations
from random import Random

import networkx as nx
import numpy as np


def tours(n):
    return np.array([(0, *p) for p in permutations(range(1, n)) if p[0] < p[-1]])


def close(matrix):
    current = matrix.copy()
    n = len(current)
    additions = []
    while True:
        neighbours = current.sum(axis=0)
        edge = next(((u, v) for u, v in combinations(range(n), 2)
                     if current[u, v] == 0 and neighbours[u] + neighbours[v] >= n),
                    None)
        if edge is None:
            return current, additions
        u, v = edge
        current[u, v] = current[v, u] = 1
        additions.append((u, v))


def value(matrix, tour):
    return sum(matrix[tour[i - 1], v] for i, v in enumerate(tour))


def lift(closed, additions, tour):
    matrix = closed.copy()
    n = len(tour)
    for u, v in reversed(additions):
        previous = value(matrix, tour)
        matrix[u, v] = matrix[v, u] = 0
        i = tour.index(u)
        if v not in (tour[i - 1], tour[(i + 1) % n]):
            continue
        step = 1 if tour[i - 1] == v else -1
        path = [tour[(i + j * step) % n] for j in range(n)]
        cut = next(j for j in range(1, n - 2) if matrix[u, path[j + 1]] and matrix[v, path[j]])
        tour = path[:cut + 1] + path[:cut:-1]
        assert value(matrix, tour) >= previous
    return tour


def check_graphs():
    """One representative of every isomorphism class up to seven vertices."""
    atlas = nx.graph_atlas_g()
    checked = 0
    for n in range(3, 8):
        all_tours = tours(n)
        predecessors = np.roll(all_tours, 1, axis=1)
        derangements = np.array([p for p in permutations(range(n))
                                 if all(i != j for i, j in enumerate(p))])
        for G in (g for g in atlas if len(g) == n):
            matrix = nx.to_numpy_array(G, nodelist=range(n), dtype=np.int16)
            closed, additions = close(matrix)
            lengths = matrix[all_tours, predecessors].sum(axis=1)
            closed_lengths = closed[all_tours, predecessors].sum(axis=1)
            b = closed[np.arange(n), derangements].sum(axis=1).min()
            assert lengths.max() == closed_lengths.max()
            assert lengths.min() <= closed_lengths.min()
            assert b <= closed_lengths.min() <= b + 1
            for i in (int(closed_lengths.argmin()), int(closed_lengths.argmax()), len(all_tours) // 2):
                tour = list(all_tours[i])
                assert value(matrix, lift(closed, additions, tour)) >= closed_lengths[i]
            checked += 1
    return checked


def check_prepayment():
    """Independently check every possible block tour of sampled exact-optimum branches."""
    rng = Random(4675)
    n = 8
    all_tours = tours(n)
    predecessors = np.roll(all_tours, 1, axis=1)
    cases = 0
    for _ in range(10):
        r = np.zeros((n, n), dtype=np.int16)
        for u, v in combinations(range(n), 2):
            r[u, v] = r[v, u] = rng.randrange(13)
        totals = r[all_tours, predecessors].sum(axis=1)
        best = list(all_tours[totals.argmax()])
        # The optimal order can be rotated; start after an uncontracted edge.
        for chosen in [(0,), (0, 1), (0, 2), (0, 3), (0, 5)]:
            blocks = []
            block = []
            for i, v in enumerate(best):
                block.append(v)
                if i not in chosen:
                    blocks.append(block)
                    block = []
            assert not block
            N = len(blocks)
            prepaid = sum(r[best[i], best[i + 1]] for i in chosen)
            reduced = np.zeros((N, N), dtype=np.int16)
            design = {}
            for i, segment in enumerate(blocks):
                design[i] = {((i - 1) % N): segment[0], ((i + 1) % N): segment[-1]}
            for i, j in combinations(range(N), 2):
                if len(blocks[i]) > 1 and j not in design[i]:
                    continue
                if len(blocks[j]) > 1 and i not in design[j]:
                    continue
                u = design[i].get(j, blocks[i][0])
                v = design[j].get(i, blocks[j][0])
                reduced[i, j] = reduced[j, i] = r[u, v]
            assert value(reduced, list(range(N))) == totals.max() - prepaid
            for order in tours(N):
                expanded = []
                for s, i in enumerate(order):
                    left, right = order[s - 1], order[(s + 1) % N]
                    segment = blocks[i]
                    if (reduced[i, left] and design[i].get(left, segment[0]) != segment[0]
                            or reduced[i, right] and design[i].get(right, segment[-1]) != segment[-1]):
                        segment = segment[::-1]
                    expanded.extend(segment)
                assert value(r, expanded) >= value(reduced, order) + prepaid
                cases += 1
    return cases


def check_three_price_obstruction():
    """Verify the finite witness cases that imply saturation for all block counts."""
    for k in (1, 2):
        n = 4 * k
        V = set(range(n))
        w = np.zeros((n, n), dtype=np.int16)
        for u in range(0, n, 4):
            v, c, d = u + 1, u + 2, u + 3
            w[u, v] = w[v, u] = -1
            for x, y in ((u, c), (c, d), (d, v)):
                w[x, y] = w[y, x] = 1
        for u, v in combinations(range(n), 2):
            rows = sorted(V - {v})
            eligible = ((x, y) for x in rows for y in V - {u, x}
                        if w[u, y] + w[v, x] - w[x, y] <= w[u, v])
            graph = nx.Graph()
            graph.add_nodes_from([(0, x) for x in rows])
            graph.add_nodes_from([(1, y) for y in V - {u}])
            graph.add_edges_from(((0, x), (1, y)) for x, y in eligible)
            matching = nx.bipartite.maximum_matching(graph, [(0, x) for x in rows])
            assert len(matching) == 2 * len(rows)

if __name__ == '__main__':
    print(f'Closure and assignment checked for {check_graphs()} binary graphs up to isomorphism.')
    print(f'Checked {check_prepayment()} block tour expansions with integral nonnegative prices.')
    check_three_price_obstruction()
    print('Verified the one- and two-block seeds for the three-price obstruction.')
