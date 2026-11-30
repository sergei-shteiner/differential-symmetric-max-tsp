"""Compute exact capped-LP certificates via bipartite flow and check tour shifts."""

from fractions import Fraction
from itertools import combinations, permutations
from random import Random


def shortest_paths(cost, arcs, dist):
    """Bellman–Ford on a residual network, with arbitrary initial distances."""
    parent = [None] * len(dist)
    for _ in range(len(dist)):
        changed = False
        for u, v in arcs:
            if dist[u] is None:
                continue
            candidate = dist[u] + cost[u, v]
            if dist[v] is None or candidate < dist[v]:
                dist[v] = candidate
                parent[v] = u
                changed = True
        if not changed:
            return dist, parent
    raise AssertionError('negative cost cycle in the residual network')


def capped_center(weights, d):
    """Return exact potentials and symmetric stochastic support for a complete graph."""
    n = len(weights)
    if not 1 <= d < n:
        raise ValueError('the cap requires 1 <= d < n')
    source, sink = 2 * n, 2 * n + 1
    capacity, cost = {}, {}

    def add(u, v, cap, price):
        capacity[u, v], capacity[v, u] = cap, 0
        cost[u, v], cost[v, u] = price, -price

    for i in range(n):
        add(source, i, d, 0)
        add(n + i, sink, d, 0)
        for j in range(n):
            if i != j:
                add(i, n + j, 1, weights[i][j])

    def residual_arcs():
        return [arc for arc, cap in capacity.items() if cap > 0]

    for _ in range(n * d):
        initial = [None] * (2 * n + 2)
        initial[source] = 0
        _, parent = shortest_paths(cost, residual_arcs(), initial)
        v = sink
        while v != source:
            u = parent[v]
            assert u is not None
            capacity[u, v] -= 1
            capacity[v, u] += 1
            v = u

    # Reduced directed costs c_ij + pi_left(i) - pi_right(j) have opposite
    # signs on used/free arcs. Transposition is also optimal by symmetry.
    pi, _ = shortest_paths(cost, residual_arcs(), [0] * (2 * n + 2))
    p = [Fraction(pi[n + i] - pi[i], 2) for i in range(n)]
    P = [[Fraction(0) if i == j else
          Fraction(capacity[n + j, i] + capacity[n + i, j], 2 * d)
          for j in range(n)] for i in range(n)]
    return p, P


def check(weights, d):
    n = len(weights)
    p, P = capped_center(weights, d)
    pairs = list(combinations(range(n), 2))
    s = [[weights[i][j] - p[i] - p[j] for j in range(n)] for i in range(n)]
    dual_penalty = {e: max(0, -s[e[0]][e[1]]) for e in pairs}
    for i in range(n):
        assert sum(P[i]) == 1 and P[i][i] == 0
        assert sum(s[i][j] < 0 for j in range(n) if i != j) <= d
    for i, j in pairs:
        assert 0 <= P[i][j] == P[j][i] <= Fraction(1, d)
        assert not P[i][j] or s[i][j] <= 0
        assert s[i][j] >= 0 or P[i][j] == Fraction(1, d)
    primal = sum(2 * P[i][j] * weights[i][j] for i, j in pairs)
    dual = 2 * sum(p) - Fraction(2, d) * sum(dual_penalty.values())
    assert primal == dual
    tours = 0
    for order in permutations(range(1, n)):
        if order[0] > order[-1]:
            continue
        order = (0, *order)
        arcs = tuple(zip(order, order[1:] + (0,)))
        assert sum(weights[i][j] - s[i][j] for i, j in arcs) == 2 * sum(p)
        tours += 1
    return tours


def main():
    rng = Random(4581)
    instances = tours = 0
    for n in range(4, 9):
        for mode in ('constant', 'additive', 'three prices', 'signed rational'):
            weights = [[0] * n for _ in range(n)]
            for i, j in combinations(range(n), 2):
                if mode == 'constant':
                    value = -3
                elif mode == 'additive':
                    value = Fraction(i + j - n, 3)
                elif mode == 'three prices':
                    value = rng.choice((-7, 3, 19))
                else:
                    value = Fraction(rng.randrange(-19, 20), rng.randrange(1, 8))
                weights[i][j] = weights[j][i] = value
            for d in range(1, n):
                tours += check(weights, d)
                instances += 1
    print(f'{instances} exact primal-dual certificates and {tours} Hamiltonian tour shifts')


if __name__ == '__main__':
    main()
