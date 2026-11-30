"""Exact finite checks for the capped degree LP proof, using the standard library."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random


def edge(u, v):
    return tuple(sorted((u, v)))


def edges(cycle):
    return {edge(u, cycle[(i + 1) % len(cycle)]) for i, u in enumerate(cycle)}


def matching_distribution(left, right, weights):
    """Pad a substochastic rectangle to a square and decompose it exactly."""
    m, n = len(left), len(right)
    if not weights:
        return [(Q(1), ())]
    matrix = [[Q(0)] * (m + n) for _ in range(m + n)]
    for i, u in enumerate(left):
        for j, v in enumerate(right):
            matrix[i][j] = matrix[m + j][n + i] = weights.get((u, v), Q(0))
        matrix[i][n + i] = 1 - sum(matrix[i][:n])
    for j in range(n):
        matrix[m + j][j] = 1 - sum(matrix[i][j] for i in range(m))
    result = []
    while sum(matrix[0]):
        owner = {}

        def place(i, touched):
            for j, entry in enumerate(matrix[i]):
                if not entry or j in touched:
                    continue
                touched.add(j)
                if j not in owner or place(owner[j], touched):
                    owner[j] = i
                    return True
            return False

        for i in range(m + n):
            assert place(i, set())
        amount = min(matrix[i][j] for j, i in owner.items())
        for j, i in owner.items():
            matrix[i][j] -= amount
        matching = tuple((left[i], right[j]) for j, i in owner.items() if i < m and j < n)
        result.append((amount, matching))
    marginals = Counter()
    for amount, matching in result:
        for pair in matching:
            marginals[pair] += amount
    assert sum(amount for amount, _ in result) == 1 and marginals == weights
    return result


def check_layers(P, L, d):
    n = len(P)
    assert all(sum(row) == 1 and max(row) <= Q(1, d) for row in P)
    assert all(P[i][i] == 0 and P[i][j] == P[j][i]
               for i in range(n) for j in range(n))
    deficits = [Q(0)] * n
    all_pairs = list(combinations(range(n), 2))
    endpoint_pairs = Counter()
    boundary_pairs = Counter()
    conditional = {}
    for layers in product(range(L), repeat=n):
        deficits_here = [Q(2)] * n
        covariance = Counter()
        boundary = [int(a == 0 or a == L - 1) for a in layers]
        for t in range(L - 1):
            left = [i for i in range(n) if layers[i] == t]
            right = [j for j in range(n) if layers[j] == t + 1]
            rows = {i: sum(P[i][j] for j in right) for i in left}
            cols = {j: sum(P[i][j] for i in left) for j in right}
            row_load = Counter()
            col_load = Counter()
            fractional = {}
            for i, j in product(left, right):
                if not P[i][j]:
                    continue
                a, b = L * rows[i], L * cols[j]
                multiplier = 1 / max(Q(1), a, b)
                assert multiplier >= 1 - max(0, a - 1) - max(0, b - 1)
                amount = L * P[i][j] * multiplier
                fractional[i, j] = amount
                row_load[i] += amount
                col_load[j] += amount
                deficits_here[i] -= amount
                deficits_here[j] -= amount
                accum = conditional.setdefault((i, j, t), [0, Q(0), Q(0)])
                accum[0] += 1
                accum[1] += a
                accum[2] += a * a
            assert all(v <= 1 for v in [*row_load.values(), *col_load.values()])
            joint = Counter()
            for amount, matching in matching_distribution(left, right, fractional):
                matched = sorted(v for pair in matching for v in pair)
                assert len(matched) == len(set(matched))
                for pair in combinations(matched, 2):
                    joint[pair] += amount
            load = row_load + col_load
            for i, j in combinations(sorted(load), 2):
                covariance[i, j] += joint[i, j] - load[i] * load[j]
        for i in range(n):
            deficits[i] += deficits_here[i]
            assert boundary[i] <= deficits_here[i] <= 2
        for i, j in all_pairs:
            # Conditional on layers the interface matchings are independent.
            actual = deficits_here[i] * deficits_here[j] + covariance[i, j]
            bb = boundary[i] * boundary[j]
            ei, ej = deficits_here[i] - boundary[i], deficits_here[j] - boundary[j]
            assert 0 <= actual <= bb + 2 * ei + ej
            endpoint_pairs[i, j] += actual
            boundary_pairs[i, j] += bb
    for (i, j, t), (count, total, total_sq) in conditional.items():
        assert count == L ** (n - 2)
        mean = total / count
        variance = total_sq / count - mean**2
        assert mean == 1 + (L - 1) * P[i][j]
        assert variance == (L - 1) * sum(P[i][v]**2 for v in range(n) if v != j)
        assert mean <= 1 + Q(L, d) and variance <= Q(L, d)
    count = L**n
    max_extra = max(deficits) / count - Q(2, L)
    # Test max_extra <= 4*(L/d + sqrt(L/d)) without floating-point square roots.
    excess = max(Q(0), max_extra / 4 - Q(L, d))
    assert excess**2 <= Q(L, d)
    for pair in all_pairs:
        assert boundary_pairs[pair] / Q(count) == Q(4, L**2)
        assert endpoint_pairs[pair] / count <= Q(4, L**2) + 3 * max_extra
    return max(deficits) / count, max(endpoint_pairs.values()) / count


def partitions(n, least=1):
    if not n:
        yield ()
    for size in range(least, n + 1):
        for rest in partitions(n - size, size):
            yield (size, *rest)


def paths_for_sizes(sizes):
    pos = 0
    paths = []
    for size in sizes:
        paths.append(tuple(range(pos, pos + size)))
        pos += size
    return paths


def internal(paths):
    return {edge(u, v) for path in paths for u, v in zip(path, path[1:])}


def check_joins(paths):
    n = sum(map(len, paths))
    R = len(paths)
    if R < 3:
        return 0
    force = internal(paths)
    q = Counter(v for path in paths for v in (path[0], path[-1]))
    component = {v: i for i, path in enumerate(paths) for v in path}
    uses = Counter()
    count = 0
    for order in permutations(range(1, R)):
        ordered = [paths[i] for i in (0, *order)]
        for oriented in product(*[(p, p[::-1]) if len(p) > 1 else (p,) for p in ordered]):
            tour = [v for path in oriented for v in path]
            count += 1
            uses.update(edges(tour) - force)
    for i, j in combinations(range(n), 2):
        exact = Q(q[i] * q[j], 2 * (R - 1)) if component[i] != component[j] else Q(0)
        assert Q(uses[i, j], count) == exact
    return count


def dirac_order(n, safe):
    assert all(sum(edge(i, j) in safe for j in range(n) if j != i) * 2 >= n
               for i in range(n))
    current = set(safe)
    additions = [e for e in combinations(range(n), 2) if e not in current]
    current.update(additions)
    cycle = list(range(n))
    for u, v in reversed(additions):
        current.remove((u, v))
        if (u, v) not in edges(cycle):
            continue
        start = cycle.index(u)
        cycle = cycle[start:] + cycle[:start]
        if cycle[-1] != v:
            cycle = cycle[:1] + cycle[:0:-1]
        assert cycle[0] == u and cycle[-1] == v
        for i in range(n - 1):
            if edge(u, cycle[i + 1]) in current and edge(v, cycle[i]) in current:
                cycle = cycle[:i + 1] + cycle[:i:-1]
                break
        else:
            raise AssertionError("Ore closure reversal failed")
        assert edges(cycle) <= current
    return cycle


def check_repair(seed, n, d):
    rng = Random(seed)
    cut_count = 4 * d + 2
    pairs = list(combinations(range(n), 2))
    rng.shuffle(pairs)
    degree = Counter()
    forbidden = set()
    for u, v in pairs:
        if max(degree[u], degree[v]) < d and rng.randrange(3):
            forbidden.add((u, v))
            degree[u] += 1
            degree[v] += 1
    signed = {e: -rng.randrange(1, 200) if e in forbidden else rng.randrange(101)
              for e in pairs}
    order = list(range(n))
    rng.shuffle(order)
    order_edges = [edge(v, order[(i + 1) % n]) for i, v in enumerate(order)]
    cheapest = sorted(order_edges, key=lambda e: max(0, signed[e]))[:cut_count]
    cut = set(cheapest) | forbidden
    start = (order_edges.index(cheapest[0]) + 1) % n
    order = order[start:] + order[:start]
    paths = []
    path = []
    for i, v in enumerate(order):
        path.append(v)
        if edge(v, order[(i + 1) % n]) in cut:
            paths.append(path if rng.randrange(2) else path[::-1])
            path = []
    assert not path and len(paths) >= cut_count
    safe = {(i, j) for i, j in combinations(range(len(paths)), 2)
            if edge(paths[i][-1], paths[j][0]) not in forbidden
            and edge(paths[j][-1], paths[i][0]) not in forbidden}
    repaired = [v for i in dirac_order(len(paths), safe) for v in paths[i]]
    assert len(set(repaired)) == n and not (edges(repaired) & forbidden)
    original = sum(max(0, signed[e]) for e in order_edges)
    value = sum(signed[e] for e in edges(repaired))
    assert n * value >= (n - cut_count) * original


def main():
    cases = []
    n = 6
    P = [[Q(0) if i == j else Q(1, n - 1) for j in range(n)] for i in range(n)]
    cases.append((P, 3, 5))
    n = 8
    P = [[Q(0) if i == j or i // 4 != j // 4 else Q(1, 3) for j in range(n)]
         for i in range(n)]
    cases.append((P, 2, 3))
    n = 7
    by_distance = [Q(0), Q(1, 4), Q(1, 6), Q(1, 12)]
    P = [[by_distance[min((i-j) % n, (j-i) % n)] for j in range(n)] for i in range(n)]
    cases.append((P, 3, 4))
    for P, L, d in cases:
        single, pair = check_layers(P, L, d)
        print(f"layer n={len(P)} L={L} d={d}: max E[q_i]={single}, max E[q_i*q_j]={pair}")
    join_count = 0
    for n in range(3, 9):
        for sizes in partitions(n):
            paths = paths_for_sizes(sizes)
            join_count += check_joins(paths)
    print(f"{join_count} oriented cyclic joins on every path partition through n=8")
    repairs = 0
    for seed, d in product(range(20), range(1, 7)):
        check_repair(seed, 6 * d + 11, d)
        repairs += 1
    print(f"{repairs} signed repair fixtures")


if __name__ == "__main__":
    main()
