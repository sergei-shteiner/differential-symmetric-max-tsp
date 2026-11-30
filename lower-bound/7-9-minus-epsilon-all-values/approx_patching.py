"""Exact finite checks for the two path-completion probability bounds."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod


def cycles_of_lengths(lengths):
    result, first = [], 0
    for length in lengths:
        result.append(tuple(range(first, first + length)))
        first += length
    return result


def edges(cycle):
    return tuple(tuple(sorted((a, b))) for a, b in zip(cycle, cycle[1:] + cycle[:1]))


def path_components(n, selected):
    neighbors = [[] for _ in range(n)]
    for a, b in selected:
        neighbors[a].append(b)
        neighbors[b].append(a)
    assert all(len(val) <= 2 for val in neighbors)
    paths, seen = [], set()
    for v in range(n):
        if v in seen or len(neighbors[v]) == 2:
            continue
        path = []
        while True:
            path.append(v)
            seen.add(v)
            nexts = [u for u in neighbors[v] if u not in seen]
            if not nexts:
                break
            v = nexts[0]
        paths.append(tuple(path))
    assert len(seen) == n
    return paths


def qvalues(n, paths):
    q = [0] * n
    part = [None] * n
    for j, path in enumerate(paths):
        q[path[0]] += 1
        q[path[-1]] += 1
        for u in path:
            part[u] = j
    return q, part


def check_completion_formula():
    paths = [(0,), (1, 2), (3, 4, 5), (6,)]
    q, part = qvalues(7, paths)
    actual = Counter()
    plans = 0
    for tail in permutations(paths[1:]):
        for flips in product((False, True), repeat=len(paths)):
            order = [p[::-1] if flip else p for p, flip in zip((paths[0], *tail), flips)]
            for a, b in zip(order, order[1:] + order[:1]):
                actual[tuple(sorted((a[-1], b[0])))] += 1
            plans += 1
    for u, v in combinations(range(7), 2):
        desired = 0 if part[u] == part[v] else Fraction(q[u] * q[v], 2 * (len(paths) - 1))
        assert Fraction(actual[u, v], plans) == desired
    return plans


def states_for_group(group):
    size = len(group)
    # Each state's weight is represented over common denominator 840.
    return [(marks, int(840 * prob / comb(size, count)))
            for count, prob in [(1, Fraction(8 - size, 4)), (2, Fraction(size - 4, 4))]
            if prob for marks in combinations(group, count)]


def check_upper_cover(lengths, sample_pairs=()):
    cycles = cycles_of_lengths(lengths)
    n = sum(lengths)
    groups = []
    near = set()
    all_edges = set()
    for cycle in cycles:
        local = edges(cycle)
        all_edges.update(local)
        near.update(tuple(sorted((v, cycle[(i + j) % len(cycle)])))
                    for i, v in enumerate(cycle) for j in range(1, min(len(cycle), 15)))
        count = len(local) // 4
        groups.extend(local[j * 4:j * 4 + 4] for j in range(count - 1))
        groups.append(local[(count - 1) * 4:])
    far = list(sample_pairs) if sample_pairs else [p for p in combinations(range(n), 2) if p not in near]
    assert far and all(pair not in near for pair in far)
    cases = list(map(states_for_group, groups))
    assert all(sum(weight for _, weight in states) == 840 for states in cases)
    histogram = {pair: Counter() for pair in far}
    for state in product(*cases):
        marked = {e for marks, _ in state for e in marks}
        mass = prod(weight for _, weight in state)
        paths = path_components(n, all_edges - marked)
        assert len(paths) == len(marked)
        q, part = qvalues(n, paths)
        for u, v in far:
            assert part[u] != part[v]
            histogram[u, v][len(paths)] += mass * q[u] * q[v]
    denominator = 840 ** len(groups)
    for by_count in histogram.values():
        assert sum(by_count.values()) == denominator // 4
        chance = sum(Fraction(mass, 2 * (parts - 1) * denominator)
                     for parts, mass in by_count.items())
        assert chance >= Fraction(1, 2 * (n + 12))
    return len(far), prod(len(states) for states in cases)


def zero_forests(cycles):
    fixed = []
    odd = []
    for cycle in cycles:
        local = edges(cycle)
        if len(cycle) == 2:
            fixed.append(local[0])
        elif len(cycle) % 2 == 0:
            fixed.extend(local[::2])
        else:
            odd.append(local)
    for signs in product((0, 1), repeat=(len(odd) + 1) // 2):
        for rotations in product(*(range(len(c)) for c in odd)):
            selected = list(fixed)
            for j, (cycle, rotation) in enumerate(zip(odd, rotations)):
                take_more = signs[j // 2] ^ (j % 2)
                ordered = cycle[rotation:] + cycle[:rotation]
                selected.extend(ordered[0 if take_more else 1::2])
            yield selected


def check_lower_cover(lengths):
    n = sum(lengths)
    pairs = list(combinations(range(n), 2))
    numerator = {pair: Counter() for pair in pairs}
    moments = Counter()
    cases = 0
    for selected in zero_forests(cycles_of_lengths(lengths)):
        paths = path_components(n, selected)
        q, part = qvalues(n, paths)
        assert abs(2 * len(paths) - n) <= 1
        for u, v in pairs:
            moments[u, v] += q[u] * q[v]
            if part[u] != part[v]:
                numerator[u, v][len(paths)] += q[u] * q[v]
        cases += 1
    for uv, counts in numerator.items():
        assert moments[uv] <= cases
        chance = sum(Fraction(mass, 2 * (parts - 1) * cases) for parts, mass in counts.items())
        assert chance <= Fraction(1, n - (3 if n % 2 else 2))
    return cases


if __name__ == "__main__":
    print(f"Ordered and oriented completions tested: {check_completion_formula()}")
    for lengths in ((4, 4, 4), (5, 5, 5), (7, 6, 4), (10, 4, 4)):
        print("Maximum-side cover", lengths, "pairs and cut patterns", check_upper_cover(lengths))
    # Different portions of a single long cycle also have independent endpoint counts.
    print("32-cycle", check_upper_cover((32,), [(0, 15), (1, 17), (3, 20)]))
    for lengths in ((2, 2, 4), (3, 5), (2, 3, 5), (2, 3, 4), (3, 5, 7), (2, 3, 3, 7)):
        print("Minimum-side derangement", lengths, "forests", check_lower_cover(lengths))
