"""Finite tour, forest and contraction checks. No external packages."""
from functools import lru_cache
from itertools import combinations, permutations
from random import Random


def edge(u, v):
    return min(u, v), max(u, v)


def joins(tour):
    return tuple(edge(tour[i-1], v) for i, v in enumerate(tour))


@lru_cache(maxsize=None)
def tours(n):
    return tuple((0, *tail) for tail in permutations(range(1, n)) if tail[0] < tail[-1])


def complete(n, c, selected):
    """Preserve selected alternating path edges while avoiding X-X."""
    graph = [[] for _ in range(n)]
    for u, v in selected:
        assert u < c <= v
        graph[u].append(v)
        graph[v].append(u)
    visited = set()
    groups = {"CC": [], "XX": [], "XC": []}
    for v in range(n):
        if len(graph[v]) > 1 or v in visited:
            continue
        path = [v]
        while True:
            visited.add(path[-1])
            options = [x for x in graph[path[-1]] if x not in visited]
            if not options:
                break
            assert len(options) == 1
            path.append(options[0])
        first_c, last_c = path[0] < c, path[-1] < c
        if first_c == last_c:
            groups["CC" if first_c else "XX"].append(path)
        else:
            groups["XC"].append(path[::-1] if first_c else path)
    if not visited:
        # A supplied tour can have every edge selected.
        cycle = [0]
        while len(cycle) < n:
            cycle.append(next(w for w in graph[cycle[-1]] if w not in cycle))
        result = cycle
    else:
        assert len(visited) == n
        assert len(groups["CC"]) - len(groups["XX"]) == 2*c-n >= 0
        paths = []
        for bad, good in zip(groups["XX"], groups["CC"]):
            paths.extend((bad, good))
        paths.extend(groups["CC"][len(groups["XX"]):])
        paths.extend(groups["XC"])
        result = [v for path in paths for v in path]
    assert sorted(result) == list(range(n))
    result_edges = set(joins(result))
    assert selected <= result_edges
    assert all(u < c for u, _ in result_edges)
    return result


def all_forests():
    count = 0
    for n in range(3, 9):
        for c in range((n+1)//2, n):
            cross = list((u, v) for u in range(c) for v in range(c, n))
            bits = {e: 1 << i for i, e in enumerate(cross)}
            masks = set()
            for tour in tours(n):
                available = sum(bits.get(e, 0) for e in joins(tour))
                remaining = available
                while remaining:
                    masks.add(remaining)
                    remaining = (remaining-1) & available
            for mask in masks | {0}:
                complete(n, c, {e for i, e in enumerate(cross) if mask & (1 << i)})
            count += len(masks) + 1
    return count


def normalize(tour, costs, c):
    tour = list(tour)
    while True:
        adjacent = [edge(v, tour[(i+1) % len(tour)]) for i, v in enumerate(tour)]
        xx = next((i for i, (v, _) in enumerate(adjacent) if v >= c), None)
        cc = next((i for i, (_, w) in enumerate(adjacent) if w < c), None)
        if xx is None or cc is None:
            return tour
        i, j = sorted((xx, cc))
        new = tour[:i+1] + tour[i+1:j+1][::-1] + tour[j+1:]
        assert sum(costs[e] for e in joins(new)) >= sum(costs[e] for e in adjacent)
        assert sum(u >= c for u, v in joins(new)) == sum(u >= c for u, v in adjacent)-1
        tour = new


def contract(tour, c):
    start = next(i for i, v in enumerate(tour) if v < c)
    order = tour[start:] + tour[:start]
    runs = []
    for v in order:
        if v >= c and runs[-1][-1] >= c:
            runs[-1].append(v)
        else:
            runs.append([v])
    blocks = sorted(runs, key=lambda group: group[0] >= c)
    assert len(blocks) == len(tour) - max(len(tour)-2*c, 0)
    ports = {}
    for i, path in enumerate(runs):
        if len(path) > 1:
            neighbours = (runs[i-1], runs[(i+1) % len(runs)])
            ports[blocks.index(path)] = {blocks.index(neighbours[0]): path[0],
                                         blocks.index(neighbours[1]): path[-1]}
    return blocks, ports


def lifted(order, blocks, ports, positive):
    expanded = []
    for i, index in enumerate(order):
        block = blocks[index]
        if index in ports:
            prev, nxt = order[i-1], order[(i+1) % len(order)]
            enter = ports[index][prev] if edge(prev, index) in positive else None
            leave = ports[index][nxt] if edge(index, nxt) in positive else None
            if enter == block[-1] or leave == block[0]:
                block = block[::-1]
            assert enter is None or enter == block[0]
            assert leave is None or leave == block[-1]
        expanded.extend(block)
    assert sorted(expanded) == list(range(len(expanded)))
    return expanded


def check_instance(c, n, unit, low, rng):
    # prices are already centered; low/unit is an arbitrary rational L >= 1
    cost = {}
    for u, v in combinations(range(n), 2):
        if v < c:
            cost[u,v] = 0
        elif u < c:
            cost[u,v] = rng.choice((0, unit))
        else:
            cost[u,v] = rng.choice((-2*low, -low, unit-low))
    def score(tour):
        return sum(cost[e] for e in joins(tour))
    candidates = tours(n)
    scores = [score(t) for t in candidates]
    optimum = max(scores)
    tour = normalize(candidates[scores.index(optimum)], cost, c)
    assert score(tour) == optimum
    b = max(n-2*c, 0)
    internal = {e for e in joins(tour) if e[0] >= c}
    assert len(internal) == b
    inside = sum(cost[e] for e in internal)
    blocks, ports = contract(tour, c)
    size = len(blocks)
    if size < 3:
        # The algorithm enumerates this whole fixed-size instance.
        assert n <= 2*b+5
        return 0
    assert len(blocks) - c <= c
    group_order = [x for group in blocks for x in group]
    assert min(scores) <= score(group_order) <= inside+2*unit
    positive = set()
    for i, j in combinations(range(size), 2):
        if not (i < c <= j):
            continue
        if j in ports and i not in ports[j]:
            continue
        u = blocks[i][0]
        v = ports[j][i] if j in ports else blocks[j][0]
        if cost[edge(u, v)] == unit:
            positive.add((i, j))
    weights = []
    for candidate in tours(size):
        selected = positive.intersection(joins(candidate))
        weights.append(len(selected))
        repaired = complete(size, c, selected)
        paid = positive.intersection(joins(repaired))
        expanded = lifted(repaired, blocks, ports, paid)
        recovered = set(joins(expanded))
        assert {e for e in recovered if e[0] >= c} == internal
        assert score(expanded) >= inside + len(selected)*unit
    assert inside + unit*max(weights) == optimum
    return len(weights)


def check_spread(n, c, unit, low, uniform, rng):
    x = n-c
    b = x-c
    assert b > 0
    cross = {e for e in combinations(range(n), 2) if e[0] < c <= e[1] and rng.randrange(2)}
    penalties = {e: low if uniform else rng.choice((2*low, low, low-unit))
                 for e in combinations(range(c, n), 2)}
    costs = {e: unit*int(e in cross)-penalties.get(e, 0) for e in combinations(range(n), 2)}
    ordered = sorted(penalties.values())
    bottom = sum(ordered[:b])
    top = sum(ordered[-b:])
    mean_numerator = 2*sum(ordered)  # x times expected X-path penalty
    passes = 7*x*top <= 6*x*bottom + mean_numerator
    assert passes or not uniform
    candidates = tours(n)
    scores = [sum(costs[e] for e in joins(t)) for t in candidates]
    rewards = [unit*len(cross.intersection(joins(t))) for t in candidates]
    H = max(rewards)
    bonus = min(2*unit, H)
    assert max(scores) <= H-bottom
    assert x*min(scores) <= x*bonus-mean_numerator
    for tour, h in zip(candidates, rewards):
        normalized = normalize(tour, costs, c)
        recovered = set(joins(normalized))
        assert cross.intersection(joins(tour)) <= recovered
        assert len(recovered.intersection(penalties)) == b
        score = sum(costs[e] for e in recovered)
        assert score >= h-top
        if passes and 7*h >= 6*H+bonus:
            assert 7*score >= 6*max(scores)+min(scores)
    return passes


if __name__ == "__main__":
    forests = all_forests()
    rng = Random(231983)
    cases = expanded = 0
    for n in range(3, 9):
        for c in range(1, n):
            for unit, low in ((1,1), (3,7), (1,19)):
                expanded += check_instance(c, n, unit, low, rng)
                cases += 1
    spread_fixtures = [check_spread(n, c, 2, 5, uniform, rng)
                       for n in range(3, 9) for c in range(1, (n+1)//2)
                       for uniform in (False, True)]
    print(f"{sum(spread_fixtures)}/{len(spread_fixtures)} unbounded-deficit fixtures "
          f"satisfied the sorted-penalty test.")
    print(f"{forests} distinct feasible alternating masks; {cases} signed instances; "
          f"{expanded} binary block tours repaired, oriented and expanded.")
