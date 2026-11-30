"""Enumerate the actual rotation components on fractionally regular simple supports."""

from collections import Counter
from itertools import combinations, permutations
from random import Random


def fractional_support(n, d, rng):
    """Average a simple directed d-factor with its transpose (units of 1/2)."""
    candidates = [p for p in permutations(range(n)) if all(p[i] != i for i in range(n))]
    rng.shuffle(candidates)
    arcs = set()
    for perm in candidates:
        entries = set(enumerate(perm))
        if arcs.isdisjoint(entries):
            arcs.update(entries)
            if len(arcs) == n * d:
                mass = Counter(tuple(sorted(pair)) for pair in arcs)
                assert max(mass.values()) <= 2
                assert all(sum(a for e, a in mass.items() if v in e) == 2*d for v in range(n))
                return mass
    return None


def minimum_forests(n, support):
    for size in range(n-1, -1, -1):
        states = {}
        for choice in combinations(support, size):
            parent = list(range(n))
            degrees = [0]*n

            def root(v):
                while parent[v] != v:
                    v = parent[v]
                return v

            for u, v in choice:
                a, b = root(u), root(v)
                degrees[u] += 1
                degrees[v] += 1
                if a == b or degrees[u] > 2 or degrees[v] > 2:
                    break
                parent[a] = b
            else:
                states[frozenset(choice)] = tuple(2-i for i in degrees)
        if states:
            return states
    raise AssertionError("the empty forest was omitted")


def certificate(n, d, mass, rng):
    states = minimum_forests(n, sorted(mass))
    neighbours = {}
    for forest in states:
        linked = set()
        for old in forest:
            for new in mass.keys()-forest:
                if set(old).isdisjoint(new):
                    continue
                other = forest.difference([old]).union([new])
                if other in states:
                    linked.add(other)
        neighbours[forest] = linked

    tests = slots_tested = 0
    base = min(states, key=lambda s: sorted(s))
    for trial in range(8):
        fixed = [0]*n
        costs = [1 if trial == 0 else rng.randrange(21) for _ in range(n)]
        forest = base
        while sum(fixed) < sum(states[base]):
            component = {forest}
            queue = [forest]
            for f in queue:
                for other in neighbours[f]-component:
                    if all(a <= b for a,b in zip(fixed, states[other])):
                        component.add(other)
                        queue.append(other)
            reachable = {v for f in component for v in range(n) if states[f][v] > fixed[v]}
            free = sum(states[forest])-sum(fixed)
            assert 4*len(reachable) >= d*free
            v = min(reachable, key=lambda x: (costs[x], x))
            forest = min((f for f in component if states[f][v] > fixed[v]), key=lambda s: sorted(s))
            fixed[v] += 1
            slots_tested += 1
        assert tuple(fixed) == states[forest]
        for threshold in set(costs):
            assert d*sum(q for q,c in zip(fixed,costs) if c>=threshold) <= 4*sum(c>=threshold for c in costs)
        assert d*sum(q*c for q,c in zip(fixed,costs)) <= 4*sum(costs)
        tests += 1
    return len(states), slots_tested, tests


def main():
    rng = Random(483920)
    totals = [0]*3
    graphs = irregular = 0
    for n in range(4,8):
        for d in range(1,n):
            for _ in range(2 if n < 7 else 1):
                mass = fractional_support(n, d, rng)
                if mass is None:
                    continue
                degrees = Counter(x for edge in mass for x in edge)
                irregular += int(len(set(degrees.values())) > 1)
                result = certificate(n, d, mass, rng)
                totals = [a+b for a,b in zip(totals, result)]
                graphs += 1
    assert irregular
    print(f"{graphs} supports ({irregular} irregular), {totals[0]} minimum forests, "
          f"{totals[1]} rotation-component checks, {totals[2]} weighted threshold checks")


if __name__ == "__main__":
    main()
