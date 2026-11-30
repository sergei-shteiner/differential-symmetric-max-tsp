"""Check smaller two-traversal parity gadgets against the eight-city Fig. 45."""

from functools import lru_cache
from itertools import combinations, permutations, product


def edge(a, b):
    low, high = sorted((a, b))
    return 1 << (high * (high - 1) // 2 + low)


def path_mask(vertices):
    return sum(edge(a, b) for a, b in zip(vertices, vertices[1:]))


def paths(n, start, stop):
    others = sorted(set(range(n)) - {start, stop})
    for order in permutations(others):
        yield (start, *order, stop)


# Top row 0,4,5,1. The left side is 0,6,2 and the right side is 1,7,3.
REFERENCE = (path_mask((0, 4, 5, 1)) | path_mask((0, 6, 2))
             | path_mask((1, 7, 3)) | edge(2, 5) | edge(3, 4))
PORTS = tuple(combinations(range(4), 2))
DEMANDS = tuple(product(range(2), repeat=4))


@lru_cache(maxsize=None)
def local_profiles(n, graph):
    """Return (external demand, linked port pairs, local component count)."""
    edges = [(i, j) for i, j in combinations(range(n), 2) if graph & edge(i, j)]
    profiles = set()
    for bits in range(1 << len(edges)):
        degree = [0] * n
        component = list(range(n))
        count = n
        for index, (a, b) in enumerate(edges):
            if not (bits >> index) & 1:
                continue
            degree[a] += 1
            degree[b] += 1
            left, right = component[a], component[b]
            if max(degree[a], degree[b]) > 2 or left == right:
                break
            component = [left if old == right else old for old in component]
            count -= 1
        else:
            for demand in DEMANDS:
                if any(degree[i] + demand[i] > 2 for i in range(4)):
                    continue
                links = sum(edge(i, j) for i, j in PORTS if demand[i] and demand[j]
                            and component[i] == component[j])
                profiles.add((demand, links, count))
    return profiles


def main():
    ref = local_profiles(8, REFERENCE)
    def best_original(demand, allowed):
        return min(c for ext, links, c in ref if ext == demand and links & ~allowed == 0)

    cost = {(demand, allowed): best_original(demand, allowed)
            for demand in DEMANDS for allowed in range(64)}
    for n, expect in [(4, (3, 0)), (5, (29, 0)), (6, (250, 2)), (7, (2184, 10))]:
        unions = set()
        bottom = [path_mask(p) for p in paths(n, 2, 3)]
        forbidden = [path_mask(p) for a in (0, 1) for b in (2, 3) for p in paths(n, a, b)]
        for p in paths(n, 0, 1):
            internal_order = [v for v in p if v >= 4]
            if internal_order == sorted(internal_order):
                top = path_mask(p)
                unions.update(top | path for path in bottom)
        plausible = [g for g in unions if not any(g & p == p for p in forbidden)]
        assert (len(unions), len(plausible)) == expect
        dominated = [g for g in plausible if all(cost[d, links] <= c
                     for d, links, c in local_profiles(n, g))]
        assert not dominated
        print(f"{n} cities, {len(unions)} path unions, {len(plausible)} survive the "
              "Hamilton-path test, zero pass the forest test.")


if __name__ == "__main__":
    main()
