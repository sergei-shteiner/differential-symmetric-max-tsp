"""Exhaust the local finite checks for the bi-wheel to binary TSP reduction."""

from itertools import combinations, permutations, product


SELECTOR = ((0, 4), (0, 6), (1, 5), (1, 7), (2, 5), (2, 6), (3, 4), (3, 7), (4, 5))


def forest(n, edges):
    parent = list(range(n))
    degree = [0] * n

    def root(vertex):
        while parent[vertex] != vertex:
            vertex = parent[vertex]
        return vertex

    for a, b in edges:
        degree[a] += 1
        degree[b] += 1
        x, y = root(a), root(b)
        if x == y or degree[a] > 2 or degree[b] > 2:
            return None
        parent[x] = y
    return degree


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def check_selector():
    minima = [16] * 16
    for internal in subsets(SELECTOR):
        degree = forest(8, internal)
        if degree is None:
            continue
        for demand in product(range(3), repeat=4):
            mask = sum((value % 2) << v for v, value in enumerate(demand))
            used = [d + (demand[v] if v < 4 else 0) for v, d in enumerate(degree)]
            if max(used) <= 2:
                deficit = 16 - sum(used)
                minima[mask] = min(minima[mask], deficit)
                distance = min((mask ^ x).bit_count() for x in (3, 12))
                assert distance <= deficit
                # Clauses use only socket 2. Their private socket 3 may carry
                # either one or two clique incidences and its deficit is free.
                left_only = min(((mask ^ x) & 7).bit_count() for x in (3, 12))
                assert left_only <= deficit - (2 - used[3])
    assert [s for s, z in enumerate(minima) if not z] == [3, 12]
    print("Selector minimum zero incidences by external mask 0..15:", minima)


def check_hubs():
    # Two complete four-city hubs. City 3 (resp. 7) is the backbone port.
    # Signal paths are contracted to individual edges between the two hubs.
    def permitted(a, b, idle):
        return a // 4 == b // 4 or (abs(a - b) == 4 and min(a, b) in idle)

    for idle in subsets((0, 1, 2)):
        witness = None
        # Sockets of active contacts are occupied by their selector paths.
        free = [v + side for side in (0, 4) for v in idle]
        for perm in permutations(free):
            path = (3, *perm, 7)
            pairs = list(zip(path, path[1:]))
            if not all(permitted(a, b, idle) for a, b in pairs):
                continue
            crossed = {min(a, b) for a, b in pairs if a // 4 != b // 4}
            if crossed == set(idle):
                witness = path
                break
        assert bool(witness) == bool(len(idle) % 2)

    # The private backbone city's degree in the tour is two. Each signal bit
    # is the parity of its used good clique edges, even if both are used.
    for internal in subsets(tuple(combinations(range(4), 2))):
        degree = forest(4, internal)
        if degree is None:
            continue
        observed = sum((degree[i] % 2) << i for i in range(3))
        for spine in (0, 1):
            hub_deficit = 2 - degree[3] - spine
            if hub_deficit < 0:
                continue
            for predicted in range(8):
                bad = int(predicted.bit_count() % 2 == 0)
                discrepancies = (predicted ^ observed).bit_count()
                assert bad <= discrepancies + hub_deficit + (1 - spine)
    print("All eight clause masks and the complete left-hub soundness table passed.")


if __name__ == "__main__":
    check_selector()
    check_hubs()
