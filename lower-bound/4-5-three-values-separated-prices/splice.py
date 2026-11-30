"""Splice two Hamilton tours while preserving the leading binary objective."""
from itertools import combinations


def edge(i, j):
    return (i, j) if i < j else (j, i)


def tour_edges(tour):
    return [edge(tour[i-1], v) for i, v in enumerate(tour)]


def defect_cover(weights):
    chosen = set()
    for i, j, k, l in combinations(range(len(weights)), 4):
        quartet = (i, j, k, l)
        if not chosen.isdisjoint(quartet):
            continue
        sums = {weights[i][j] + weights[k][l], weights[i][k] + weights[j][l],
                weights[i][l] + weights[j][k]}
        if len(sums) > 1:
            chosen.update(quartet)
    return chosen


def splice(first, second, cover):
    """Preserve every first-tour incidence at cover, losing at most 4|cover| second-tour edges."""
    n = len(first)
    if n < 3 or set(first) != set(second) or len(set(first)) != n or len(second) != n:
        raise ValueError("The two tours must permute the same set of at least three vertices.")
    cut_after = next((i for i in range(n) if first[i] not in cover
                      and first[(i+1) % n] not in cover), None)
    if cut_after is None:
        return list(first)
    vertices = list(first[cut_after+1:]) + list(first[:cut_after+1])
    fixed = set()
    tour = list(second)
    for x, y in zip(vertices, vertices[1:]):
        if x not in cover and y not in cover:
            continue
        i = tour.index(x)
        if edge(x, y) not in (edge(x, tour[i-1]), edge(x, tour[(i+1) % n])):
            if edge(x, tour[(i+1) % n]) in fixed:
                tour.reverse()
                i = n-1-i
            tour = tour[i:] + tour[:i]
            j = tour.index(y)
            assert edge(x, tour[1]) not in fixed and edge(y, tour[j+1]) not in fixed
            tour[1:j+1] = reversed(tour[1:j+1])
        fixed.add(edge(x, y))
    return tour
