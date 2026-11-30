"""Rational dual certificates for the four-port parity gadget budget.

SciPy's LP solver proposes multipliers. All bounds used by the theorem are
subsequently checked against the integer rows with fractions.Fraction.
Run with Python 3 and scipy installed.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product

import numpy as np
from scipy.optimize import linprog


# Four ports in the order top left, top right, bottom left, bottom right
# from Karpinski and Schmied, Figure 45. The other four vertices are internal.
ORIGINAL = ((0, 4), (4, 5), (5, 1), (0, 6), (6, 2),
            (1, 7), (7, 3), (2, 5), (3, 4))


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def forest_state(n, edges):
    """Four port degrees and port component labels, or None for a non-forest."""
    degree = [0] * n
    component = list(range(n))
    for i, j in edges:
        a, b = component[i], component[j]
        if degree[i] == 2 or degree[j] == 2 or a == b:
            return None
        degree[i] += 1
        degree[j] += 1
        component = [a if x == b else x for x in component]
    return tuple(degree[:4]), tuple(component.index(x) for x in component[:4])


def environments():
    """Each attached port belongs to one outside path or one outside stub."""
    result = set()
    for links in subsets(tuple(combinations(range(4), 2))):
        state = forest_state(4, links)
        if state is None or max(state[0]) > 1:
            continue
        degrees, partition = state
        for degrees_with_stubs in product(*(range(d, 2) for d in degrees)):
            result.add((degrees_with_stubs, partition))
    return sorted(result)


@lru_cache(maxsize=None)
def compatible(inside, outside):
    degree, partition = inside
    ext_degree, ext_partition = outside
    if any(d + e > 2 for d, e in zip(degree, ext_degree)):
        return False
    component = list(partition)
    for i, j in enumerate(ext_partition):
        if i == j:
            continue
        a, b = component[i], component[j]
        if a == b:
            return False
        component = [a if x == b else x for x in component]
    return True


def reference_table():
    states = [(forest_state(8, forest), len(forest)) for forest in subsets(ORIGINAL)]
    reference = {outside: max(count for state, count in states
                              if state is not None and compatible(state, outside))
                 for outside in environments()}
    assert len(reference) == 43

    # These are precisely the relabellings used to identify witness pairs.
    pairs = {frozenset((0, 1)), frozenset((2, 3))}
    for perm in permutations(range(4)):
        if {frozenset(perm[:2]), frozenset(perm[2:])} != pairs:
            continue
        for (deg, part), value in reference.items():
            newdeg = tuple(deg[i] for i in perm)
            newpart = tuple(next(j for j in range(4) if part[perm[j]] == part[i])
                            for i in perm)
            assert reference[newdeg, newpart] == value
    return reference


def path_key(first, second):
    """Quotient internal relabelling, reversing either path, and swapping paths."""
    def relabel(p, q):
        labels = {p[0]: 0, p[-1]: 1, q[0]: 2, q[-1]: 3}
        for v in p:
            if v not in labels:
                labels[v] = len(labels)
        return tuple(labels[v] for v in p + q)
    return min(relabel(p, q) for i, j in ((first, second), (second, first))
               for p in (i, i[::-1]) for q in (j, j[::-1]))


def path_pairs(n):
    seen = set()
    for interior in permutations(v for v in range(n) if v not in (0, 1)):
        # The first path defines a canonical numbering of its internal vertices.
        if [v for v in interior if v >= 4] != list(range(4, n)):
            continue
        first = (0, *interior, 1)
        for middle in permutations(v for v in range(n) if v not in (2, 3)):
            second = (2, *middle, 3)
            key = path_key(first, second)
            if key not in seen:
                seen.add(key)
                yield first, second


def path_edges(path):
    return tuple(tuple(sorted((a, b))) for a, b in zip(path, path[1:]))


def find_certificate(n, first, second, loss):
    p, q = path_edges(first), path_edges(second)
    edges = sorted(set(p) | set(q))
    rows, rhs = [], []
    for forest in subsets(edges):
        state = forest_state(n, forest)
        if state is not None:
            rows.append([int(e in forest) for e in edges])
            rhs.append(loss(state))
    a = [int(e in p) for e in edges]
    b = [int(e in q) for e in edges]
    # Unknowns are all edge weights, K, and an artificial common slack S.
    # K=S=0, weights=0 need not be feasible, but S=7 always suffices.
    m = len(edges)
    inequalities = np.column_stack((rows, -np.ones((len(rows), 2), dtype=int)))
    equalities = [a + [-1, 0], b + [-1, 0]]
    candidate = linprog([0] * m + [1, 1000], inequalities, -np.array(rhs),
                        equalities, [0, 0], bounds=(0, None), method="highs")
    if not candidate.success:
        raise RuntimeError(candidate.message)

    def rational(x):
        return Fraction(float(x)).limit_denominator(65536)
    y = [(j, rational(-v)) for j, v in enumerate(candidate.ineqlin.marginals)
         if abs(v) > 1e-8]
    za, zb = map(rational, candidate.eqlin.marginals)

    # Exact weak duality when S=0. No floating solver status is a proof.
    assert all(t >= 0 for _, t in y)
    for i in range(m):
        assert za*a[i] + zb*b[i] <= sum(t for j, t in y if rows[j][i])
    assert sum(t for _, t in y) - za - zb <= 1
    bound = sum(rhs[j]*t for j, t in y)
    assert bound >= 7
    return bound


def main():
    reference = reference_table()

    @lru_cache(maxsize=None)
    def loss(state):
        return 7 - min(value for env, value in reference.items() if compatible(state, env))

    # One exterior connection between the two canonical endpoints costs a unit.
    for x, y in [(0, 1), (2, 3)]:
        assert reference[forest_state(4, [(x,y)])] == 6

    expected = {4: (2, 8), 5: (7, 9), 6: (46, 7), 7: (324, 7)}
    for n, want in expected.items():
        bounds = [find_certificate(n, p, q, loss) for p, q in path_pairs(n)]
        assert (len(bounds), min(bounds)) == want
        print(f"{n} vertices: {len(bounds)} path-pair classes, "
              f"smallest certified lower bound {min(bounds)}", flush=True)


if __name__ == "__main__":
    main()
