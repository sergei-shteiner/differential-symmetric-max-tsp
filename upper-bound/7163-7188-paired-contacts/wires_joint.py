"""Exact finite synthesis test for a checker carrying one adjacent contact.

Run with Python 3 and NumPy. All arithmetic in the feasibility checker is
integer. Small signed linear systems describe every possible choice of edge
rewards in {0,1,2}. No numerical optimization or tolerance is used.
"""
from itertools import combinations, permutations

import numpy as np

from transfer_rails import forest


def integer_feasible(matrix, rhs, low, high):
    """Propagate integer interval bounds, then split any undetermined variable."""
    positive = matrix > 0
    negative = matrix < 0

    def visit(low, high):
        while True:
            minimum = positive @ low - negative @ high
            slack = rhs - minimum
            if np.min(slack) < 0:
                return False
            new_low = low.copy()
            new_high = high.copy()
            for j in range(len(low)):
                new_high[j] = min(high[j], low[j] + np.min(slack[positive[:, j]], initial=3))
                new_low[j] = max(low[j], high[j] - np.min(slack[negative[:, j]], initial=3))
            if np.any(new_low > new_high):
                return False
            if np.array_equal(new_low, low) and np.array_equal(new_high, high):
                break
            low, high = new_low, new_high
        if np.array_equal(low, high):
            return True
        split = int(np.argmax(high - low))
        for value in range(low[split], high[split] + 1):
            next_low, next_high = low.copy(), high.copy()
            next_low[split] = next_high[split] = value
            if visit(next_low, next_high):
                return True
        return False

    return visit(low, high)


def check_size(n):
    edges = list(combinations(range(n), 2))
    index = {e: i for i, e in enumerate(edges)}
    powers = 2 ** np.arange(len(edges))
    forests, degrees, canonical_a, canonical_b = [], [], [], []
    for size in range(n):
        for selected in combinations(edges, size):
            degree = forest(n, selected)
            if degree is None:
                continue
            mask = sum(1 << index[e] for e in selected)
            forests.append(mask)
            degrees.append(degree)
            if max(degree[:2]) <= 1 and degree[2:5] == [2, 2, 2]:
                canonical_a.append(mask)
            if degree[:2] == [2, 2] and max(degree[2:4]) <= 1 and degree[4] == 1:
                canonical_b.append(mask)

    d = np.array(degrees)
    available = (d[:, :4] < 2).astype(int)
    z = 2 - d[:, 4]
    masks = np.array(forests)
    incidence = ((masks[:, None] & powers) != 0).astype(np.int8)
    losses = np.full(len(forests), 99)
    # Distinct checker and contact bits may be decoded by paying their source
    # equality of weight 1/2. This is weaker than requiring one common bit.
    for checker in (0, 1):
        for contact in (0, 1):
            profile = np.array([checker, contact, 1 - checker, 1 - checker])
            errors = np.sum(available != profile, axis=1)
            errors += 2 * (z % 2 != 1 - contact) + (checker != contact)
            doubled = available.sum(axis=1) + 2 * z + errors - 2
            losses = np.minimum(losses, (doubled + 1) // 2)

    # The top ports play distinct logical roles under the two-bit decoder.
    relabel = [(0, 1, *bottom, 4, *extra)
               for bottom in ((2, 3), (3, 2)) for extra in permutations(range(5, n))]

    def image(mask, perm):
        return sum(1 << index[tuple(sorted((perm[u], perm[v])))]
                   for i, (u, v) in enumerate(edges) if mask & (1 << i))

    checked, propagated = 0, 0
    for a_mask in canonical_a:
        if any(image(a_mask, p) < a_mask for p in relabel):
            continue
        stabilizer = [p for p in relabel if image(a_mask, p) == a_mask]
        for b_mask in canonical_b:
            if any(image(b_mask, p) < b_mask for p in stabilizer):
                continue
            checked += 1
            union = a_mask | b_mask
            inside = (masks & union) == masks
            columns = (powers & union) != 0
            a = ((powers[columns] & a_mask) != 0).astype(np.int8)
            b = ((powers[columns] & b_mask) != 0).astype(np.int8)
            internal = incidence[inside][:, columns]
            matrix, rhs = internal - a, -losses[inside]
            if np.any(2 * np.minimum(matrix, 0).sum(axis=1) > rhs):
                continue
            if np.any(2 * np.minimum(internal - b, 0).sum(axis=1) > rhs + 1):
                continue
            propagated += 1
            matrix = np.vstack((matrix, a - b, b - a))
            rhs = np.concatenate((rhs, (1, -1)))
            assert not integer_feasible(matrix, rhs, np.zeros(len(a), dtype=int),
                                        2 * np.ones(len(a), dtype=int))
    print(f"{n} cities: {len(forests):,} forests, {checked:,} canonical pairs, "
          f"{propagated:,} exact feasibility tests, no solutions.")


if __name__ == "__main__":
    for size in (5, 6, 7):
        check_size(size)
