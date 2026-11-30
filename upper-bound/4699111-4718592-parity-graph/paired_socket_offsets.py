"""Exhaust all pairings of signed sockets in four offsets of one parity test."""
from collections import Counter
from itertools import permutations, product


OFFSETS = (0, 3, 5, 6)


def unmatched(left, right):
    size = min(left.bit_count(), right.bit_count())
    if size == 1 and left == right and left.bit_count() == 1:
        size = 0
    return left.bit_count() + right.bit_count() - 2 * size


def search():
    distribution = Counter()
    best = (-1, None, None)
    bad_uniform_words = (1, 2, 4, 7)
    physical_masks = [sum((word ^ off) << (3 * j) for j, off in enumerate(OFFSETS))
                      for word in range(8)]
    for choice in range(64):
        partners = [list(range(4)) for _ in range(3)]
        for coord, sign in product(range(3), range(2)):
            if choice >> (2 * coord + sign) & 1:
                a, b = (j for j, off in enumerate(OFFSETS) if off >> coord & 1 == sign)
                partners[coord][a], partners[coord][b] = b, a
        # Each physical tap is indexed by its A-socket. Precompute the contribution
        # of each of its bits to the mask on the B-socket side.
        target = [3 * partners[i][a] + i for a in range(4) for i in range(3)]
        arrival = [0] * (1 << 12)
        scores = []
        for mask in range(1 << 12):
            if mask:
                bit = mask & -mask
                arrival[mask] = arrival[mask ^ bit] | (1 << target[bit.bit_length() - 1])
            scores.append(sum(unmatched(mask >> (3 * j) & 7, arrival[mask] >> (3 * j) & 7)
                              for j in range(4)))
        for word in range(8):
            assert scores[physical_masks[word]] == 6 * (word.bit_count() % 2)
        for coord in range(12):
            bit = 1 << coord
            for mask in range(1 << 12):
                if not (mask & bit):
                    a, b = scores[mask], scores[mask | bit]
                    scores[mask] = min(a, b + 1)
                    scores[mask | bit] = min(b, a + 1)
        bad_scores = tuple(scores[physical_masks[w]] for w in bad_uniform_words)
        total = sum(bad_scores)
        distribution[total] += 1
        if total > best[0]:
            best = (total, choice, bad_scores)
    return distribution, best


def check_degree_two():
    # Enumerate every pairwise-independent linear support at these dimensions.
    # Test its existence against every 2-regular biadjacency matrix independently
    # of the structural proof for arbitrary (possibly nonlinear) honest laws.
    for n in (2, 3, 4, 5):
        space = range(1 << n)
        subspaces = {frozenset({0})}
        for x in space:
            subspaces |= {sub | {r ^ x for r in sub} for sub in subspaces}
        laws = []
        for sub in subspaces:
            if all({((r >> i) & 1, (r >> j) & 1) for r in sub}
                   == {(0, 0), (0, 1), (1, 0), (1, 1)}
                   for i in range(n) for j in range(i)):
                laws.append(sum(1 << r for r in sub))
        perms = list(permutations(range(n)))
        graphs = {tuple((1 << a) | (1 << b) for a, b in zip(t, u))
                  for t in perms for u in perms if all(a != b for a, b in zip(t, u))}
        accepted_graphs = 0
        for graph in graphs:
            good = [word for word in space if any(
                all((graph[i] >> j) & 1 for i, j in zip(
                    (i for i in range(n) if word >> i & 1), image))
                for image in permutations(i for i in range(n) if word >> i & 1))]
            available = sum(1 << r for r in good)
            if not any(law & ~available == 0 for law in laws):
                continue
            accepted_graphs += 1
            # Upper bound via distance to a perfectly matchable word.
            total = sum(min((u ^ v).bit_count() for v in good) for u in space)
            assert 8 * total <= n * len(space), (graph, total)
        print(f"{n} inputs: {len(graphs)} degree-two graphs, {accepted_graphs} with an honest linear law.")


if __name__ == "__main__":
    check_degree_two()
    distribution, best = search()
    print("Four even offsets, 12 taps, 64 signed pairings.")
    print("Histogram of the sum of losses on the 8 base words:", sorted(distribution.items()))
    print("Maximum total, wiring, odd-word scores:", best)
