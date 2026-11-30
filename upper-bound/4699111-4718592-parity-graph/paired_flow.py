"""Independent exact checks for paired sockets, matchings and their covers."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "7163-7188-paired-contacts"))
from transfer_rails import SELECTOR, forest, subsets


def check_selector():
    profiles = ((1, 1, 0, 0), (0, 0, 1, 1))
    cases = 0
    for internal in subsets(SELECTOR):
        degree = forest(8, internal)
        if degree is None:
            continue
        for ports in product(range(3), repeat=4):
            if any(degree[i] + ports[i] > 2 for i in range(4)):
                continue
            deficit = 16 - sum(degree) - sum(ports)
            assert min(sum(abs(a - b) for a, b in zip(ports, p)) for p in profiles) <= deficit
            cases += 1
    return cases


def matching_loss(n, arcs, mask):
    """Try all supported rows in a matching, with distinct destination columns."""
    choices = [(0, 0)]
    for i in range(n):
        if mask >> i & 1:
            more = []
            for count, used in choices:
                for u, v in arcs:
                    if u == i and mask >> v & 1 and not used >> v & 1:
                        more.append((count + 1, used | (1 << v)))
            choices.extend(more)
    return 2 * (mask.bit_count() - max(count for count, _ in choices))


def repair_cost(n, arcs, word):
    """Optimize the integer circulation by cancelling negative residual cycles."""
    root = 2 * n
    # Each element is a residual arc [from, to, cost, remaining capacity].
    # Reversing a unit of flow uses the arc at the paired index i ^ 1.
    residual = []

    def add(u, v, cost):
        residual.extend(([u, v, cost, 1], [v, u, -cost, 0]))

    for i in range(n):
        add(i, n + i, 1 - 2 * ((word >> i) & 1))
        add(root, i, 1)
        add(n + i, root, 1)
    for i, j in arcs:
        add(n + i, j, 0)
    result = word.bit_count()
    while True:
        costs = [0] * (root + 1)
        previous = [-1] * (root + 1)
        for _ in costs:
            last = None
            for idx, (u, v, cost, remaining) in enumerate(residual):
                if remaining and costs[u] + cost < costs[v]:
                    costs[v] = costs[u] + cost
                    previous[v] = idx
                    last = v
            if last is None:
                return result
        v = last
        for _ in costs:
            v = residual[previous[v]][0]
        start = v
        delta = 0
        while True:
            idx = previous[v]
            u, _, cost, remaining = residual[idx]
            assert remaining == 1
            residual[idx][3] = 0
            residual[idx ^ 1][3] = 1
            delta += cost
            v = u
            if v == start:
                break
        assert delta < 0
        result += delta


def main():
    cases = check_selector()
    possible = list(product(range(3), repeat=2))
    checked = 0
    for mask in range(2 ** len(possible)):
        arcs = [e for k, e in enumerate(possible) if mask >> k & 1]
        losses = [matching_loss(3, arcs, b) for b in range(8)]
        for word in range(8):
            expected = min(value + (word ^ b).bit_count() for b, value in enumerate(losses))
            assert repair_cost(3, arcs, word) == expected
            checked += 1
    arcs = [(i, j) for i, j in possible if i != j]
    scores = [repair_cost(3, arcs, w) for w in range(8)]
    assert scores == [0, 1, 1, 0, 1, 0, 0, 0]
    for d in (2, 3, 4):
        for shifts in ([1] * len(arcs), [i * i for i in range(len(arcs))]):
            lift = [(i * d + s, j * d + (s + offset) % d)
                    for (i, j), offset in zip(arcs, shifts) for s in range(d)]
            for word, score in enumerate(scores):
                lifted_word = sum(((word >> i) & 1) << (i * d + s)
                                  for i in range(3) for s in range(d))
                assert repair_cost(3 * d, lift, lifted_word) == d * score
    ceiling = 1 - Fraction(sum(scores), 8 * 3) / (2 * Fraction(128, 5))
    assert ceiling == Fraction(2043, 2048)
    print(f"{cases} legal selector states; all {checked} three-index graph/word pairs; "
          f"six covers; triangle example {ceiling}.")


if __name__ == "__main__":
    main()
