"""Recompute the finite predicate and its lifted matching costs by augmenting paths."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


BASE_ROWS = (25, 7, 22, 14, 25)


def lift(sheets):
    rows = [set() for _ in range(5 * sheets)]
    for left, mask in enumerate(BASE_ROWS):
        for right in range(5):
            if mask >> right & 1:
                # A cyclic shift is a bijection on every individual edge.
                shift = (left + 1) * (right + 2)
                for sheet in range(sheets):
                    rows[left * sheets + sheet].add(right * sheets + (sheet + shift) % sheets)
    assert all(len(row) == 3 for row in rows)
    return rows


def matching_size(rows, active_left, active_right):
    partner = {}

    def augment(u, seen):
        for v in rows[u] & active_right:
            if v in seen:
                continue
            seen.add(v)
            if v not in partner or augment(partner[v], seen):
                partner[v] = u
                return True
        return False

    for u in active_left:
        augment(u, set())
    return len(partner)


def copies(vertices, sheets):
    return {sheets * v + i for v in vertices for i in range(sheets)}


def main():
    covers = {d: lift(d) for d in (1, 2, 3, 5)}
    histogram = Counter()
    for size in range(0, 11, 2):
        for odd in combinations(range(10), size):
            left = {v for v in odd if v < 5}
            right = {v - 5 for v in odd if v >= 5}
            base = matching_size(covers[1], left, right)
            histogram[size - base] += 1
            for sheets, rows in covers.items():
                matched = matching_size(rows, copies(left, sheets), copies(right, sheets))
                assert matched == sheets * base
    assert [histogram[i] for i in range(6)] == [1, 15, 99, 221, 145, 31]
    mean = Fraction(sum(loss * n for loss, n in histogram.items()), 512)
    ceiling = 1 - mean / (2 * 26 * 15)
    assert ceiling == Fraction(132583, 133120)
    print(f"512 even syndromes, four covers; mean loss {mean}, ceiling {ceiling}.")


if __name__ == "__main__":
    main()
