"""Check all source words by enumerating left independent-set choices."""

from collections import Counter
from fractions import Fraction

from vector_label_certificate import EDGES


def count_all_words(edges):
    width = 15
    rows = [0] * width
    incidence = [0] * (2 * width)
    assert len({(u, v) for u, v, _ in edges}) == len(edges) == 45
    for u, v, label in edges:
        rows[u] |= 1 << v
        incidence[u] ^= 1 << (label - 1)
        incidence[width + v] ^= 1 << (label - 1)
    # On choosing a subset of odd left vertices, every odd right vertex
    # outside its neighbourhood can be added to the independent set.
    neighbours = [0] * (1 << width)
    for subset in range(1, 1 << width):
        low = subset & -subset
        neighbours[subset] = rows[low.bit_length() - 1] | neighbours[subset ^ low]
    full = (1 << width) - 1
    word_counts = Counter()
    for word in range(1 << width):
        syndrome = sum(((bits & word).bit_count() % 2) << v
                       for v, bits in enumerate(incidence))
        word_counts[syndrome] += 1
    assert len(word_counts) == 2048 and set(word_counts.values()) == {16}
    total = 0
    for syndrome, count in word_counts.items():
        left = syndrome & full
        right = syndrome >> width
        chosen = left
        best = right.bit_count()
        while chosen:
            size = chosen.bit_count() + (right & ~neighbours[chosen]).bit_count()
            best = max(best, size)
            chosen = (chosen - 1) & left
        total += count * best
    return total


def main():
    total = count_all_words(EDGES)
    ceiling = 1 - Fraction(total, (1 << 15) * len(EDGES) * 52)
    assert total == 310976 and ceiling == Fraction(1193221, 1198080)
    print(f"32768 source words, 2048 syndromes, independent-set total {total}; ceiling {ceiling}.")


if __name__ == "__main__":
    main()
