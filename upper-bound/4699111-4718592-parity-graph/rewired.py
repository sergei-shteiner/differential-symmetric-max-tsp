"""Rebuild and independently verify the witnesses for the rewired fifteen-input graph."""

from fractions import Fraction
from functools import reduce
from operator import xor
from pathlib import Path
import sys

from check_labelled_words import count_all_words
from vector_label_certificate import independent, make_syndromes

HERE = Path(__file__).resolve().parent


def main():
    edges = [tuple(map(int, line.split())) for line in
             (HERE / "rewired_edges.txt").read_text().splitlines()]
    for label in range(1, 16):
        assert sum(c == label for _, _, c in edges) == 3
    for part in (0, 1):
        for i in range(15):
            incident = [edge[2] for edge in edges if edge[part] == i]
            assert len(incident) == len(set(incident)) == 3 and reduce(xor, incident) == 0
    _, syndromes = make_syndromes(edges)
    witnesses = [(s, independent(s, edges)) for s in sorted(syndromes)]
    score = sum(chosen.bit_count() for _, chosen in witnesses)
    assert len(witnesses) == 2048 and score == 19481
    total = count_all_words(edges)
    assert total == 16 * score == 311696
    wire_cost = 8 * (1 + Fraction(11, 5))
    ceiling = 1 - Fraction(total, 2**15 * 45) / (2 * wire_cost)
    assert ceiling == Fraction(4699111, 4718592)
    rows = "".join(f"{s}\t{chosen}\n" for s, chosen in witnesses)
    table = HERE / "rewired_witnesses.tsv"
    if "--emit" in sys.argv:
        table.write_text(rows)
    assert rows == table.read_text()
    print(f"32768 words, total {total}; two independent counts; ceiling {ceiling}.")


if __name__ == "__main__":
    main()
