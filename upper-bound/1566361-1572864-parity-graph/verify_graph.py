"""Verify the fifteen-input parity test independently in Python and Lean 4.14."""

from fractions import Fraction
from functools import reduce
from operator import xor
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "4699111-4718592-parity-graph"
sys.path.insert(0, str(PREVIOUS))
from check_labelled_words import count_all_words
from vector_label_certificate import independent, make_syndromes


def check_graph():
    edges = [tuple(map(int, row.split())) for row in
             (HERE / "parity_edges.txt").read_text().splitlines()]
    assert len(edges) == len({(u, v) for u, v, _ in edges}) == 45
    for part in (0, 1):
        for vertex in range(15):
            labels = [e[2] for e in edges if e[part] == vertex]
            assert len(labels) == len(set(labels)) == 3 and reduce(xor, labels) == 0
    assert all(sum(c == label for _, _, c in edges) == 3 for label in range(1, 16))
    _, syndromes = make_syndromes(edges)
    score = sum(independent(s, edges).bit_count() for s in syndromes)
    assert (len(syndromes), score) == (2048, 19509)
    total = count_all_words(edges)
    assert total == 16 * score == 312144
    ceiling = 1 - Fraction(total, 32768 * 2 * 1152)
    assert Fraction(99, 100) < ceiling < Fraction(4699111, 4718592)
    print(f"{total} pins summed over 32768 words. Ceiling {ceiling} ({100*float(ceiling):.9f}%).",
          flush=True)


def main():
    check_graph()
    with tempfile.TemporaryDirectory(prefix="tsp-parity-lean-") as build:
        env = dict(os.environ, LEAN_PATH=build)
        for module in (PREVIOUS / "vector_label.lean", HERE / "parity_graph.lean"):
            output = str(Path(build) / f"{module.stem}.olean")
            subprocess.run(["lean", "-o", output, str(module)], cwd=module.parent,
                           env=env, check=True)
            print(f"Lean checked {module.stem}.", flush=True)


if __name__ == "__main__":
    main()
