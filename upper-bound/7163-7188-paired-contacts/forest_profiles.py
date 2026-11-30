"""Enumerate honest positive forests up to renaming their nonport vertices."""

from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import subprocess
import tempfile


def component_lengths(edges, minimum=1):
    if edges == 0:
        yield ()
    for first in range(minimum, edges + 1):
        for rest in component_lengths(edges - first, first):
            yield (first, *rest)


def templates(budget, active=(0, 1)):
    # Each component is a path represented by alternating vertex labels and
    # edge rewards. Label 4 denotes a fresh nonport at every occurrence.
    all_rows = set()
    saturated = tuple(v for v in range(4) if v not in active)
    for count in range((budget + 1) // 2, budget + 1):
        for lengths in component_lengths(count):
            starts = []
            degree = []
            for size in lengths:
                starts.append(len(degree))
                degree.extend([1] + [2] * (size - 1) + [1])
            middle = [i for i, d in enumerate(degree) if d == 2]
            ends = [i for i, d in enumerate(degree) if d == 1]
            for bottom in permutations(middle, len(saturated)):
                for top_count in range(len(active) + 1):
                    for top in permutations(ends, top_count):
                        for labels in combinations(active, top_count):
                            vertices = [4] * len(degree)
                            for i, label in zip(bottom, saturated):
                                vertices[i] = label
                            for i, label in zip(top, labels):
                                vertices[i] = label
                            for double in combinations(range(count), budget - count):
                                forest = []
                                used_edges = 0
                                for start, size in zip(starts, lengths):
                                    row = [vertices[start]]
                                    for j in range(size):
                                        row.extend((1 + (used_edges + j in double),
                                                    vertices[start + j + 1]))
                                    used_edges += size
                                    forest.append(min(tuple(row), tuple(reversed(row))))
                                # Removing an edge joining the two saturated
                                # bottom ports frees both and costs at least two.
                                if any(r[i] in saturated and r[i + 2] in saturated and r[i + 1] == 1
                                       for r in forest for i in range(0, len(r) - 1, 2)):
                                    continue
                                all_rows.add(tuple(sorted(forest)))
    return sorted(all_rows)


def encode(forest):
    fresh = 4
    edges = []
    for row in forest:
        nodes = []
        for value in row[::2]:
            if value == 4:
                nodes.append(fresh)
                fresh += 1
            else:
                nodes.append(value)
        edges.extend(zip(nodes, nodes[1:], row[1::2]))
    numbers = [fresh, len(edges), *(x for edge in edges for x in edge)]
    return " ".join(map(str, numbers))


def main():
    directory = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="tsp-forest-profiles-") as build:
        executable = Path(build) / "check"
        subprocess.run(["c++", "-std=c++17", "-O3", str(directory / "forest_profiles.cpp"),
                        "-o", str(executable)], check=True)
        for k, expected in ((4, 23), (5, 177), (6, 872)):
            cases = templates(k)
            assert len(cases) == expected
            sizes = Counter(sum(row[::2].count(4) for row in f) for f in cases)
            assert max(sizes) <= 2 * k - 4
            data = "\n".join([f"{k} {len(cases)}", *(encode(f) for f in cases)])
            subprocess.run([str(executable)], input=data, text=True, check=True)


if __name__ == "__main__":
    main()
