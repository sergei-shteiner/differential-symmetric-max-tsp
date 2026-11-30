"""Check the triangular-selector reduction from minimum set cover to binary Max TSP."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from random import Random


def edge(a, b):
    assert a != b
    return (min(a, b), max(a, b))


def tour_edges(tour):
    return {edge(a, b) for a, b in zip(tour, tour[1:] + tour[:1])}


class CoverGraph:
    def __init__(self, sets, compact):
        self.sets = [tuple(s) for s in sets]
        self.by_set = []
        self.by_element = defaultdict(list)
        self.element = []
        self.full = set()
        for subset in self.sets:
            assert subset and len(subset) == len(set(subset))
            indices = []
            for item in subset:
                i = len(self.element)
                indices.append(i)
                self.element.append(item)
                self.by_element[item].append(i)
            self.by_set.append(indices)
            for a, i in enumerate(indices):
                for j in indices[a:]:
                    self.full.add(edge(3*i, 3*j+1))
        assert len(self.by_element) >= 2
        self.successor = {}
        for occurrences in self.by_element.values():
            for i, j in zip(occurrences, occurrences[1:] + occurrences[:1]):
                self.successor[i] = j
                self.full.update([edge(3*i+1, 3*i+2), edge(3*i+2, 3*j)])
        self.vertices = set(range(3*len(self.element)))
        self.good = set(self.full)
        self.steps = []
        if compact:
            assert min(map(len, self.by_element.values())) >= 2
            assert min(map(len, self.by_set)) >= 2
            for group in self.by_set:
                self.suppress(3*group[0]+1)
                self.suppress(3*group[-1])

    def neighbors(self, vertex):
        return [a+b-vertex for a, b in self.good if a == vertex or b == vertex]

    def suppress(self, x):
        ns = self.neighbors(x)
        assert len(ns) == 2
        z, = [v for v in ns if v % 3 == 2]
        y, = [v for v in ns if v != z]
        other, = [v for v in self.neighbors(z) if v != x]
        assert y != other and edge(y, z) not in self.good
        self.steps.append((x, y, z, other))
        self.vertices.remove(x)
        self.good.difference_update([edge(x, y), edge(x, z)])
        self.good.add(edge(y, z))

    def project(self, tour):
        return [v for v in tour if v in self.vertices]

    def lift(self, tour):
        tour = list(tour)
        for x, y, z, other in reversed(self.steps):
            pos = tour.index(z)
            left, right = tour[pos-1], tour[(pos+1) % len(tour)]
            if y in (left, right):
                before = left == y
            else:
                before = left != other
            tour.insert(pos if before else pos+1, x)
        return tour

    def encode(self, cover):
        groups = defaultdict(list)
        assigned = set()
        for s in cover:
            for i in self.by_set[s]:
                if self.element[i] not in assigned:
                    groups[s].append(i)
                    assigned.add(self.element[i])
        assert assigned == set(self.by_element)
        tour = []
        for group in groups.values():
            for first in group:
                i = first
                while True:
                    j = self.successor[i]
                    tour.extend((3*i+1, 3*i+2, 3*j))
                    i = j
                    if i == first:
                        break
        return self.project(tour)

    def decode(self, tour):
        edges = tour_edges(self.lift(tour))
        selected = set()
        for s, group in enumerate(self.by_set):
            degree = {port: 0 for i in group for port in (3*i, 3*i+1)}
            for a, i in enumerate(group):
                for j in group[a:]:
                    if edge(3*i, 3*j+1) in edges:
                        degree[3*i] += 1
                        degree[3*j+1] += 1
            if any(d != 1 for d in degree.values()):
                selected.add(s)
        covered = {e for s in selected for e in self.sets[s]}
        for e in self.by_element.keys() - covered:
            selected.add(next(s for s, subset in enumerate(self.sets) if e in subset))
        return selected


def min_cover(graph):
    for k in range(1, len(graph.sets)+1):
        for cover in combinations(range(len(graph.sets)), k):
            if {e for s in cover for e in graph.sets[s]} == set(graph.by_element):
                return cover
    raise AssertionError('Uncovered universe')


def held_karp(graph):
    cities = sorted(graph.vertices)
    bad = [[int(a != b and edge(a, b) not in graph.good) for b in cities] for a in cities]

    @lru_cache(None)
    def end(mask, j):
        if mask == (1 << j):
            return bad[0][j]
        prev = mask ^ (1 << j)
        return min(end(prev, i) + bad[i][j] for i in range(1, len(cities)) if prev & (1 << i))

    mask = (1 << len(cities))-2
    return min(end(mask, i) + bad[i][0] for i in range(1, len(cities)))


def check_tour(graph, tour):
    assert len(tour) == len(graph.vertices) and set(tour) == graph.vertices
    k = len(tour_edges(tour) - graph.good)
    lifted = graph.lift(tour)
    assert len(lifted) == 3*len(graph.element) and set(lifted) == set(range(len(lifted)))
    assert len(tour_edges(lifted) - graph.full) <= k
    cover = graph.decode(tour)
    assert len(cover) <= k and {u for s in cover for u in graph.sets[s]} == set(graph.by_element)


def regular_vertex_sets(n):
    edges = list(combinations(range(n), 2))
    return [[i for i, e in enumerate(edges) if v in e] for v in range(n)]


def main():
    rng = Random(20261128)
    systems = [([[0], [1]], False), ([[0, 1], [0]], False),
               ([[0, 1], [1, 2]], False), ([[0, 1], [0, 1]], True),
               ([[0, 1], [1, 2], [0, 2]], True),
               (regular_vertex_sets(4), True), (regular_vertex_sets(5), True)]
    all_pairs = list(combinations(range(3), 2))
    for s1 in all_pairs:
        for s2 in all_pairs:
            for s3 in all_pairs:
                sets = (s1, s2, s3)
                if all(sum(i in s for s in sets) >= 2 for i in range(3)):
                    systems.append((sets, True))
    n_exact = n_enum = n_sample = 0
    for sets, compact in systems:
        graph = CoverGraph(sets, compact)
        cover = min_cover(graph)
        honest = graph.encode(cover)
        assert len(tour_edges(honest)-graph.good) == len(cover)
        check_tour(graph, honest)
        n = len(honest)
        if n <= 13:
            assert held_karp(graph) == len(cover)
            n_exact += 1
        if n <= 8:
            first, *rest = sorted(graph.vertices)
            for suffix in permutations(rest):
                if suffix[0] < suffix[-1]:
                    check_tour(graph, [first, *suffix])
                    n_enum += 1
        for _ in range(80):
            tour = list(honest)
            a, b = sorted(rng.sample(range(n), 2))
            tour[a:b+1] = reversed(tour[a:b+1])
            check_tour(graph, tour)
            rng.shuffle(tour)
            check_tour(graph, tour)
            n_sample += 2
    print(f'{len(systems)} set systems; {n_exact} exact DP checks; {n_enum} exhaustive and {n_sample} sampled tours decoded')


if __name__ == '__main__':
    main()
