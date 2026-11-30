"""Finite checks of the paired-terminal matching barriers and attainability."""

from itertools import permutations, product
from random import Random


def alternating_cycles(groups, rng):
    """Each mark is a zero-mode edge. Its next gap has an odd number of edges."""
    mark = {}
    gaps = []
    n = 0
    for circle in groups:
        circle_marks = []
        for i in circle:
            mark[i] = (n, n + 1)
            circle_marks.append((n, n+1))
            n += 2
        for j, i in enumerate(circle):
            intermediates = rng.randrange(3)*2
            vertices = [circle_marks[j][1], *range(n, n+intermediates),
                        circle_marks[(j+1) % len(circle)][0]]
            n += intermediates
            edges = list(zip(vertices, vertices[1:]))
            prices = [rng.randint(1, 11) for _ in edges]
            gaps.append((i, circle[(j+1) % len(circle)], edges, prices))
    return n, mark, gaps


def check_artifacts(groups, rng):
    n, mark, gaps = alternating_cycles(groups, rng)
    d = len(mark)

    def match(active):
        chosen = [e for j, e in mark.items() if j not in active]
        weight = 0
        cut = 0
        for i, j, edges, prices in gaps:
            use_second = i in active and j in active
            cut += (i in active) != (j in active)
            offset = int(not use_second)
            chosen.extend(edges[offset::2])
            weight += sum(prices[offset::2])
        vertices = [u for e in chosen for u in e]
        assert len(set(vertices)) == len(vertices) == n-cut
        assert set(range(n)) - set(vertices) <= {u for j in active for u in mark[j]}
        return weight, cut

    baseline, _ = match(set())
    full, _ = match(set(mark))
    h = d//2
    total = count = 0
    for shifts in product(*(range(len(circle)) for circle in groups)):
        order = []
        for circle, shift in zip(groups, shifts):
            order += circle[shift:] + circle[:shift]
        for i in range(d):
            chosen = set((order+order)[i:i+h])
            weight, cut = match(chosen)
            assert cut <= 4
            total += weight
            count += 1
    assert d * total >= count * ((d-h)*baseline + h*full - 2*full)
    # With a start at a component boundary only one partially selected circle remains.
    initial = list(sum(groups, []))[:h]
    assert match(set(initial))[1] <= 2


def check_cliques(d, edges):
    for vals in product(range(4), repeat=d):
        selected = [v.bit_count() % 2 for v in vals]
        cut = sum(selected[i] != selected[j] for i, j in edges)
        cliques = [(vals[i].bit_count() + vals[j].bit_count()) for i, j in edges]
        matched = sum(2*(size//2) for size in cliques)
        assert sum(cliques) - matched == cut
        assert (cut == 0) == (sum(selected) in [0, d])


def feasible(n, graph, terminals):
    chosen = [j for j in range(n) if terminals >> j & 1]
    return any(all(graph >> (i*n+j) & 1 for i, j in zip(chosen, perm)) for perm in permutations(chosen))


def check_even_three():
    for graph in range(1 << 9):
        states = [feasible(3, graph, terminals) for terminals in range(8)]
        if all(states[t] for t in [0, 3, 5, 6]):
            assert any(states[t] and states[t ^ 7] for t in range(4))
    rng = Random(1204)
    for _ in range(1500):
        graph = rng.getrandbits(25)
        # Two private left/right vertices are required under every optional word.
        states = [feasible(5, graph, 24+t) for t in range(8)]
        if all(states[t] for t in [0, 3, 5, 6]):
            assert any(states[t] and states[t ^ 7] for t in range(4))


def main():
    rng = Random(87)
    for groups in ([[0, 1, 2, 3, 4]], [[0, 1, 2], [3, 4]],
                   [[0], [1, 2], [3, 4, 5, 6]], [[0, 1], [2, 3], [4, 5, 6]]):
        for _ in range(5):
            check_artifacts(groups, rng)
    check_cliques(5, [(i, (i+1) % 5) for i in range(5)])
    check_cliques(5, [(i, j) for i in range(5) for j in range(i+1, 5)])
    check_even_three()
    print("All switching, weighted-window, clique and bipartite interpolation checks passed.")


if __name__ == "__main__":
    main()
