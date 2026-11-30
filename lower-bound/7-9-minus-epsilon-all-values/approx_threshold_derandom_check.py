"""Compare the conditional-expectation formulas with explicit finite averages."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb


def edge_cost(u, v):
    lo, hi = sorted((u, v))
    assert lo < hi
    return ((lo + 3) * (hi + 13) + lo * lo + 5 * hi) % 23


def cycle_edges(vertices):
    return tuple(zip(vertices, vertices[1:] + vertices[:1]))


def mark_law(edges):
    h = len(edges)
    result = []
    for k, probability in ((1, (8 - h) * F(1, 4)), (2, (h - 4) * F(1, 4))):
        if probability:
            for subset in combinations(edges, k):
                result.append((subset, probability / comb(h, k)))
    assert sum(p for _, p in result) == 1
    return result


def count_distribution(laws):
    totals = {0: F(1)}
    for law in laws:
        local = {}
        for marks, prob in law:
            local[len(marks)] = local.get(len(marks), 0) + prob
        new = {}
        for old_count, old_prob in totals.items():
            for count, probability in local.items():
                key = old_count + count
                new[key] = new.get(key, 0) + old_prob * probability
        totals = new
    return totals


def retained(groups, laws):
    return sum(p * sum(edge_cost(*e) for e in group if e not in marks)
               for group, law in zip(groups, laws) for marks, p in law)


def local_expectation(groups, laws, distant):
    value = retained(groups, laws)
    for u, v in distant:
        involved = [any(u in e or v in e for e in group) for group in groups]
        relevant = [law for law, yes in zip(laws, involved) if yes]
        rest = [law for law, yes in zip(laws, involved) if not yes]
        totals = count_distribution(rest)
        for selection in product(*relevant):
            states = [e for marks, _ in selection for e in marks]
            qu = sum(u in e for e in states)
            qv = sum(v in e for e in states)
            if not qu * qv:
                continue
            local_prob = F(1)
            for _, p in selection:
                local_prob *= p
            coefficient = sum(p / (2 * (len(states) + t - 1))
                              for t, p in totals.items())
            value += local_prob * edge_cost(u, v) * qu * qv * coefficient
    return value


def full_expectation(groups, laws, distant):
    value = retained(groups, laws)
    for selection in product(*laws):
        all_marks = [e for marks, _ in selection for e in marks]
        p = F(1)
        for _, local_p in selection:
            p *= local_p
        incident = {}
        for e in all_marks:
            for x in e:
                incident[x] = incident.get(x, 0) + 1
        value += p * F(sum(edge_cost(u, v) * incident.get(u, 0) * incident.get(v, 0)
                          for u, v in distant), 2 * (len(all_marks) - 1))
    return value


def connector_formula(a, b, remaining):
    k = len(remaining)
    if not k:
        return F(edge_cost(b, a))
    boundary = sum(edge_cost(b, v) + edge_cost(a, v) for e in remaining for v in e)
    inside = sum(edge_cost(u, v) for x, y in combinations(remaining, 2)
                 for u in x for v in y)
    return F(boundary + inside, 2 * k)


def connector_brute(a, b, remaining):
    scores = []
    for order in permutations(remaining):
        for flips in product((False, True), repeat=len(order)):
            last = b
            weight = 0
            for pair, flipped in zip(order, flips):
                start, end = reversed(pair) if flipped else pair
                weight += edge_cost(last, start)
                last = end
            scores.append(weight + edge_cost(last, a))
    return F(sum(scores), len(scores))


def run_checks():
    # A count-varying five-edge group and an uninvolved four-edge group
    # exercise the denominator convolution. These cycles also include R=3.
    parts = (tuple(range(4)), tuple(range(4, 9)), tuple(range(9, 13)))
    groups = [cycle_edges(part) for part in parts]
    laws = [mark_law(group) for group in groups]
    distant = [(u, v) for a, b in combinations(parts, 2) for u in a for v in b]
    for fix in (None, 0, len(laws[1]) - 1):
        fixed = list(laws)
        if fix is not None:
            fixed[1] = [(laws[1][fix][0], F(1))]
        assert local_expectation(groups, fixed, distant) == full_expectation(groups, fixed, distant)
    two_groups = groups[:2]
    two_laws = laws[:2]
    two_distant = [(u, v) for u in parts[0] for v in parts[1]]
    assert local_expectation(two_groups, two_laws, two_distant) == full_expectation(
        two_groups, two_laws, two_distant)

    # A repeated endpoint is an isolated path. Take every subfamily to
    # exercise the one-block and empty-completion formulas as well.
    paths = [(2, 3), (4, 4), (5, 6), (7, 8)]
    for k in range(len(paths) + 1):
        for remaining in combinations(paths, k):
            assert connector_formula(0, 1, remaining) == connector_brute(0, 1, remaining)
    print("4 cut distributions and 16 conditional connector averages agree exactly")


if __name__ == "__main__":
    run_checks()
