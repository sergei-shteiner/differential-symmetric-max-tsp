"""Exact local certificates for the weighted bi-wheel transfer."""

from itertools import product
from transfer_rails import SELECTOR, subsets, forest


CONTACT = ((0, 3), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4))
CONTACT_REWARDS = (1, 1, 1, 2, 2, 2, 0)
CONTACT_PATHS = ((0, 3, 4, 2, 5, 1), (2, 4, 1, 5, 0, 3))
PATHS = ((0, 6, 2, 5, 4, 3, 7, 1), (2, 6, 0, 4, 5, 1, 7, 3))


def main():
    for contact in (False, True):
        weights = CONTACT_REWARDS if contact else (1,) * 9
        ceiling = 8
        n = 6 if contact else 8
        edges = CONTACT if contact else SELECTOR
        demands = list(product(range(2), range(2), range(3), (0,))) if contact else list(product(range(2), repeat=4))
        count = 0
        for internal in subsets(edges):
            degree = forest(n, internal)
            if degree is None:
                continue
            internal_score = sum(weights[edges.index(e)] for e in internal)
            for s in demands:
                if any(degree[i] + s[i] > 2 for i in range(4)):
                    continue
                # All scores and decoding losses are doubled for integer arithmetic.
                doubled = 2 * internal_score + s[0] + s[1] + (2*s[2] if contact else s[2]+s[3])
                costs = (1, 1, 2, 0) if contact else (1, 1, 1, 1)
                discrepancy = min(sum(w * ((s[i] % 2) != pi) for i, (w, pi) in enumerate(zip(costs, p)))
                                  for p in ((1, 1, 0, 0), (0, 0, 1, 1)))
                assert doubled + discrepancy <= 2 * ceiling
                count += 1
        for path in (CONTACT_PATHS if contact else PATHS):
            path_edges = [tuple(sorted(e)) for e in zip(path, path[1:])]
            # Either both circle ports used or both lower/checker ports used.
            # An idle contact uses one triangle incidence of reward two, and
            # the free port 3 is linked by a zero edge.
            assert sum(weights[edges.index(e)] for e in path_edges) + 1 == ceiling
        print(f"{'contact' if contact else 'checker'}: {count} admissible states, both canonical paths, H={ceiling}")


if __name__ == "__main__":
    main()
