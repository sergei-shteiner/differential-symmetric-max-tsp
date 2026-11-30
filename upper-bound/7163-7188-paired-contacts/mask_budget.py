"""Exact local budget bounds for a symmetric four-port choice, on at most seven cities.

Ports 0,1 form one allowed pair and 2,3 the other. Either pair bounds a
spanning path of weight K. An exterior edge has reward one, with at most
one exterior edge at each port. For any selected internal linear forest F
and compatible exterior port set S, impose

    K + 1 - w(F) - |S|/2 >= distance(S, {01,23})/2,

where distance counts disagreeing port bits. This is exactly the local
charge used to round a port mask to a legal choice. If S uses t top and b
bottom ports, its distance to the nearer pair is 2+t+b-2*max(t,b).
Thus the condition is w(F) <= K - min(t,b). All ports of internal degree
less than two can simultaneously receive abstract exterior stubs. The
largest required penalty for this forest is computed below.

To lower-bound K, it suffices to examine the union of two canonical paths.
Removing unused edges leaves their weights unchanged and only deletes forest
constraints. The enumerator in gadget_budget.py covers path pairs modulo internal
renaming and the symmetries of the two port pairs. Its solver independently
checks every dual inequality with exact fractions. This calculation only
bounds local proofs using the mask charge above and the stated city counts.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "461-462-uniform-wheel"))
from gadget_budget import find_certificate, forest_state, path_pairs, subsets


def mask_loss(state):
    degrees, _ = state
    free_top = sum(d < 2 for d in degrees[:2])
    free_bottom = sum(d < 2 for d in degrees[2:])
    return min(free_top, free_bottom)


def main():
    for n, count in ((4, 2), (5, 7), (6, 46), (7, 324)):
        bounds = [find_certificate(n, p, q, mask_loss) for p, q in path_pairs(n)]
        assert len(bounds) == count and min(bounds) >= 7
        print(f"{n} cities: {count} path-pair classes, K >= {min(bounds)}")

    # Six-city witness with complete-graph prices 0, 1 and 2.
    weights = {(0, 2): 2, (0, 5): 1, (1, 3): 2, (1, 4): 1,
               (2, 4): 1, (3, 5): 1, (4, 5): 1}
    for path in ((0, 2, 4, 5, 3, 1), (2, 0, 5, 4, 1, 3)):
        assert sum(weights[tuple(sorted(e))] for e in zip(path, path[1:])) == 7
    for forest in subsets(tuple(weights)):
        state = forest_state(6, forest)
        if state is not None:
            assert sum(weights[e] for e in forest) + mask_loss(state) <= 7
    # Deleting any zero-weight edges preserves weight and only frees more ports.
    print("K = 7 is attained on six cities with three prices.")


if __name__ == "__main__":
    main()
