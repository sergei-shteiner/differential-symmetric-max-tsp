"""Reproduce the combinatorial checks, integer arithmetic and Lean axiom audit."""
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
from random import Random
import os
import subprocess


def edge(a, b):
    return (a, b) if a < b else (b, a)


def circuit(order):
    return {edge(v, order[i-1]) for i, v in enumerate(order)}


def arcs(order):
    return [edge(x, y) for x, y in zip(order, order[1:])]


def split(tour, keep):
    n = len(tour)
    i = next(i for i, v in enumerate(tour) if edge(v, tour[i-1]) not in keep)
    order = tour[i:] + tour[:i]
    paths = [[order[0]]]
    for x, y in zip(order, order[1:]):
        if edge(x, y) in keep:
            paths[-1].append(y)
        else:
            paths.append([y])
    return paths


def two_opt(tour, u, v):
    i = tour.index(u)
    tour = tour[i:] + tour[:i]
    j = tour.index(v)
    if j in (1, len(tour)-1):
        return tour
    return [u] + tour[j:0:-1] + tour[j+1:]


def check_insertions():
    n = 7
    old = list(range(n))
    count = 0
    for rest in permutations(range(1, n)):
        if rest[0] > rest[-1]:
            continue
        tour = [0, *rest]
        for mask in range(1 << (n-1)):
            chosen = {e for i, e in enumerate(arcs(tour)) if mask >> i & 1}
            paths = [p for p in split(tour, chosen) if len(p) > 1]
            inner = {v for p in paths for v in p[1:-1]}
            reduced = [v for v in old if v not in inner]
            if len(reduced) < 3:
                continue
            for p in paths:
                reduced = two_opt(reduced, p[0], p[-1])
            expansion = {(a, b): mid for p in paths for a, b, mid in
                         [(p[0], p[-1], p[1:-1]), (p[-1], p[0], p[-2:0:-1])]}
            expanded = []
            for i, v in enumerate(reduced):
                expanded.extend(expansion.get((reduced[i-1], v), []))
                expanded.append(v)
            assert sorted(expanded) == old and chosen <= circuit(expanded)
            assert len((circuit(expanded) - chosen) & circuit(old)) >= n-2*len(chosen)
            count += 1
    return count


def safe_complete(paths, s):
    r = len(paths)
    safe = {edge(i, j) for i, j in combinations(range(r), 2)
            if s[edge(paths[i][-1], paths[j][0])] >= 0
            and s[edge(paths[j][-1], paths[i][0])] >= 0}
    assert all(2*sum(v in e for e in safe) >= r for v in range(r))
    all_pairs = set(combinations(range(r), 2))
    added = sorted(all_pairs-safe)
    cycle = list(range(r))
    for u, v in reversed(added):
        all_pairs.remove((u, v))
        if (u, v) not in circuit(cycle):
            continue
        i = cycle.index(u)
        cycle = cycle[i:] + cycle[:i]
        if cycle[-1] != v:
            cycle = [cycle[0], *reversed(cycle[1:])]
        j = next(j for j in range(1, r-2)
                 if edge(u, cycle[j+1]) in all_pairs and edge(v, cycle[j]) in all_pairs)
        cycle = cycle[:j+1] + cycle[j+1:][::-1]
    assert circuit(cycle) <= safe
    return [v for i in cycle for v in paths[i]]


def check_repairs():
    rng = Random(555)
    n = 150
    assert gcd(7, n) == 1
    old = list(range(n))
    O = circuit(old)
    zero = circuit([(7*i) % n for i in range(n)])
    B = {(0, 1), (1, 2)}
    for trial in range(48):
        d = 1+trial % 3
        k = 4*d+2
        q = [110, 110, 110] + [rng.randrange(100, 105) for _ in range(n-3)]
        C = 2*sum(q)
        top = sorted(q, reverse=True)
        # y_v=z_v=1/2 pays both signs of a unit edge-price error.
        assert 9*n+10*sum(top[:k])+2*sum(top[:len(B)]) <= C
        tail = old[3:]
        while True:
            rng.shuffle(tail)
            tour = old[:3] + tail
            if not circuit(tour) & zero:
                break
        eligible = sorted(circuit(tour) - O)
        bad = eligible[0]
        want = k if trial % 2 else 1
        zeros = zero | set(eligible[:want])
        values = {e: -1 if e == bad else 0 if e in zeros else q[e[0]]+q[e[1]]+rng.randrange(-1, 2)
                  for e in combinations(old, 2)}
        positive = {e for e in circuit(tour) if values[e] > 0}
        p = sum(values[e] for e in B)
        assert all(values[e] == 0 for e in zero)
        assert abs(sum(values[e] for e in O)-C) <= n
        assert 5*sum(values[e] for e in positive) >= 4*(C+n)+p
        if len(positive) > n-k:
            removable = sorted(positive-B)
            positive.difference_update(removable[:len(positive)-(n-k)])
        paths = split(tour, positive)
        result = safe_complete(paths, values)
        assert sorted(result) == old and positive <= circuit(result)
        assert all(values[e] >= 0 for e in circuit(result))
        assert 5*sum(values[e] for e in circuit(result)) >= 4*(C+n)+p
    return trial+1


def check_family():
    for g in range(4, 201):
        n = 256*g*g
        d = n//128
        b, k = 2*((2*n+d-1)//d), 4*d+2
        assert b == 512 and k == 8*g*g+2
        interior = Fraction(d-g+1, d*(5*g*g-g))
        assert 0 < interior < Fraction(1, d)
        assert Fraction(g-1, d) + (5*g*g-g)*interior == 1
        assert 9*n + 1100*k + 19200*g + 220*b <= 200*n
    # Check all macroscopic block pairs and both perturbed perfect matchings.
    distance = lambda i, j: min((i-j) % 256, (j-i) % 256)
    assert all(sum(1 <= distance(i, j) <= 2 for j in range(256)) == 4 for i in range(256))
    match1 = [(j, 128+j) for j in range(128)]
    match2 = [(j, 128+(j ^ 1)) for j in range(128)]
    assert set(match1).isdisjoint(match2)
    for matching in (match1, match2):
        assert len({v for e in matching for v in e}) == 256
        assert all(distance(a, b) >= 3 for a, b in matching)


def check_lean():
    lean = os.environ.get("LEAN", "lean")
    assert "version 4.14.0," in subprocess.check_output([lean, "--version"], text=True)
    source = Path(__file__).with_name("Incidence.lean")
    out = subprocess.check_output([lean, "--trust=0", str(source)], text=True)
    names = ("vertex_charge", "charge_sum", "top_budget", "dense_endpoint", "sparse_endpoint",
             "dirac_threshold", "insert_budget", "family_budget")
    for name in names:
        expected = f"'PositiveIncidence.{name}' depends on axioms: [propext, Quot.sound]"
        assert expected in out.splitlines(), (name, out)
    print(out, end="")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(f"{check_insertions()} finite forest installations preserve the 2j bound.")
    print(f"{check_repairs()} signed path repairs passed across both density branches.")
    check_family()
    print("Capped supports, the perturbed matchings and 197 family budgets passed.")
    check_lean()
