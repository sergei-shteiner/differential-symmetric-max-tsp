"""Recompute mean tour completions and the finite differential guarantee."""

import os
import subprocess
import sys
from fractions import Fraction
from itertools import combinations, permutations
from math import isqrt
from pathlib import Path
from random import Random


def conditional(weight, prefix, remaining):
    first, last = prefix[0], prefix[-1]
    fixed = sum(weight[u][v] for u, v in zip(prefix, prefix[1:]))
    if not remaining:
        return fixed + weight[last][first]
    boundary = sum(weight[first][v] + weight[last][v] for v in remaining)
    interior = sum(weight[u][v] for u, v in combinations(remaining, 2))
    return fixed + Fraction(boundary + 2 * interior, len(remaining))


def test_order(n, rng):
    weight = [[0] * n for _ in range(n)]
    for u, v in combinations(range(n), 2):
        weight[u][v] = weight[v][u] = rng.randrange(31)
    # A running sum over all completions verifies every prefix independently.
    totals = {}
    for rest in permutations(range(1, n)):
        tour = (0,) + rest
        length = sum(weight[u][v] for u, v in zip(tour, tour[1:] + tour[:1]))
        for end in range(1, n + 1):
            subtotal, count = totals.get(tour[:end], (0, 0))
            totals[tour[:end]] = (subtotal + length, count + 1)
    for prefix, (subtotal, count) in totals.items():
        remaining = sorted(set(range(n)).difference(prefix))
        assert conditional(weight, prefix, remaining) == Fraction(subtotal, count)
    prefix = (0,)
    remaining = set(range(1, n))
    mean = conditional(weight, prefix, remaining)
    while remaining:
        v = max(remaining, key=lambda x: conditional(weight, prefix + (x,), remaining - {x}))
        prefix += (v,)
        remaining.remove(v)
        assert conditional(weight, prefix, remaining) >= mean
    return len(totals)


def test_ratio(n, alpha):
    d = isqrt(4 * (alpha.denominator-alpha.numerator) * n // alpha.denominator)
    if d == 0 or n <= 3 + 2*d:
        return False
    beta = Fraction(4*(n-1), d*(n-3))
    sigma = Fraction(d+1, n-3-2*d)
    if alpha*beta >= 1:
        return False
    ratio = (alpha*(1-sigma)-alpha*beta)/(1-alpha*beta)
    if ratio < 0:
        return False
    assert ratio/alpha + (1-ratio)*beta == 1-sigma
    assert alpha-ratio == (alpha*sigma+(1-alpha)*alpha*beta)/(1-alpha*beta)
    for mu in (0, alpha/2, alpha, (1+alpha)/2, 1):
        clipped = max(alpha, mu)
        for minimum, maximum in ((beta*mu, 1), (-2, 1), (0, 0), (-3, -1)):
            assert (1-sigma)*clipped >= ratio*maximum + (1-ratio)*minimum
    return ratio


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    rng = Random(5407)
    prefixes = sum(test_order(n, rng) for n in range(3, 9))
    alphas = [Fraction(3, 4), Fraction(4, 5), Fraction(6, 7)]
    orders = sum(bool(test_ratio(n, alpha)) for alpha in alphas for n in range(8, 3200))
    million = test_ratio(10**6, Fraction(4, 5))
    assert 798561 == int(million*10**6)
    print(f'{prefixes} exact prefix means; {orders} finite order/ratio pairs; one million cities: {million}.')
    lean = os.environ.get('LEAN', 'lean')
    version = subprocess.check_output([lean, '--version'], text=True)
    if 'version 4.14.0,' not in version:
        raise SystemExit('Use the pinned Lean 4.14.0 compiler.')
    source = Path(__file__).with_name('MeanTour.lean')
    result = subprocess.run([lean, '--trust=0', str(source)], capture_output=True, text=True)
    print(result.stdout + result.stderr, end='')
    result.check_returncode()
    if 'sorry' in result.stdout + result.stderr or 'Lean.ofReduceBool' in result.stdout:
        raise SystemExit('Unexpected dependency in mean-tour arithmetic.')

    patch = source.with_name('Patching.lean')
    subprocess.run([sys.executable, '-B', str(source.with_name('check_patching.py'))], check=True)
    result = subprocess.run([lean, '--trust=0', str(patch)], capture_output=True, text=True)
    output = result.stdout + result.stderr
    print(output, end='')
    result.check_returncode()
    required = ('MeanPatching.envelope', 'MeanPatching.loss_cancellation', 'MeanPatching.million_value')
    if not all(name in output for name in required) or 'sorry' in output or 'Lean.ofReduceBool' in output:
        raise SystemExit('Unexpected dependency in patching arithmetic.')


if __name__ == '__main__':
    main()
