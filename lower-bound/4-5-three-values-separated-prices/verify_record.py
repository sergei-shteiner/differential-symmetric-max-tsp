"""Exhaust the five-city splicing and quartet claims, then test larger rational objectives."""
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random
import os
from pathlib import Path
import subprocess
from splice import defect_cover, splice, tour_edges


def matrix(n, labels):
    w = [[0]*n for _ in range(n)]
    for (i, j), v in zip(combinations(range(n), 2), labels):
        w[i][j] = w[j][i] = v
    return w


def score(w, tour):
    return sum(w[i][j] for i, j in tour_edges(tour))


def cycles(n):
    return [(0, *t) for t in permutations(range(1, n)) if t[0] < t[-1]]


def main():
    n = 5
    all_tours = cycles(n)
    # By relabelling, the first input cycle is always 0,1,...,n-1.
    first = all_tours[0]
    for mask in range(1 << n):
        x = {i for i in range(n) if (mask >> i) & 1}
        fixed = {e for e in tour_edges(first) if not x.isdisjoint(e)}
        for second in all_tours:
            result = splice(first, second, x)
            new = set(tour_edges(result))
            assert sorted(result) == list(range(n)) and fixed <= new
            assert len(set(tour_edges(second)) - new) <= 2*len(fixed)
    for labels in product(range(2), repeat=n*(n-1)//2):
        b = matrix(n, labels)
        x = defect_cover(b)
        vals = [score(b, t) for t in all_tours]
        assert len(x) <= 4*(max(vals)-min(vals))
        for t in all_tours:
            assert score(b, splice(t, first, x)) == score(b, t)
    rng = Random(23)
    alpha = Fraction(5, 6)
    endpoint = Fraction(5, 2784)
    def ratio(s):
        return (alpha-16*s)/(1+(1/alpha-1)*16*s)
    assert ratio(endpoint) == Fraction(4, 5)
    assert ratio(endpoint+Fraction(1, 10**8)) < Fraction(4, 5)
    samples = 0
    for n in (6, 7, 8):
        tours = cycles(n)
        for _ in range(12):
            marks = [rng.randrange(3) for edge in combinations(range(n), 2)]
            first_mask = matrix(n, [int(z >= 1) for z in marks])
            second_mask = matrix(n, [int(z == 2) for z in marks])
            middle = matrix(n, [int(z == 1) for z in marks])
            outside_middle = matrix(n, [int(z != 1) for z in marks])
            high = [score(second_mask, t) for t in tours]
            positive = [score(first_mask, t) for t in tours]
            middle_scores = [score(middle, t) for t in tours]
            totals = [h+k for h, k in zip(high, positive)]
            def worst_on(mask_scores):
                bottom, top = min(mask_scores), max(mask_scores)
                return min(total for c, total in zip(mask_scores, totals)
                           if 6*c >= 5*top+bottom)
            candidate = max(worst_on(high), worst_on(positive))
            mid_range = max(middle_scores)-min(middle_scores)
            assert 12*candidate+7*mid_range >= 10*max(totals)+2*min(totals)
            for b, c in ((second_mask, middle), (first_mask, outside_middle)):
                bs = [score(b, t) for t in tours]
                cs = [score(c, t) for t in tours]
                ub, lb, uc, lc = max(bs), min(bs), max(cs), min(cs)
                major = [i for i in range(len(tours)) if bs[i]-lb >= alpha*(ub-lb)]
                minor = [i for i in range(len(tours)) if cs[i]-lc >= alpha*(uc-lc)]
                cover = defect_cover(b)
                for s in (Fraction(1, 2000), endpoint, Fraction(1, 500)):
                    w = [bb+s*cc for bb, cc in zip(bs, cs)]
                    # Adversarial tertiary scores among admissible binary answers.
                    first = min(major, key=w.__getitem__)
                    second = min(minor, key=w.__getitem__)
                    mix = splice(tours[first], tours[second], cover)
                    value = max(w[first], score(b, mix)+s*score(c, mix))
                    assert value >= min(w)+ratio(s)*(max(w)-min(w))
                    samples += 1
    print('All 1024 five-city leading masks and all incidence/second-tour cases passed.')
    print(f'{samples} ternary tests with both gap orientations and 36 equal-gap range checks.')
    assert endpoint/(1-endpoint) == Fraction(5, 2779)
    print('Small/full=5/2784, equivalent to small/large=5/2779, gives exactly 4/5.')

    lean = os.environ.get('LEAN', 'lean')
    version = subprocess.check_output([lean, '--version'], text=True)
    if 'version 4.14.0,' not in version:
        raise SystemExit('Use the pinned Lean 4.14.0 compiler.')
    source = Path(__file__).with_name('Separated.lean')
    report = subprocess.run([lean, '--trust=0', str(source)], check=True,
                            text=True, capture_output=True)
    print(report.stdout, end='')
    for theorem in ('four_fifths', 'pay_loss', 'mix_candidates', 'equal_gap_perturbation', 'equal_gap_endpoint'):
        line = next((s for s in report.stdout.splitlines()
                     if s.startswith("'SeparatedThreePrices."+theorem+"' ")), '')
        if not line or 'sorryAx' in line or 'Lean.ofReduceBool' in line:
            raise RuntimeError(f'Unexpected axiom report for {theorem}.')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
