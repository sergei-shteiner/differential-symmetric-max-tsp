"""Certify the rational expansion 163/101 by covering each original box with sub-boxes."""
from fractions import Fraction as F
from functools import cache
from math import ceil, floor


EXPANSION = F(163, 101)


def read_trees(path):
    lines = [s for s in path.read_text().splitlines() if s.strip() and not s.startswith("#")]
    heading, *values = lines[0].split()
    assert heading == "tilts" and len(values) <= 23
    alphabet = "abcdefghijklmnopqrstuvwyz"  # x is a coordinate split
    tilts = dict(zip(alphabet, map(F, values)))
    assert all(t > 0 for t in tilts.values())
    trees = {}
    for line in lines[1:]:
        i, r, tree = line.split()
        key = int(i), int(r)
        assert key not in trees and tree
        trees[key] = tree
    return tilts, trees


def leaves(tree, bounds, default, tilts):
    if not tree:
        yield (*bounds, default)
        return
    symbols = iter(tree)

    def walk(box):
        op = next(symbols, None)
        if op in ("x", "A", "B"):
            index = {"x": 0, "A": 1, "B": 2}[op]
            lo, hi = box[index]
            mid = (lo + hi) / 2
            for part in ((lo, mid), (mid, hi)):
                child = box.copy()
                child[index] = part
                yield from walk(child)
        else:
            assert op in tilts, "Incomplete tree or unknown tilt"
            yield (*box, tilts[op])

    yield from walk(bounds)
    assert next(symbols, None) is None, "Unused trailing symbols"


def check(table, certificate, four, period, kernel):
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    assert period.PERIOD == 7
    raw = table.read_text().splitlines()
    assert raw[0].split() == ["#", "7", "129/80", str(period.SCALE)]
    rows = [list(map(int, line.split())) for line in raw[1:]
            if line.strip() and not line.lstrip().startswith("#")]
    tilts, trees = read_trees(certificate)
    root_boxes = []
    tested = 0
    peak = F(-1)

    @cache
    def logs(value):
        lower, upper = kernel.enclosed_log(value)
        scale = 10**18
        return F(floor(lower * scale), scale), F(ceil(upper * scale), scale)

    def upper_log_sum(terms):
        return sum(c * logs(z)[int(c >= 0)] for c, z in terms)

    assert four.RANGES[0][0] == 0 and four.RANGES[-1][1] == F(1, 2)
    assert all(prev[1] == nxt[0] for prev, nxt in zip(four.RANGES, four.RANGES[1:]))
    for i, row in enumerate(rows):
        assert len(row) == 19
        a, b, lo, hi, z1, z2, ell, mu, u, root_r = (F(k, period.SCALE) for k in row[:10])
        assert 0 < a < b <= F(1, 2) and 0 <= lo < hi <= 1
        assert min(z1, z2, u, root_r) > 0 and min(ell, mu) >= 1 and root_r <= 1-lo
        root_boxes.append((a, b, lo, hi))
        transition = 1 / (ell * mu)
        touch = four.upper_power(mu, EXPANSION)

        @cache
        def bound(params, raw_zeros):
            seed = row[15:19] if raw_zeros else row[11:15]
            vector = four.positive_witness(period, params, raw_zeros, seed)
            return period.period_bound(vector, *params, raw_zeros)

        for r, (lower, upper, default) in enumerate(four.RANGES):
            assert 0 <= lower < upper <= F(1, 2) and default > 0
            bounds = [(a, b), (lo, hi), (lower, upper)]
            tree = trees.pop((i, r), "")
            for (left, right), (l, h), (L, U), theta in leaves(tree, bounds, default, tilts):
                # A sub-box can increase l. Preserve the hypergeometric bound r0 <= 1-l.
                r0 = min(root_r, 1-l) if l else F(1)
                assert 0 < r0 <= 1-l
                side = U if theta <= 1 else L
                multiplier = four.upper_power(1/theta, side)
                fraction = l * left / (1-left)
                first = (z1, transition, touch, u*multiplier, 1, theta)
                second = (z2, transition, touch, r0, 1-L*fraction, 1-(1-U)*fraction)
                assert min(second[-2:]) > 0
                constant = upper_log_sum([(F(1, 7), bound(first, False)),
                                          (F(1, 7), bound(second, True)),
                                          (EXPANSION/7, ell)])
                for x in (left, right):
                    terms = [(-x, z1*z2), (-x*(l if u >= 1 else h), u),
                             (x, x), (1-x, 1-x)]
                    if l:
                        terms.extend([(x*l, l/(1-r0)), (x*(1-l), (1-l)/r0)])
                    exponent = constant + upper_log_sum(terms)
                    assert exponent < 0, (i, r, x, exponent)
                    peak = max(peak, exponent)
                    tested += 1
    assert not trees, "Unused refinement roots"
    xmin = kernel.check_coverage(root_boxes)
    assert xmin == F(1, 10**7)
    kernel.check_small_sets(7, EXPANSION, xmin)
    print(f"Expansion {EXPANSION}: {tested} rational endpoints, exponent <= "
          f"{ceil(10**15*peak)}/10^15; small sets passed.", flush=True)
    return EXPANSION
