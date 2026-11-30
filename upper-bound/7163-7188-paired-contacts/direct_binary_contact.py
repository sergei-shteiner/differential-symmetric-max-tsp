"""Exhaust smaller four-port binary contacts with the free clique at port 3."""

from itertools import combinations, product
from pathlib import Path
import sys

from transfer_rails import forest, subsets

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '461-462-uniform-wheel'))
from direct_gadgets import edge, path_mask, paths


def valid(n, graph):
    internal = tuple((a,b) for a,b in combinations(range(n),2) if edge(a,b) & graph)
    for selected in subsets(internal):
        deg = forest(n,selected)
        if deg is None:
            continue
        for s in product(range(2),range(2),range(3),range(3)):
            if any(deg[i]+s[i]>2 for i in range(4)):
                continue
            deficit = 2*n-2*len(selected)-sum(s)
            distance = min(sum(s[i]%2 != int(i//2 == mode) for i in range(3)) for mode in (0,1))
            if distance > deficit:
                return False
    return True


def main():
    for n, expected in ((4,0),(5,0),(6,2),(7,10)):
        bottom = [path_mask(p) for p in paths(n,2,3)]
        unions = {path_mask(p) | q for p in paths(n,0,1) for q in bottom
                  if [v for v in p if v>=4] == list(range(4,n))}
        forbidden = [path_mask(p) for a in (0,1) for b in (2,3) for p in paths(n,a,b)]
        plausible = [g for g in unions if not any(g & p == p for p in forbidden)]
        assert len(plausible) == expected and not any(valid(n,g) for g in plausible)
        print(f'{n} cities: {len(unions)} canonical path unions, {len(plausible)} pass endpoint test, zero pass restricted rounding')


if __name__ == '__main__':
    main()
