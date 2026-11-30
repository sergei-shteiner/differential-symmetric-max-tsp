"""Emit independent-set witnesses for a fixed projective fifteen-bit predicate."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from operator import xor
from pathlib import Path
import sys

EDGES = [
    (0,0,1),(5,10,1),(10,5,1),(1,1,2),(6,11,2),(11,6,2),
    (2,2,3),(7,7,3),(12,12,3),(3,12,4),(8,1,4),(13,7,4),
    (2,8,5),(7,3,5),(12,13,5),(2,9,6),(7,14,6),(12,1,6),
    (4,7,7),(9,12,7),(14,4,7),(4,3,8),(9,11,8),(14,6,8),
    (3,8,9),(8,13,9),(13,2,9),(0,11,10),(5,2,10),(10,6,10),
    (0,4,11),(5,9,11),(10,14,11),(1,13,12),(6,4,12),(11,8,12),
    (3,3,13),(8,14,13),(13,9,13),(1,5,14),(6,10,14),(11,0,14),
    (4,0,15),(9,5,15),(14,10,15),
]
N = 15


def make_syndromes(edges=EDGES):
    columns = [0] * N
    for u,v,c in edges:
        columns[c-1] ^= (1<<u) | (1<<(N+v))
    syndromes = [0]
    for column in columns:
        if column not in syndromes:
            syndromes.extend([s^column for s in syndromes])
    return columns,syndromes


def independent(odd, edges=EDGES):
    left = [u for u in range(N) if odd>>u&1]
    right = {v for v in range(N) if odd>>(N+v)&1}
    neighbours = [[v for a,v,_ in edges if u==a and v in right] for u in range(N)]
    match = {}
    def augment(u, seen):
        for v in neighbours[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in match or augment(match[v],seen):
                match[v]=u
                return True
        return False
    for u in left:
        augment(u,set())
    reach_left = set(left)-set(match.values())
    reach_right = set()
    queue = list(reach_left)
    while queue:
        u=queue.pop()
        for v in neighbours[u]:
            if match.get(v)==u or v in reach_right:
                continue
            reach_right.add(v)
            w=match[v]
            if w not in reach_left:
                reach_left.add(w)
                queue.append(w)
    pins = sum(1<<u for u in reach_left)+sum(1<<(N+v) for v in right-reach_right)
    assert pins&odd == pins
    assert all(not (pins>>u&1 and pins>>(N+v)&1) for u,v,_ in edges)
    assert pins.bit_count()+len(match)==odd.bit_count()
    return pins


def main():
    for side in (0,1):
        for i in range(N):
            colours=[e[2] for e in EDGES if e[side]==i]
            assert len(colours)==3 and reduce(xor,colours)==0
    cols,syndromes = make_syndromes()
    witnesses = sorted((s,independent(s)) for s in syndromes)
    score = sum(p.bit_count() for _,p in witnesses)
    ratio = Fraction(score,len(witnesses)*len(EDGES))
    ceiling = 1-ratio/52
    assert ratio==Fraction(4859,23040)
    print(len(witnesses),score,sorted(Counter(p.bit_count() for _,p in witnesses).items()))
    print(ratio,ceiling)
    if '--emit' in sys.argv:
        emit(witnesses)


def emit(witnesses):
    target = Path(__file__).with_name('vector_label_data.tsv')
    target.write_text(''.join(f'{s}\t{p}\n' for s,p in witnesses))


if __name__ == '__main__':
    main()
