"""Search cubic predicates with repeated input coordinates given by a binary flow."""

from random import Random
from fractions import Fraction
from functools import cache
from itertools import combinations

import networkx as nx

from vector_lift_test import random_bipartite_graph


def prepare(graph):
    edges = [tuple(sorted(e)) for e in graph.edges()]
    basis = nx.cycle_basis(graph)
    index = {e:i for i,e in enumerate(edges)}
    basis_masks = [sum(1<<index[tuple(sorted((v,w)))]
                       for v,w in zip(c,c[1:]+c[:1])) for c in basis]
    space = [0]
    for word in basis_masks:
        space += [s^word for s in space]
    masks = [sum(1<<u for u in e) for e in edges]
    adj = [sum(1<<w for w in graph.neighbors(v)) for v in range(len(graph))]
    @cache
    def matching(mask):
        if not mask: return 0
        v = (mask & -mask).bit_length()-1
        rest = mask^(1<<v)
        best = matching(rest)
        neighbours = rest & adj[v]
        while neighbours:
            bit = neighbours & -neighbours
            neighbours ^= bit
            best = max(best,1+matching(rest^bit))
        return best
    return edges,masks,space,[s.bit_count()-matching(s) for s in range(1<<len(graph))]


def subspace(span):
    basis = {}
    for x in span:
        while x:
            i=x.bit_length()-1
            if i not in basis:
                basis[i]=x
                break
            x ^= basis[i]
    result = [0]
    for v in basis.values():
        result += [u^v for u in result]
    return result


def score_labels(data, flows):
    edges,masks,_,loss = data
    cols = {}
    labels = []
    for e in range(len(edges)):
        val = sum((w>>e&1)<<i for i,w in enumerate(flows))
        if not val:
            return None
        labels.append(val)
        cols[val] = cols.get(val,0)^masks[e]
    syndromes = subspace(cols.values())
    return (Fraction(sum(loss[s] for s in syndromes),len(edges)*len(syndromes)),labels)


def main():
    rng = Random(260)
    for n,count in [(3,3),(4,5),(5,9),(6,8),(7,4)]:
        overall = (Fraction(),[],[])
        for _ in range(count):
            data = prepare(random_bipartite_graph(n,rng))
            for d in (3,4,5):
                for _ in range(2000):
                    r = score_labels(data,rng.choices(data[2],k=d))
                    if r and r[0]>overall[0]:
                        overall = (r[0],r[1],data[0])
        print(n,overall,flush=True)


if __name__ == '__main__':
    main()
