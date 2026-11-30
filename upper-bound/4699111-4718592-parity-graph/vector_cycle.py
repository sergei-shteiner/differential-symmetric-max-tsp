"""Exact small tests for the cycle-space predicate and its symmetric tour compiler."""

from functools import cache
from itertools import combinations, product
from random import Random


def edge(u,v):
    assert u != v
    return (min(u,v),max(u,v))


def syndrome(edges, bits):
    result = 0
    for i,(u,v) in enumerate(edges):
        if bits >> i & 1:
            result ^= (1<<u) | (1<<v)
    return result


def matching(edges, mask):
    @cache
    def opt(s):
        if not s:
            return 0
        bit = s & -s
        v = bit.bit_length()-1
        rest = s ^ bit
        answers = [opt(rest)]
        for a,b in edges:
            if v in (a,b) and rest >> (a+b-v) & 1:
                answers.append(1+opt(rest ^ (1<<(a+b-v))))
        return max(answers)
    return opt(mask)


def loss(edges, bits):
    odd = syndrome(edges,bits)
    return odd.bit_count()-matching(edges,odd)


def verify_loss():
    for edges in (list(combinations(range(4),2)),
                  [(i,(i+1)%5) for i in range(5)]+[(0,2),(1,3)],
                  [(i,i+1) for i in range(7)]+[(1,5)]):
        words = range(1<<len(edges))
        odd = [syndrome(edges,b).bit_count() for b in words]
        for a in words:
            assert loss(edges,a) == min(odd[b]+(a^b).bit_count() for b in words)
    print('Robust loss agrees with exhaustive minimization on 448 words')


INTERNAL = ((0,4),(0,6),(1,5),(1,7),(2,5),(2,6),(3,4),(3,7),(4,5))
PATH = ((0,6,2,5,4,3,7,1),(2,6,0,4,5,1,7,3))


class TestTourGraph:
    def device(self):
        s = self.n
        self.n += 8
        self.good.update((s+a,s+b) for a,b in INTERNAL)
        return s

    def __init__(self):
        self.n, self.good, self.external = 0,set(),set()
        self.edges = list(combinations(range(4),2))
        codes = [a for a in range(64) if syndrome(self.edges,a)==0 and a.bit_count() in (0,4)]
        assert len(codes)==4 and all(sum(a>>e&1 for a in codes)==2 for e in range(6))
        self.signs = codes
        self.wheels, self.blocks = [],[[] for _ in codes]
        self.sign = {}
        for e in range(len(self.edges)):
            checkers = [self.device() for _ in range(9)]
            wheel = []
            for side,order in enumerate((range(9),[3,6,4,2,0,8,5,1,7])):
                occurrences = iter(j for j,c in enumerate(codes) if (c>>e&1)==side)
                circle = []
                for i,r in enumerate(order):
                    circle.append((checkers[r],side))
                    if i in (3,8):
                        s = self.device()
                        self.blocks[next(occurrences)].append(s)
                        self.sign[s] = side
                        circle.append((s,0))
                for (s,a),(t,b) in zip(circle,circle[1:]+circle[:1]):
                    self.external.add(edge(s+2*a+1,t+2*b))
                wheel.append(circle)
            self.wheels.append(wheel)
        for block in self.blocks:
            hubs = [[] for _ in range(4)]
            for s,(u,v) in zip(block,self.edges):
                hubs[u].append(s+2)
                hubs[v].append(s+3)
            for hub in hubs:
                self.external.update(edge(u,v) for u,v in combinations(hub,2))
        self.good |= self.external
        assert self.n == 26*6*4 == 624

    def encode(self, assignment):
        partial = []
        for e,wheel in enumerate(self.wheels):
            circle = wheel[assignment>>e&1]
            path = [s+t for s,mode in circle for t in PATH[mode]]
            assert edge(path[-1],path[0]) in self.good
            partial.append(path)
        cycles = failed = 0
        for b,block in enumerate(self.blocks):
            word = assignment^self.signs[b]
            chosen = {e for e in range(6) if word>>e&1}
            if syndrome(self.edges,word):
                failed += 1
                partial.extend([[block[e]+t for t in PATH[1]] for e in sorted(chosen)])
            while chosen and not syndrome(self.edges,word):
                # A nonempty even subgraph of a cubic graph is a union of cycles.
                e = min(chosen)
                source = vertex = self.edges[e][0]
                path = []
                while True:
                    a,b = self.edges[e]
                    path.extend(block[e]+t for t in (PATH[1] if a==vertex else reversed(PATH[1])))
                    chosen.remove(e)
                    vertex = a+b-vertex
                    if vertex == source:
                        break
                    e, = [j for j in chosen if vertex in self.edges[j]]
                assert edge(path[-1],path[0]) in self.good
                partial.append(path)
                cycles += 1
        order = [v for path in partial for v in path]
        assert len(order) == self.n and set(order)==set(range(self.n))
        assert self.missing(order) <= len(self.wheels)+cycles+6*failed
        return order

    def missing(self, order):
        return sum(edge(i,j) not in self.good for i,j in zip(order,order[1:]+order[:1]))

    def decode(self, order):
        seen = [0]*self.n
        for a,b in zip(order,order[1:]+order[:1]):
            if edge(a,b) in self.external:
                seen[a] ^= 1
                seen[b] ^= 1
        modes = {s:min((0,1),key=lambda m:sum(seen[s+i] != int(i//2==m) for i in range(4)))
                 for s in range(0,self.n,8)}
        assignment = circles = mismatches = 0
        for e,wheel in enumerate(self.wheels):
            votes = []
            for circle in wheel:
                preds = [modes[s]==m for s,m in circle]
                circles += sum(a!=b for a,b in zip(preds,preds[1:]+preds[:1]))
                votes.extend(modes[s]^self.sign[s] for s,_ in circle if s in self.sign)
            bit = int(sum(votes)*2>len(votes))
            assignment |= bit << e
            mismatches += sum(v!=bit for v in votes)
        local = sum(syndrome(self.edges,sum(modes[s]<<e for e,s in enumerate(block))).bit_count()
                    for block in self.blocks)
        global_loss = sum(loss(self.edges,assignment^c) for c in self.signs)
        assert mismatches <= circles
        assert global_loss <= local + mismatches <= local + circles <= 2*self.missing(order)


def main():
    verify_loss()
    graph = TestTourGraph()
    rng = Random(146)
    for x in range(64):
        order = graph.encode(x)
        graph.decode(order)
        a,b = sorted(rng.sample(range(graph.n),2))
        order[a:b+1] = reversed(order[a:b+1])
        graph.decode(order)
        rng.shuffle(order)
        graph.decode(order)
    print('624-city static graph, 64 canonical tours and 128 modified tours decoded')


if __name__ == '__main__':
    main()
