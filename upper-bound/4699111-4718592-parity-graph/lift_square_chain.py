"""Build the square chain literally, follow its tours, and decode damaged tours."""

from collections import defaultdict
from itertools import combinations, pairwise
from random import Random

from lift_shared_cover import components, edge, neighbors


class Instance:
    def __init__(self, signs, sheets, binary):
        base = [(0, 1, 0), (2, 3, 0), (0, 2, 1), (1, 3, 1), (0, 3, 2), (1, 2, 2)]
        self.sheets = sheets
        self.signs = signs
        self.chains = []
        self.hubs = defaultdict(list)
        self.fixed = set()
        self.flex = set()
        self.byvar = defaultdict(list)
        for block, word in enumerate(signs):
            for u, v, var in base:
                group = len(self.chains)
                for i in range(sheets):
                    c, prev = group+i, group+(i-1) % sheets
                    self.byvar[var].append(c)
                    self.chains.append((var, (word >> var) & 1))
                    self.flex.update((10*c+j, 10*c+j+1) for j in range(9))
                    self.fixed.add(edge(10*prev+9, 10*c+4))
                    self.hubs[block, i, u].append(10*c)
                    self.hubs[block, i, v].append(10*prev+9)
        self.arcs = []
        for group in self.byvar.values():
            for offset in (1, 2):
                self.arcs.extend((c, group[(i+offset) % len(group)]) for i, c in enumerate(group))
        available = {(c, 0): [0, 2] for c in range(len(self.chains))}
        available.update({(c, 1): [5, 7] for c in range(len(self.chains))})
        for a, b in self.arcs:
            i = 10*a + available[a, self.chains[a][1]].pop()
            j = 10*b + available[b, 1 ^ self.chains[b][1]].pop()
            self.fixed.update((edge(i, j), edge(i+1, j+1)))
        for hub in self.hubs.values():
            assert len(hub) == 3
            self.flex.update(edge(x, y) for x, y in combinations(hub, 2))
        assert self.flex.isdisjoint(self.fixed)
        self.old_n = 10*len(self.chains)
        self.binary = binary
        self.n = self.old_n
        self.spoke = {}
        for a, b in sorted(self.fixed):
            if binary:
                self.spoke[a] = edge(a, self.n)
                self.spoke[b] = edge(b, self.n)
                self.n += 1
            else:
                self.spoke[a] = self.spoke[b] = (a, b)
        self.forced = set(self.spoke.values())
        self.good = self.flex | self.forced
        self.h = 15*len(self.chains)

    def canonical(self, assignment):
        chosen = self.forced.copy()
        for c, (var, sign) in enumerate(self.chains):
            bit = ((assignment >> var) & 1) ^ sign
            chosen.update((10*c+j, 10*c+j+1) for j in range(bit, 9, 2))
        for hub in self.hubs.values():
            active = []
            for p in hub:
                var, sign = self.chains[p//10]
                if ((assignment >> var) & 1) ^ sign:
                    active.append(p)
            if len(active) == 2:
                chosen.add(edge(*active))
        adjacent = neighbors(chosen)
        tour = []
        for group in components(range(self.n), chosen):
            ends = [p for p in group if len(adjacent[p]) == 1]
            if not ends:
                a, b = next((p, q) for p in group for q in adjacent[p] if edge(p, q) in self.flex)
                adjacent[a].remove(b)
                adjacent[b].remove(a)
                ends = [a, b]
            assert len(ends) == 2
            part = [ends[0]]
            while part[-1] != ends[1]:
                candidates = [q for q in adjacent[part[-1]] if len(part) == 1 or q != part[-2]]
                assert len(candidates) == 1
                part.append(candidates[0])
            tour.extend(part)
        assert sorted(tour) == list(range(self.n))
        return tour

    def decode(self, tour):
        chosen = {edge(a, b) for a, b in pairwise(tour + tour[:1])}
        zeros = chosen - self.good
        l = self.h - len(chosen & self.good) - (0 if self.binary else len(chosen & self.forced))
        assert l == len(zeros) + (0 if self.binary else len(self.fixed - chosen))
        dirty = {a//10 for e in zeros for a in e if a < self.old_n}
        dirty.update(a//10 for a, spoke in self.spoke.items() if spoke not in chosen)
        assert len(dirty) <= 2*l
        states = {}
        for c, (var, sign) in enumerate(self.chains):
            if c in dirty:
                continue
            bit = int((10*c, 10*c+1) not in chosen)
            assert all(((10*c+i, 10*c+i+1) in chosen) == (i % 2 == bit) for i in range(9))
            states[c] = bit ^ sign
        assert not any(states.get(a) == 0 and states.get(b) == 1 for a, b in self.arcs)
        counts = {v: [sum(states.get(c) == t for c in group) for t in (0, 1)]
                  for v, group in self.byvar.items()}
        assignment = sum((pair[1] > pair[0]) << v for v, pair in counts.items())
        minority = sum(min(pair) for pair in counts.values())
        # K4 has one independent odd base vertex precisely for odd three-bit parity.
        witness = self.sheets*sum((word ^ assignment).bit_count() % 2 for word in self.signs)
        assert witness <= len(dirty) + minority
        return l


def main():
    rng = Random(13001)
    for binary in (False, True):
        for signs in ([0, 3], [0, 1], list(range(8))):
            instance = Instance(signs, 3, binary)
            for assignment in range(8):
                tour = instance.canonical(assignment)
                loss = instance.decode(tour)
                failed = sum((x ^ assignment).bit_count() % 2 for x in signs)
                assert loss <= 6*len(signs) + 6*len(signs)*3//3 + 18*failed
                for _ in range(12):
                    a, b = sorted(rng.sample(range(instance.n), 2))
                    tour[a:b] = reversed(tour[a:b])
                    instance.decode(tour)
    print("Checked 624 actual weighted/binary tours, with 15 reward units per occurrence.")


if __name__ == "__main__":
    main()
