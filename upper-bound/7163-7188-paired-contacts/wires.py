"""Unit-loss encoding for subcubic binary parity constraints."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


def edge(x, y):
    return min(x, y), max(x, y)


GATE = {(0, 1): 1, (0, 2): 2, (0, 4): 1, (1, 3): 2, (1, 5): 1,
        (2, 3): 1, (2, 5): 1, (3, 4): 1, (4, 5): 1}


def verify_gate():
    """Compute the maximum forest score for every pattern of selected outer wires."""
    entries = [0] * 16
    edges = list(GATE)
    for mask in range(1 << len(edges)):
        labels, degree, weight = list(range(6)), [0] * 6, 0
        for i, (a, b) in enumerate(edges):
            if mask >> i & 1:
                if labels[a] == labels[b] or max(degree[a], degree[b]) >= 2:
                    break
                source, target = labels[a], labels[b]
                labels = [target if k == source else k for k in labels]
                degree[a] += 1
                degree[b] += 1
                weight += GATE[a,b]
        else:
            for t in range(16):
                if all(degree[j] + (t >> j & 1) <= 2 for j in range(4)):
                    entries[t] = max(entries[t], weight)
    for t, w in enumerate(entries):
        doubles = int((t & 5) == 5) + int((t & 10) == 10)
        wrong = int(t in (6, 9))
        assert w + doubles + wrong <= 7
    return entries


def paths():
    best = {}
    for a in (0, 2):
        for b in (1, 3):
            routes = [(a,*p,b) for p in permutations(set(range(6)) - {a,b})]
            score = lambda r: sum(GATE.get(edge(i,j),0) for i,j in zip(r,r[1:]))
            best[a,b] = max(routes,key=score)
            assert score(best[a,b]) == (7 if b == a+1 else 6)
    return best


class Encoding:
    def __init__(self, checks):
        self.checks = checks
        self.m = m = len(checks)
        self.n = 10*m
        self.weights = {}
        self.copies = defaultdict(list)
        self.choices = {}
        self.wire = {}
        for e,(x,y,b) in enumerate(checks):
            assert x != y and b in (0,1)
            self.copies[x].append((e,0))
            self.copies[y].append((e,1))
            for (u,v),weight in GATE.items():
                self.weights[6*e+u,6*e+v] = weight
        for slots in self.copies.values():
            assert 1 <= len(slots) <= 3
            for j,(e,side) in enumerate(slots):
                h = 6*m+2*e+side
                nxt = slots[(j+1) % len(slots)]
                self.choices[h] = (self.port(e,side,0),self.port(*nxt,1))
                for offset,(key,bit) in enumerate((((e,side),0),(nxt,1))):
                    p = self.choices[h][offset]
                    self.weights[edge(h,p)] = 1
                    self.wire[key + (bit,)] = (h,p)
                self.weights[edge(h,h+2*m)] = 1

    def port(self,e,side,bit):
        b = self.checks[e][2] if side else 0
        return 6*e+side+2*(b^bit)

    def score(self,order):
        assert sorted(order) == list(range(self.n))
        return sum(self.weights.get(edge(x,order[i-1]),0) for i,x in enumerate(order))

    def encode(self, assignment):
        best = paths()
        order = []
        for i,(x,y,_) in enumerate(self.checks):
            h,p = self.wire[i,0,assignment[x]]
            k,q = self.wire[i,1,assignment[y]]
            order += [h+2*self.m,h,*(6*i+j for j in best[p%6,q%6]),k,k+2*self.m]
        return order

    def decode(self,order):
        used = {edge(i,order[j-1]) for j,i in enumerate(order)}
        truth, dirty = {}, []
        for var,slots in self.copies.items():
            bits = []
            for e,side in slots:
                chosen = [b for b in (0,1) if edge(*self.wire[e,side,b]) in used]
                if len(chosen) == 1:
                    bits.extend(chosen)
            if len(bits) == len(slots) and len(set(bits)) == 1:
                truth[var] = bits[0]
            else:
                dirty.append(var)
        for v in dirty:
            votes = [truth[y]^b for x,y,b in self.checks if x==v and y in truth]
            votes += [truth[x]^b for x,y,b in self.checks if y==v and x in truth]
            truth[v] = int(2*sum(votes) > len(votes))
        return truth

    def unsatisfied(self,truth):
        return sum(truth[x]^truth[y] != b for x,y,b in self.checks)


def verify_angular_bound():
    """Exact rational bounds on the stationary angle and the shifted SDP ratio."""
    low, high = Fraction(6981, 10000), Fraction(6983, 10000)
    ratio = Fraction(9903, 10000)
    pi_low, pi_high = Fraction(314159, 100000), Fraction(314160, 100000)
    sin_upper = low - low**3/6 + low**5/120 - low**7/5040 + low**9/362880
    sin_lower = high - high**3/6 + high**5/120 - high**7/5040
    cos_upper = 1 - low**2/2 + low**4/24 - low**6/720 + low**8/40320
    assert sin_upper < 2/(pi_high*ratio)
    assert sin_lower > 2/(pi_low*ratio)
    assert 11 - high/pi_low - ratio*(Fraction(21,2) + cos_upper/2) > Fraction(1,5000)


def main():
    verify_angular_bound()
    table = verify_gate()
    print("Port-mask forest maxima in order 0–15:", table)
    rng = Random(107)
    tested = 0
    for rhs in product((0,1),repeat=6):
        checks = [(*uv,b) for uv,b in zip(combinations(range(4),2),rhs)]
        graph = Encoding(checks)
        for bits in product((0,1), repeat=4):
            tour = graph.encode(bits)
            assert graph.score(tour) == 11*graph.m-graph.unsatisfied(bits)
            for _ in range(8):
                output = graph.decode(tour)
                assert graph.unsatisfied(output) <= 11*graph.m-graph.score(tour)
                i,j = sorted(rng.sample(range(graph.n),2))
                tour[i:j+1] = reversed(tour[i:j+1])
                tested += 1
    print(f"All 64 signed copies of K4, 1,024 canonical and {tested:,} tour/decoder checks.")


if __name__ == "__main__":
    main()
