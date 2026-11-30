"""Independent full-tour test of the marked-triangle construction on signed XOR systems."""

from itertools import combinations, permutations, product
from random import Random


INTERNAL = {(0, 4), (0, 6), (1, 5), (1, 7), (2, 5), (2, 6), (3, 4), (3, 7), (4, 5)}


def edge(x, y):
    assert x != y
    return min(x, y), max(x, y)


def find_path(ends):
    a, b = ends
    for middle in permutations(sorted(set(range(8))-{a, b})):
        path = (a, *middle, b)
        if all(edge(u, v) in INTERNAL for u, v in zip(path, path[1:])):
            return path
    raise AssertionError(ends)


PATH = [find_path((0, 1)), find_path((2, 3))]


class Graph:
    def __init__(self, signs):
        self.clauses = [[] for _ in signs]
        self.marked = set()
        self.declared = set()
        self.external = set()
        self.contact = []
        self.wheels = []
        self.n = 0
        for variable in range(3):
            constraints = [[j for j, s in enumerate(signs) if s[variable] == side] for side in (0, 1)]
            count = len(constraints[0])
            assert count == len(constraints[1]) and count > 0
            checkers = [self.selector(False) for _ in range(6*count)]
            wheel = []
            for side in (0, 1):
                circle = []
                # Signed occurrences sit at every seventh position. The two
                # circles deliberately see different orders of paired checkers.
                shift = (variable+1)*side
                for pos, j in enumerate(constraints[side]):
                    contact = self.selector(True)
                    self.clauses[j].append(contact)
                    circle.append((contact, 0))
                    for k in range(6):
                        index = (6*pos+k+shift) % len(checkers)
                        circle.append((checkers[index], side))
                for (x, a), (y, b) in zip(circle, circle[1:]+circle[:1]):
                    self.external.add(edge(x+2*a+1, y+2*b))
                wheel.append(circle)
            self.wheels.append(wheel)
        for triple in self.clauses:
            assert len(triple) == 3
            for x, y in combinations(triple, 2):
                self.external.add(edge(x+2, y+2))
        self.declared.update(self.external)
        assert self.n == 96*len(signs) and 2*len(self.marked) == 186*len(signs)

    def selector(self, contact):
        s = self.n
        self.n += 8
        self.contact.append(contact)
        self.marked.update(s+i for i in range(8) if not (i == 3 and contact))
        self.declared.update((s+a, s+b) for a, b in INTERNAL)
        return s

    def encode(self, bits):
        components = []
        active = set()
        for b, wheel in zip(bits, self.wheels):
            component = []
            for s, mode in wheel[b]:
                component.extend(s+i for i in PATH[mode])
                if self.contact[s//8]:
                    active.add(s)
            assert edge(component[0], component[-1]) in self.external
            components.append(component)
        failures = 0
        for triple in self.clauses:
            idle = [s for s in triple if s not in active]
            failures += len(idle) % 2
            if len(idle) >= 2:
                a, b, *idle = idle
                components.append([a+i for i in reversed(PATH[1])] + [b+i for i in PATH[1]])
            if idle:
                components.append([idle[0]+i for i in PATH[1]])
        tour = [v for component in components for v in component]
        assert len(tour) == self.n and set(tour) == set(range(self.n))
        return tour, failures

    def audit(self, tour):
        assert len(tour) == self.n and set(tour) == set(range(self.n))
        used = {edge(a, b) for a, b in zip(tour, tour[1:]+tour[:1])}
        actual = used & self.declared
        score = sum((x in self.marked)+(y in self.marked) for x, y in actual)
        external_degrees = [0]*self.n
        for u, v in used & self.external:
            external_degrees[u] += 1
            external_degrees[v] += 1
        modes = {}
        for s in range(0, self.n, 8):
            relevant = 3 if self.contact[s//8] else 4
            modes[s] = min(range(2), key=lambda m: sum(
                external_degrees[s+i] % 2 != int(i//2 == m) for i in range(relevant)))
        failed = 0
        for wheel in self.wheels:
            for circle in wheel:
                predictions = [int(modes[s] == m) for s, m in circle]
                failed += sum(x != y for x, y in zip(predictions, predictions[1:] + predictions[:1]))
        failed += sum(sum(modes[s] for s in triple) % 2 for triple in self.clauses)
        assert failed <= 2*len(self.marked)-score
        return score


def main():
    all_signs = list(product(range(2), repeat=3))
    random = Random(146)
    encoded = mutated = 0
    for signs in ([s for s in all_signs if sum(s)%2 == 0], all_signs):
        g = Graph(signs)
        print(f'{len(signs)} clauses; {g.n} cities; marked-incidence bound {2*len(g.marked)}')
        for bits in product(range(2), repeat=3):
            tour, f = g.encode(bits)
            assert f == sum(sum(x != y for x, y in zip(bits, s)) % 2 for s in signs)
            assert g.audit(tour) >= 2*len(g.marked)-2*len(bits)-f
            encoded += 1
            for _ in range(40):
                mixed = list(tour)
                i, j = sorted(random.sample(range(g.n), 2))
                mixed[i:j+1] = reversed(mixed[i:j+1])
                g.audit(mixed)
                random.shuffle(mixed)
                g.audit(mixed)
                mutated += 2
    print(f'{encoded} complete canonical tours; {mutated} 2-opt and random tours decoded')


if __name__ == '__main__':
    main()
