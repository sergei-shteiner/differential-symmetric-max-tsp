"""Reconstruct every strict 1008-contact pin record from its 504-contact parent."""
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARENT = "13068561739-13123584000-two-values"
PART = 336
CONTACTS = 1008

GLUE = (
    (439433,(15,5,4,8),108,10),
    (439436,(15,5,4,8),68,32),
    (439437,(15,5,4,8),74,40),
    (439438,(13,6,2,3),40,275),
    (439439,(2,1,4,12),456,179),
    (439440,(2,3,8,12),368,456),
    (439441,(5,10,1,2),494,456),
)
SWITCH = (
    (439449,456,977),(439456,251,544),(439457,40,527),(439460,150,662),
    (439465,73,614),(439468,480,1005),(439470,332,571),(439473,297,992),
    (439475,184,914),(439480,147,943),(439483,91,610),(439484,67,871),
    (439486,26,788),(439490,143,634),
)


def _exchange(graph, i, j):
    u, v, label = graph[i]
    x, y, other = graph[j]
    if label != other:
        raise ValueError(f"Different labels on the requested exchange {i}, {j}")
    graph[i], graph[j] = (u, y, label), (x, v, label)


def _records(base):
    for expected, basis, i, j in GLUE:
        permutation = []
        for label in range(16):
            image = 0
            for bit, value in enumerate(basis):
                if label & (1 << bit):
                    image ^= value
            permutation.append(image)
        if sorted(permutation) != list(range(16)):
            raise ValueError(f"Singular basis {basis}")
        graph = list(base) + [(u+168, v+168, permutation[c]) for u, v, c in base]
        _exchange(graph, i, j+504)
        yield expected, graph
    for expected, i, j in SWITCH:
        _exchange(graph, i, j)
        yield expected, graph


def _pin_sum(graph, maximum_pins):
    neighbours = [set() for _ in range(PART)]
    adj = [[] for _ in range(2*PART)]
    incident = [set() for _ in range(2*PART)]
    columns = [0]*16
    for u, v, c in graph:
        if not (0 <= u < PART and 0 <= v < PART and 1 <= c <= 15):
            raise ValueError("Invalid vertex or label")
        if v in neighbours[u]:
            raise ValueError("Parallel edge")
        neighbours[u].add(v)
        adj[u].append(v+PART)
        adj[v+PART].append(u)
        incident[u].add(c)
        incident[v+PART].add(c)
        columns[c] ^= (1<<u) | (1<<(v+PART))
    for labels in incident:
        if len(labels) != 3:
            raise ValueError("The three labels at a hub must be distinct")
        a, b, c = labels
        if a ^ b ^ c:
            raise ValueError("Nonzero label sum")
    seen = {0}
    queue = [0]
    for u in queue:
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    if len(seen) != 2*PART:
        raise ValueError("Disconnected intermediate graph")
    # A unique representative of each honest simplex coset sets the four
    # basis coordinates to zero. XOR-zero triples make their 16 lifts agree.
    syndromes = [0]
    for c in range(1,16):
        if c & (c-1):
            syndromes += [m ^ columns[c] for m in syndromes]
    if len(set(syndromes)) != 2048:
        raise ValueError("Expected 2048 distinct syndrome representatives")
    return sum(maximum_pins(mask, neighbours) for mask in syndromes)


def fractions(pin_sum):
    mean = Fraction(pin_sum, 2048*CONTACTS)
    binary = 1-(Fraction(997,1000)*mean+Fraction(3,1000)*Fraction(1,3))/(16*(1+Fraction(61,28)))
    three = 1-Fraction(155,7443)*mean
    return binary, three


def verify(maximum_pins, edges):
    """Check all matching optima and fractions, and return the final two ceilings."""
    base = [tuple(map(int, row.split())) for row in
            (HERE.parent/PARENT/"parity_edges.txt").read_text().splitlines() if row.strip()]
    if len(base) != 504:
        raise ValueError("Expected the preceding 504-contact graph")
    previous = fractions(2*219716)
    count = 0
    for expected, graph in _records(base):
        actual = _pin_sum(graph, maximum_pins)
        if actual != expected:
            raise ValueError(f"Intermediate pin sum {actual} differs from {expected}")
        current = fractions(actual)
        if not all(new < old for new, old in zip(current,previous)):
            raise ValueError("An intermediate graph did not improve both ceilings")
        previous = current
        count += 1
    if graph != [tuple(e) for e in edges]:
        raise ValueError("Reconstructed final graph differs from the archived edge list")
    if previous != (Fraction(52274218043,52494336000),Fraction(7648544581,7682605056)):
        raise ValueError("Final hardness fractions differ from the record")
    print(f"{count} strict intermediate records, each with 2048 exact pin optima; final ceilings {previous[0]}, {previous[1]}.")
    return previous
