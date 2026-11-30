"""Check the parity switch with an independent search on its actual 43-city graph."""
from itertools import combinations, product


SELECTOR = ((0, 4), (0, 6), (1, 5), (1, 7), (2, 5),
            (2, 6), (3, 4), (3, 7), (4, 5))


def circuit_graph():
    edges = []
    contacts, cores = [], []
    for i in range(3):
        start = 12 * i
        contacts.append(tuple(start + j for j in range(8)))
        p, q, r, s = core = tuple(start + j for j in range(8, 12))
        cores.append(core)
        edges.extend((start + a, start + b) for a, b in SELECTOR)
        edges.extend(((p, r), (q, s), (r, s), (p, start + 2), (q, start + 3)))
    wires = []
    for i in range(2):
        wires.extend(((cores[i][2], cores[i + 1][0]),
                      (cores[i][1], cores[i + 1][3])))
    wires.append((cores[0][0], cores[2][1]))
    for mid, (a, b) in enumerate(wires, 36):
        edges.extend(((a, mid), (mid, b)))
    edges.extend(((cores[0][3], 41), (cores[2][2], 42)))
    return edges, contacts, cores


def acyclic(edges):
    parent = list(range(43))

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for u, v in edges:
        a, b = root(u), root(v)
        if a == b:
            return False
        parent[a] = b
    return True


def exact_forest(edges, needs):
    """Search only internal good edges, with the exact requested vertex degrees."""
    incidence = [0] * 43
    for i, (u, v) in enumerate(edges):
        incidence[u] |= 1 << i
        incidence[v] |= 1 << i

    def search(unassigned, chosen):
        while True:
            forced_in = forced_out = 0
            branch = 0
            for mask, need in zip(incidence, needs):
                left = need - (chosen & mask).bit_count()
                options = unassigned & mask
                count = options.bit_count()
                if left < 0 or left > count:
                    return False
                if left == 0:
                    forced_out |= options
                elif count == left:
                    forced_in |= options
                elif not branch or count < branch.bit_count():
                    branch = options
            if forced_in & forced_out:
                return False
            if not (forced_in | forced_out):
                break
            chosen |= forced_in
            unassigned &= ~(forced_in | forced_out)
        if not unassigned:
            return acyclic([edge for i, edge in enumerate(edges) if chosen >> i & 1])
        bit = branch & -branch
        return search(unassigned ^ bit, chosen) or search(unassigned ^ bit, chosen | bit)

    return search((1 << len(edges)) - 1, 0)


def check_parity_circuit():
    edges, contacts, cores = circuit_graph()
    all_good = {tuple(sorted(e)) for e in edges}
    canonical_paths = ((0, 6, 2, 5, 4, 3, 7, 1), (2, 6, 0, 4, 5, 1, 7, 3))
    wire_edges = [e for e in edges if max(e) >= 36]
    checked = 0
    for bits in product(range(2), repeat=3):
        plan = wire_edges.copy()
        for c, (p, q, r, s), bit in zip(contacts, cores, bits):
            path = [c[j] for j in canonical_paths[bit]]
            plan.extend(zip(path, path[1:]))
            plan.extend(((p, c[2]), (q, c[3]), (r, s)) if bit else ((p, r), (q, s)))
        assert all(tuple(sorted(e)) in all_good for e in plan)
        assert acyclic(plan) == (sum(bits) % 2 == 0)

        if sum(bits) % 2 == 0:
            continue
        for spine_left, spine_right in product(range(2), repeat=2):
            needs = [2] * 43
            for bit, contact in zip(bits, contacts):
                for v in contact[:2]:
                    needs[v] -= 1 - bit
            needs[41] -= spine_left
            needs[42] -= spine_right
            # Z = sum(needs) - 2 * number of internal good edges.
            for zeros in combinations(range(43), sum(needs) % 2):
                trial = needs.copy()
                for v in zeros:
                    trial[v] -= 1
                assert not exact_forest(edges, trial), (bits, spine_left, spine_right, zeros)
                checked += 1
    print(f"All eight canonical words and all {checked} exact-degree bad-word cases passed.")


def switch_count(events, mask, diagonal):
    """Number of connected components of one actual wiring after its switches."""
    size = len(events)
    parent = list(range(size))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    for j in range(size // 2):
        a, b = [i for i, val in enumerate(events) if val == j]
        am, bm = (a - 1) % size, (b - 1) % size
        if not mask >> j & 1:
            pairings = ((am, a), (bm, b))
        elif diagonal >> j & 1:
            pairings = ((am, bm), (a, b))
        else:
            pairings = ((am, b), (bm, a))
        for u, v in pairings:
            parent[root(u)] = root(v)
    return len({root(i) for i in range(size)})


def nullity(events, mask, diagonal):
    entries = [(events.index(j), len(events) - 1 - events[::-1].index(j))
               for j in range(len(events) // 2)]
    pivots = {}
    for j, (a, b) in enumerate(entries):
        if not mask >> j & 1:
            continue
        row = diagonal & (1 << j)
        for i, (x, y) in enumerate(entries):
            if (a < x < b) != (a < y < b):
                row |= 1 << i
        row &= mask
        while row:
            col = row.bit_length() - 1
            if col not in pivots:
                pivots[col] = row
                break
            row ^= pivots[col]
    return mask.bit_count() - len(pivots)


def check_switch_counts():
    def all_chords(indices):
        if not indices:
            yield ()
            return
        start, *rest = indices
        for i, end in enumerate(rest):
            for more in all_chords(rest[:i] + rest[i + 1:]):
                yield ((start, end), *more)

    checks = 0
    for k in range(1, 5):
        for chords in all_chords(list(range(2 * k))):
            events = [None] * (2 * k)
            for j, (a, b) in enumerate(chords):
                events[a] = events[b] = j
            for mask in range(1 << k):
                for diagonal in range(1 << k):
                    assert switch_count(events, mask, diagonal) == 1 + nullity(events, mask, diagonal)
                    checks += 1
    print(f"Direct circuit counts agree with finite-field nullities on {checks} cases.")


if __name__ == "__main__":
    check_parity_circuit()
    check_switch_counts()
