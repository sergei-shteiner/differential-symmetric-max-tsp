"""Finite checks of the shared-forest parity relaxation and actual joining."""

from collections import defaultdict
from itertools import combinations, pairwise
from random import Random


def edge(a, b):
    return (a, b) if a < b else (b, a)


def neighbors(edges):
    adjacent = defaultdict(list)
    for a, b in edges:
        adjacent[a].append(b)
        adjacent[b].append(a)
    return adjacent


def components(vertices, edges):
    adjacent = neighbors(edges)
    unseen = set(vertices)
    while unseen:
        stack = [unseen.pop()]
        component = []
        while stack:
            a = stack.pop()
            component.append(a)
            for b in adjacent[a]:
                if b in unseen:
                    unseen.remove(b)
                    stack.append(b)
        yield component


def trails(modes, ports):
    red, blue = modes
    different = red ^ blue
    next_edge = {}
    for city in {end for e in different for end in e if end >= 0}:
        incident = [e for e in different if city in e]
        red_edges = sorted(e for e in incident if e in red)
        blue_edges = sorted(e for e in incident if e in blue)
        assert len(red_edges) == len(blue_edges)
        for x, y in zip(red_edges, blue_edges):
            next_edge[city, x] = y
            next_edge[city, y] = x
    remaining = set(different)
    paths = []
    for start in [(-p-1, p) for p in ports] + sorted(different):
        if start not in remaining:
            continue
        walk = []
        e, a = start, start[0]
        while e in remaining:
            remaining.remove(e)
            walk.append(e)
            b = sum(e) - a
            if b < 0:
                break
            e, a = next_edge[b, e], b
        paths.append(set(walk))
    assert not remaining
    return paths


def sample(rng):
    # Six devices, four ports each. Each honest state consists of one spanning path.
    red, blue = set(), set()
    ports = []
    for i in range(6):
        cities = list(range(8*i, 8*i+8))
        ports.extend(cities[:4])
        for mode, ends in [(red, cities[:2]), (blue, cities[2:4])]:
            interior = [x for x in cities if x not in ends]
            rng.shuffle(interior)
            path = [ends[0], *interior, ends[1]]
            mode.update(edge(a, b) for a, b in pairwise(path))
            mode.update((-p-1, p) for p in ends)
    while True:
        rng.shuffle(ports)
        hubs = list(zip(ports[::3], ports[1::3], ports[2::3]))
        if all(edge(a, b) not in red | blue for hub in hubs for a, b in combinations(hub, 2)):
            return (red, blue), ports, hubs


def join(cities, chosen):
    adjacent = neighbors(chosen)
    parts = list(components(cities, chosen))
    paths = []
    cut_count = 0
    for part in parts:
        ends = [x for x in part if len(adjacent[x]) == 1]
        if not ends:
            a = min(part)
            b = adjacent[a][0]
            adjacent[a].remove(b)
            adjacent[b].remove(a)
            ends = [a, b]
            cut_count += 1
        assert len(ends) == 2
        path = [ends[0]]
        while path[-1] != ends[1]:
            other = [y for y in adjacent[path[-1]] if len(path) == 1 or y != path[-2]]
            assert len(other) == 1
            path.append(other[0])
        paths.extend(path)
    assert sorted(paths) == sorted(cities)
    tour = {edge(a, b) for a, b in pairwise(paths + paths[:1])}
    assert len(tour) == len(cities)
    return tour, cut_count


def check_instance(rng):
    (red, blue), ports, hubs = sample(rng)
    paths = trails((red, blue), ports)
    owner = {p: i for i, hub in enumerate(hubs) for p in hub}
    open_paths, cycles = [], []
    for path in paths:
        stubs = [p for leaf, p in path if leaf < 0]
        if stubs:
            assert len(stubs) == 2
            open_paths.append((owner[stubs[0]], owner[stubs[1]], path))
        else:
            cycles.append(path)
    residual = sum((sum((-p-1, p) in red for p in hub) % 2) << i for i, hub in enumerate(hubs))
    q_edges = [(a, b) for a, b, _ in open_paths]
    parts = list(components(range(len(hubs)), q_edges))
    root_mask = sum((sum((residual >> i) & 1 for i in part) % 2) << min(part) for part in parts)
    b_count = root_mask.bit_count()
    assert b_count % 2 == 0
    switches = [((1 << a) ^ (1 << b)) for a, b, _ in open_paths]
    syndromes = [residual]
    for switch in switches:
        syndromes += [s ^ switch for s in syndromes]
    assert min(s.bit_count() for s in syndromes) == b_count
    solutions = [x for x, s in enumerate(syndromes) if s == root_mask]
    assert solutions
    good_hubs = {edge(a, b) for hub in hubs for a, b in combinations(hub, 2)}
    weights = {e: rng.randrange(1, 3) for e in red | blue if e[0] >= 0}
    weights.update({e: 1 for e in good_hubs})
    is_bridgeless = all(len(list(components(range(len(hubs)), q_edges[:i] + q_edges[i+1:]))) == len(parts)
                        for i in range(len(q_edges)))
    reward_sum = 0
    count = 0
    cities = list(range(48))
    for mask in solutions:
        for hidden in range(1 << len(cycles)):
            chosen = red.copy()
            for i, (_, _, path) in enumerate(open_paths):
                if (mask >> i) & 1:
                    chosen ^= path
            for i, path in enumerate(cycles):
                if (hidden >> i) & 1:
                    chosen ^= path
            active = {p for leaf, p in chosen if leaf < 0}
            inside = {e for e in chosen if e[0] >= 0}
            for hub in hubs:
                ends = [p for p in hub if p in active]
                if len(ends) >= 2:
                    inside.add(edge(*ends[:2]))
            assert len(inside) == len(cities) - b_count // 2
            tour, cuts = join(cities, inside)
            assert len(tour & weights.keys()) >= len(cities) - b_count // 2 - cuts
            reward = sum(weights[e] for e in inside)
            assert sum(weights.get(e, 0) for e in tour) >= reward - 2*cuts
            reward_sum += reward
            count += 1
    if is_bridgeless:
        four_h = 2*sum(weights[e] for mode in (red, blue) for e in mode if e[0] >= 0) + len(ports)
        assert 4*reward_sum == count*(four_h - 2*b_count)
    return is_bridgeless, b_count


def main():
    rng = Random(187)
    observations = [check_instance(rng) for _ in range(55)]
    assert any(flag for flag, _ in observations)
    print(f"Checked {len(observations)} devices-and-hubs instances, including "
          f"{sum(flag for flag, _ in observations)} bridgeless projections.")


if __name__ == "__main__":
    main()
