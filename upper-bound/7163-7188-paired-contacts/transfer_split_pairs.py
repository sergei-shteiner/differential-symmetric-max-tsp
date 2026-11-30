"""Check the occurrence pairing and canonical modes on indexed A/B clauses."""

from itertools import combinations


def check(t, idle):
    # One path per idle contact; contract each such path to a single edge
    # between its A and B occurrence sockets.
    graph = {(s, i, j): set() for s in (0,1) for i in range(t) for j in idle}

    def edge(a,b):
        graph[a].add(b)
        graph[b].add(a)

    matched = []
    for i in range(t):
        for j in range(3):
            a,b = (0,i,j),(1,(i+j)%t,j)
            matched.extend((a,b))
            if j in idle:
                edge(a,b)
    assert len(matched) == len(set(matched)) == 6*t
    selected = list(idle[:2]) if len(idle) >= 2 else []
    if selected:
        j,k = selected
        for s in (0,1):
            for i in range(t):
                edge((s,i,j),(s,i,k))
    unpaired = sum(len(neighbors)==1 for neighbors in graph.values())
    assert unpaired == 2*t*(len(idle)%2)
    seen = set()
    cycles = 0
    for start in graph:
        if start in seen:
            continue
        component = set()
        stack = [start]
        while stack:
            v = stack.pop()
            if v in component:
                continue
            component.add(v)
            stack.extend(graph[v]-component)
        seen |= component
        cycles += all(len(graph[v]) == 2 for v in component)
    assert cycles == bool(selected)


if __name__ == "__main__":
    for size in range(4):
        for idle in combinations(range(3),size):
            for t in range(3,52,2):
                check(t,idle)
    print("All eight truth patterns on each of 25 odd copy sizes passed.")
