"""Deterministic gluing avoiding short cycles that use a gluing edge."""
from collections import defaultdict, deque
from random import Random


def ball(graph, start, distance):
    seen = {start}
    current = {start}
    for _ in range(distance):
        current = {v for u in current for v in graph[u]} - seen
        seen.update(current)
        if not current:
            break
    return seen


def glue(graph, groups, length):
    """Mutate an undirected graph, joining same-class pairs once; left/right vertices are disjoint."""
    joins = []
    switches = 0
    for left, right in groups:
        assert len(left) == len(right)
        unused = set(right)
        matched = []
        for x in left:
            near_x = ball(graph, x, length)
            candidates = unused - near_x
            if candidates:
                y = min(candidates)
                graph[x].add(y)
                graph[y].add(x)
                matched.append((x,y))
            else:
                y = min(unused)
                avoid = near_x | ball(graph, y, length)
                index = next((i for i,(c,d) in enumerate(matched) if c not in avoid and d not in avoid), None)
                if index is None:
                    raise ValueError("The instance does not meet the checked supply of remote pairs")
                c,d = matched[index]
                graph[c].remove(d)
                graph[d].remove(c)
                for u,v in ((x,d),(c,y)):
                    graph[u].add(v)
                    graph[v].add(u)
                matched[index] = x,d
                matched.append((c,y))
                switches += 1
            unused.remove(y)
        joins.extend(matched)
    return joins,switches


def check_girth(graph, joins, length):
    for u,v in joins:
        graph[u].remove(v)
        graph[v].remove(u)
        assert v not in ball(graph, u, length-1)
        graph[u].add(v)
        graph[v].add(u)


def main():
    rng=Random(1596)
    switches=0
    for n,k in [(29,4),(71,6),(150,6),(400,7)]:
        graph=defaultdict(set)
        for offset in (0,n):
            for i in range(n):
                a,b=offset+i,offset+(i+1)%n
                graph[a].add(b)
                graph[b].add(a)
        left=list(range(n));right=list(range(n,2*n))
        rng.shuffle(left)
        joins,f=glue(graph,[(left,right)],k)
        check_girth(graph,joins,k)
        assert len({u for uv in joins for u in uv})==2*n
        switches+=f
    print(f"Four constructed gluings, {switches} two-edge switches; every mixed-cycle distance checked")


if __name__=='__main__':
    main()
