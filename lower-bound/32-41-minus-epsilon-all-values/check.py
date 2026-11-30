"""Small exact checks for the capped 2-factor rounding and forbidden-edge repair."""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def edge(u,v):
    return min(u,v),max(u,v)


def matching_states(n):
    complement={3:F(1,4),5:F(1,12)}.get(n,F(0))
    all_edges={edge(j,(j+1)%n) for j in range(n)}
    for special in range(n):
        low={edge((special+1+i)%n,(special+2+i)%n) for i in range(0,n-1,2)}
        for prob,chosen,blocked in ((1-complement,low,None),(complement,all_edges-low,special)):
            if prob:yield prob/n,chosen,blocked


def cycle_checks():
    count=0
    for n in range(3,34,2):
        states=list(matching_states(n))
        marginal=sum(p for p,m,_ in states if (0,1) in m)
        blocked=sum(p for p,m,v in states if v==0)
        assert marginal>=F(5,12) and blocked<=F(1,12)
        keep=F(5,12)/marginal
        for i in range(n):
            occ=sum(p*keep*sum(i in e for e in m) for p,m,v in states)
            assert occ==F(5,6)
            for j in range(i+1,n):
                # If i and j were on the same small cycle they could not be far.
                if n<7 or j-i in (1,n-1):
                    continue
                jointly=sum(p*keep**2*sum(i in e for e in m)*sum(j in e for e in m) for p,m,v in states)
                assert jointly<=F(5,6)**2
                count+=1
        for i,j in combinations(range(n),2):
            # A unit edge may connect two vertices of the same fractional cycle.
            unit=sum(p for p,m,v in states if v not in (i,j))
            assert unit>=F(5,6)
    return count


def dirac(adjacency):
    n=len(adjacency)
    adjacency=[row.copy() for row in adjacency]
    inserted=[]
    for u,v in combinations(range(n),2):
        if v not in adjacency[u]:
            assert len(adjacency[u])+len(adjacency[v])>=n
            adjacency[u].add(v);adjacency[v].add(u)
            inserted.append((u,v))
    tour=list(range(n))
    for u,v in reversed(inserted):
        adjacency[u].remove(v);adjacency[v].remove(u)
        j=tour.index(u);tour=tour[j:]+tour[:j]
        if tour[-1]!=v:
            if tour[1]!=v:continue
            tour=[tour[0]]+tour[:0:-1]
        cut=next(i for i in range(n-1) if tour[i+1] in adjacency[u] and tour[i] in adjacency[v])
        tour=tour[:cut+1]+tour[cut+1:][::-1]
    return tour


def repairs():
    rng=Random(17017)
    cases=0
    for n in (11,12,16,30,61):
        for _ in range(80):
            order=list(range(n));rng.shuffle(order)
            costs={edge(i,j):rng.randrange(500) for i,j in combinations(range(n),2)}
            negative={edge(u,v) for u,v in zip(order,order[1:]+order[:1]) if rng.randrange(3)}
            for e in negative:costs[e]=0
            rng.shuffle(order)
            orig_edges=[edge(u,v) for u,v in zip(order,order[1:]+order[:1])]
            original=sum(costs[e] for e in orig_edges)
            cuts={i for i,e in enumerate(orig_edges) if e in negative}
            if not cuts:continue
            more=max(10-len(cuts),0)
            cheapest=sorted(set(range(n))-cuts,key=lambda idx:costs[orig_edges[idx]])
            cuts.update(cheapest[:more])
            paths=[]
            for idx in sorted(cuts):
                i=(idx+1)%n;path=[order[i]]
                while i not in cuts:
                    i=(i+1)%n;path.append(order[i])
                paths.append(path)
            adj=[set() for _ in paths]
            for i,j in combinations(range(len(paths)),2):
                if edge(paths[i][-1],paths[j][0]) not in negative and edge(paths[j][-1],paths[i][0]) not in negative:
                    adj[i].add(j);adj[j].add(i)
            restored=[u for i in dirac(adj) for u in paths[i]]
            edges=[edge(a,b) for a,b in zip(restored,restored[1:]+restored[:1])]
            assert sorted(restored)==list(range(n)) and set(edges).isdisjoint(negative)
            assert original-sum(costs[e] for e in edges)<=F(10*original,n-10)
            cases+=1
    return cases


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    print(cycle_checks(),"exact joint-marginal bounds across odd fractional cycles")
    print(repairs(),"actual tour repairs avoiding degree-two forbidden graphs")
    assert F(25,41)*F(4,5)+F(16,41)*F(3,4)==F(32,41)
    assert F(16,41)*F(9,16)==F(9,41)
    assert F(32,41)-F(7,9)==F(1,369)
