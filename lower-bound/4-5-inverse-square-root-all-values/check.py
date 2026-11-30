"""Exact exchange, signed repair and finite-ratio checks. Standard library only."""
from fractions import Fraction
from itertools import combinations
from math import isqrt
from random import Random


def edge(u, v):
    return min(u,v), max(u,v)


def links(tour):
    return {edge(u,tour[i-1]) for i,u in enumerate(tour)}


def open_edge(tour, selected):
    u,v=selected
    pos=tour.index(u)
    path=tour[pos:]+tour[:pos]
    if path[-1]!=v:
        path=path[:1]+path[:0:-1]
    assert path[0]==u and path[-1]==v
    return path


def exchanged(path, i):
    return path[:i+1]+path[:i:-1]


def choices(path):
    u,v=path[0],path[-1]
    for i in range(1,len(path)-2):
        x,y=path[i:i+2]
        yield i, edge(x,y), edge(u,y), edge(v,x)


def short_tour(tour, h, marked):
    n=len(tour)
    initial=links(tour)
    marked=set(marked)
    assert marked <= initial and all(h[e]==0 for e in initial-marked)
    star=[sum(v in e and h[e] for e in h) for v in range(n)]
    cap=sum(star[u]+star[v] for u,v in marked)
    spent=0
    repeated_marks=0
    while marked:
        cut=min(marked)
        path=open_edge(tour,cut)
        moves=list(choices(path))
        assert len(moves)==n-3
        assert sum(h[a]+h[b] for _,_,a,b in moves)<=sum(star[v] for v in cut)
        i,other,a,b=min(moves,key=lambda move:h[move[2]]+h[move[3]])
        spent+=h[a]+h[b]
        assert (n-3)*(h[a]+h[b])<=sum(star[v] for v in cut)
        new=exchanged(path,i)
        assert len(set(new))==n and links(new)==(links(tour)-{cut,other})|{a,b}
        if other in marked:
            repeated_marks+=1
        marked-={cut,other}
        tour=new
    total=sum(h[e] for e in links(tour))
    assert total<=spent and (n-3)*spent<=cap
    return repeated_marks


def long_tour(tour, signed, d):
    n=len(tour)
    D=n-3-2*d
    assert D>0
    neg={e for e,w in signed.items() if w<0}
    assert max(sum(v in e for e in neg) for v in tour)<=d
    old=links(tour)
    marks=old&neg
    value=sum(max(0,signed[e]) for e in old)
    if not marks:
        return 0
    path=open_edge(tour,min(marks))
    paths=[[path[0]]]
    for x,y in zip(path,path[1:]):
        if edge(x,y) in neg:
            paths.append([])
        paths[-1].append(y)
    while len(paths)>1:
        join=None
        for i,j in combinations(range(len(paths)),2):
            for left in (paths[i],paths[i][::-1]):
                for right in (paths[j],paths[j][::-1]):
                    if edge(left[-1],right[0]) not in neg:
                        join=i,j,left+right
                        break
                if join:break
            if join:break
        if not join:break
        i,j,combined=join
        paths[i]=combined
        del paths[j]
    assert len(paths)<=d+1
    tour=sum(paths,[])
    paid={e for e in old-neg}
    assert paid<=links(tour)
    count=0
    loss=0
    while forbidden:=links(tour)&neg:
        cut=min(forbidden)
        path=open_edge(tour,cut)
        valid=[move for move in choices(path) if move[2] not in neg and move[3] not in neg]
        assert len(valid)>=D
        charge=lambda move: signed[move[1]] if move[1] in paid else 0
        assert sum(map(charge,valid))<=value
        i,other,a,b=min(valid,key=charge)
        loss+=charge((i,other,a,b))
        paid.discard(other)
        tour=exchanged(path,i)
        assert paid<=links(tour)
        count+=1
    assert count<=d+1 and D*loss<=(d+1)*value
    assert D*sum(signed[e] for e in links(tour))>=(D-d-1)*value
    return count


def short_cases():
    tested=doubles=0
    for n in range(4,9):
        tour=list(range(n)); old=sorted(links(tour))
        for pattern in range(1,1<<n):
            marks=[e for i,e in enumerate(old) if pattern>>i&1]
            for scheme in range(3):
                def price(u,v):
                    if scheme==0:return (5*u*u+11*v+3*u*v)%17
                    if scheme==1:return (n*n if u==0 else 0)+u+v
                    return ((v-u)%3)*((u+v+1)%5)
                h={e:price(*e) for e in combinations(tour,2)}
                for e in set(old)-set(marks):h[e]=0
                doubles+=short_tour(tour,h,marks)
                tested+=1
    assert doubles>0
    return tested,doubles


def long_cases():
    rng=Random(601)
    tested=steps=0
    for n in (9,12,17,25):
        for d in range(1,(n-4)//2+1):
            for seed in range(8):
                order=list(range(n))
                rng.shuffle(order)
                pairs=list(combinations(range(n),2))
                rng.shuffle(pairs)
                degree=[0]*n
                h={}
                for u,v in pairs:
                    if max(degree[u],degree[v])<d and rng.randrange(3):
                        h[u,v]=-rng.randint(1,99)
                        degree[u]+=1;degree[v]+=1
                    else:
                        h[u,v]=rng.randrange(101)
                steps+=long_tour(order,h,d)
                tested+=1
    assert steps>0
    return tested,steps


def ratios():
    a=Fraction(4,5)
    valid=0
    for n in range(4,1801):
        d=isqrt(n)
        if n<=3+2*d: continue
        beta=Fraction(4*(n-1),d*(n-3))
        sigma=Fraction(d+1,n-3-2*d)
        if beta>=1:continue
        r=(a*(1-sigma)-beta)/(1-beta)
        if r<0:continue
        assert r+(1-r)*beta==a*(1-sigma)
        assert a-r==(a*sigma+(1-a)*beta)/(1-beta)
        # Tight signed instances, arbitrary shifts, a negative minimum and equal extrema.
        for H in (0,1,7):
            A=a*(1-sigma)*H
            for m,M in ((beta*H,H),(-1,H),(0,0),(-2,-2)):
                for shift in (-109,0,412):
                    assert A+shift>=r*(M+shift)+(1-r)*(m+shift)
        valid+=1
    return valid


if __name__=='__main__':
    tested,doubles=short_cases()
    print(f'{tested} full short-tour runs; {doubles} exchanges removed a second marked edge.')
    tested,steps=long_cases()
    print(f'{tested} signed long-tour runs; {steps} negative-edge exchanges after safe joining.')
    print(f'{ratios()} finite orders checked at d=floor(sqrt(n)).')
