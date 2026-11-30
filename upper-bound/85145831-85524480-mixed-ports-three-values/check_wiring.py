"""Construct the physical graph, lift assignments, and decode perturbed city tours."""
from collections import defaultdict, deque
from itertools import combinations, product
from random import Random
from check_contact import EDGES, HEAVY, MODES, PATHS, discrepancies
from gluing import glue, check_girth

R, D = 101, 163


def pair(a,b):
    return (a,b) if a<b else (b,a)


def even_orientation(edges):
    """head[e] picks exactly one endpoint. Each vertex is picked an even number of times."""
    adjacency=defaultdict(list)
    for k,(a,b) in enumerate(edges):
        adjacency[a].append((b,k)); adjacency[b].append((a,k))
    parent={}; order=[]
    for root in sorted(adjacency):
        if root in parent:
            continue
        parent[root]=None; queue=deque([root])
        while queue:
            v=queue.popleft(); order.append(v)
            for w,k in adjacency[v]:
                if w not in parent:
                    parent[w]=v,k;queue.append(w)
    tree={p[1] for p in parent.values() if p is not None}
    head={k:v for k,(u,v) in enumerate(edges) if k not in tree}
    parity=defaultdict(int)
    for v in head.values(): parity[v]^=1
    for v in reversed(order):
        if parent[v] is None:
            assert not parity[v], "Each component needs even edge count"
        else:
            w,k=parent[v]
            head[k]=v if parity[v] else w
            parity[head[k]]^=1
    assert set(head)==set(range(len(edges))) and not any(parity.values())
    return head


def double_cover(edges):
    """A connected double cover of each component, with an even number of edges."""
    roots={}
    def root(v):
        roots.setdefault(v,v)
        while v!=roots[v]:
            roots[v]=roots[roots[v]];v=roots[v]
        return v
    chords=[]
    for k,(u,v) in enumerate(edges):
        a,b=root(u),root(v)
        if a==b: chords.append(k)
        else: roots[a]=b
    flip={}
    for k in chords: flip.setdefault(root(edges[k][0]),k)
    assert set(flip)=={root(v) for e in edges for v in e}
    crossed=set(flip.values())
    lifted=[((u,s),(v,s^(k in crossed))) for s in (0,1) for k,(u,v) in enumerate(edges)]
    return lifted,even_orientation(lifted)


class Graph:
    def __init__(self, template, seed, girth=4, *, rail_price=R, signal_price=D):
        # Each source slot has two abstract hubs, a variable, and a sign.
        assert 0 <= rail_price <= signal_price
        self.rail_price = rail_price
        self.signal_price = signal_price
        self.slots=template; self.m=len(template); rng=Random(seed)
        self.hubs=defaultdict(list); self.inverse=even_orientation([(u,v) for u,v,_,_ in template])
        buckets=defaultdict(list)
        for i,(u,v,x,s) in enumerate(template):
            buckets[x,s].append(i)
            self.hubs[u].append(i); self.hubs[v].append(i)
        self.var=sorted({x for u,v,x,s in template})
        self.rail=[]; self.is_contact=[]; self.local_var=[]
        self.port=[]
        def node(x,contact):
            i=len(self.port);self.port.append({});self.local_var.append(x);self.is_contact.append(contact)
            return i
        self.abstract=defaultdict(list)
        for x in self.var:
            size=len(buckets[x,0])
            assert size==len(buckets[x,1]) and size
            q=7*size
            checks=[node(x,False) for _ in range(q)]
            for s in (0,1):
                order=list(checks)
                if s: rng.shuffle(order)
                circle=[]
                for j,c in enumerate(order):
                    circle.append(c)
                    if j%7==6:
                        t=node(x,True);circle.append(t)
                        self.abstract[x,s].append(t)
                for j,a in enumerate(circle):
                    b=circle[(j+1)%len(circle)];k=len(self.rail)
                    # At underlying bit 0 a top rail is active, then invert alternate edges.
                    bit=int(not s)^(j%2)
                    self.rail.append((a,b))
                    for v in (a,b): self.port[v][('r',k)]=bit
        # Compute both contact matchings by following selected rail paths.
        self.pure=[]
        graph=defaultdict(set)
        for bit in (0,1):
            adj=defaultdict(list)
            for k,(a,b) in enumerate(self.rail):
                if self.port[a]['r',k]^bit:
                    adj[a].append(b);adj[b].append(a)
            seen=set();cycles=0
            for v in range(len(self.port)):
                if v in seen:continue
                comp={v};stack=[v]
                while stack:
                    a=stack.pop()
                    for b in adj[a]:
                        if b not in comp:comp.add(b);stack.append(b)
                seen.update(comp); ends=[a for a in comp if self.is_contact[a]]
                if ends:
                    assert len(ends)==2 and all(len(adj[a])==1 for a in ends)
                    a,b=ends;graph[a].add(b);graph[b].add(a)
                else:cycles+=1
            self.pure.append(cycles)
        off=len(self.port)
        for members in self.hubs.values():
            for a,b in combinations(members,2):
                graph[off+a].add(off+b);graph[off+b].add(off+a)
        groups=[(sorted(self.abstract[x,s]),[off+i for i in buckets[x,s]]) for x in self.var for s in (0,1)]
        joins,_=glue(graph,groups,girth)
        check_girth(graph,joins,girth)
        self.slot={a:b-off for a,b in joins}
        self.contact={b:a for a,b in self.slot.items()}
        for a,k in self.slot.items():
            u,v,x,s=self.slots[k]
            for h in (u,v): self.port[a]['h',h]=s^int(self.inverse[k]==h)
        self.by_key=[]
        for a,links in enumerate(self.port):
            assert len(links)==4
            public={}
            for mode in (0,1):
                active=[key for key,value in links.items() if value^mode]
                if self.is_contact[a]:
                    active.sort(key=lambda key: key[0]!='h')
                    assert [k[0] for k in active]==['h','r']
                for i,key in enumerate(active):
                    public[key]=2*mode+i
            self.by_key.append(public)
        self.n=8*len(self.port); self.edge_info={}
        def insert(u,v,w,kind):
            e=pair(u,v)
            assert e not in self.edge_info
            self.edge_info[e]=w,kind
        for v,contact in enumerate(self.is_contact):
            for k,(a,b) in enumerate(EDGES):
                weight = signal_price if contact and k in HEAVY else rail_price
                insert(8*v+a,8*v+b,2*weight,('i',v,k))
        for k,(a,b) in enumerate(self.rail):
            insert(8*a+self.by_key[a]['r',k],8*b+self.by_key[b]['r',k],2*rail_price,('r',a,b))
        for h,slots in self.hubs.items():
            for x,y in combinations(slots,2):
                a,b=self.contact[x],self.contact[y]
                insert(8*a+self.by_key[a]['h',h],8*b+self.by_key[b]['h',h],2*signal_price,('h',a,b))
        self.H=sum(9*signal_price+7*rail_price if c else 16*rail_price for c in self.is_contact)

    def decode(self,tour):
        assert sorted(tour)==list(range(self.n))
        d=[[0]*4 for _ in self.port]; W=0
        for a,b in zip(tour,tour[1:]+tour[:1]):
            item=self.edge_info.get(pair(a,b))
            if item:
                w,kind=item;W+=w
                if kind[0]!='i':
                    for y in (a,b):d[y//8][y%8]+=1
        x=[]
        for a,q in enumerate(d):
            if self.is_contact[a]:
                j=min(range(2),key=lambda i:discrepancies(q,MODES[i]))
            else:j=min(range(2),key=lambda i:sum(t%2!=v for t,v in zip(q,MODES[i])))
            x.append(j)
        broken=sum(x[a]!=x[b] for a,b in self.rail)
        odd=sum(sum(x[self.contact[i]]^self.slots[i][3] for i in slots)%2 for slots in self.hubs.values())
        assert W+self.signal_price*odd+self.rail_price*broken<=self.H
        return W,odd,broken

    def witness(self,assignment):
        adj=defaultdict(set)
        def add(a,b):adj[a].add(b);adj[b].add(a)
        for v,x in enumerate(self.local_var):
            path=PATHS[assignment[x]]
            for a,b in zip(path,path[1:]):add(8*v+a,8*v+b)
        for k,(a,b) in enumerate(self.rail):
            if self.port[a]['r',k]^assignment[self.local_var[a]]:
                add(8*a+self.by_key[a]['r',k],8*b+self.by_key[b]['r',k])
        faults=0
        for h,slots in self.hubs.items():
            active=[self.contact[i] for i in slots if (self.slots[i][3]^assignment[self.slots[i][2]]^(self.inverse[i]==h))]
            faults+=len(active)%2
            for a,b in zip(active[::2],active[1::2]):
                add(8*a+self.by_key[a]['h',h],8*b+self.by_key[b]['h',h])
        assert all(1<=len(adj[v])<=2 for v in range(self.n))
        edges=sum(self.edge_info[pair(v,w)][0] for v,lst in adj.items() for w in lst if v<w)
        assert edges==self.H-self.signal_price*faults
        seen=set();tour=[];cycles=0
        for v in sorted(range(self.n),key=lambda u:len(adj[u])):
            if v in seen:continue
            if len(adj[v])==2:cycles+=1
            while v not in seen:
                seen.add(v);tour.append(v)
                options=adj[v]-seen
                if not options:break
                v=min(options)
        W,*_=self.decode(tour)
        assert W>=self.H-self.signal_price*(faults+2*cycles)
        return tour,W,cycles


def test_base_graph(path):
    rows=[tuple(map(int,r.split())) for r in path.read_text().splitlines()]
    lifted,head=double_cover([(u,112+v) for u,v,c in rows])
    labels=[c for u,v,c in rows]*2
    # The difference of the two hub parities counts only inverted incidences,
    # so the orientation assertion proves equality for every input word.
    for w in [0, *[1 << j for j in range(15)], (1 << 15)-1]:
        raw=defaultdict(int); mixed=defaultdict(int)
        for k,(u,v) in enumerate(lifted):
            bit=(w>>(labels[k]-1))&1
            for h in (u,v):
                raw[h]^=bit
                mixed[h]^=bit^int(head[k]==h)
        assert raw==mixed
    return len(lifted)


def main():
    base=[(0,1)]*3
    double,_=double_cover(base)
    slots=[]
    for rep in range(4):
        for a,b in product((0,1),repeat=2):
            for k,(u,v) in enumerate(double):
                label=k%3;sign=(a,b,a^b)[label]
                h=rep,a,b
                slots.append(((h,u),(h,v),label,sign))
    rng=Random(121)
    G=Graph(slots,20261130,4)
    for assignment in product((0,1),repeat=3):
        tour,W,cycles=G.witness(assignment)
        for _ in range(12):
            a,b=sorted(rng.sample(range(G.n),2));tour[a:b]=reversed(tour[a:b]);G.decode(tour)
    for _ in range(30):G.decode(rng.sample(range(G.n),G.n))
    print(f"{G.n} physical cities, {G.m} signed contacts, eight canonical lifts and 126 decoded arbitrary or perturbed tours")


if __name__=='__main__':
    main()
