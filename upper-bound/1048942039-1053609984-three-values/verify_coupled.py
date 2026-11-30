"""Certify a terminal expansion with coupled first-circle boundary and conditioning costs."""
from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction as F
from functools import cache
from math import ceil, floor


def read_certificate(path, expansion):
    heading, *lines = path.read_text().splitlines()
    assert heading == f"# period 7 expansion {expansion}"
    vectors, nodes = [], {}
    for line in lines:
        key, *values = line.split()
        if key == "w":
            vector = tuple(map(F, values))
            assert len(vector) == 7 and min(vector) > 0 and min(vector[2:4]) >= 1
            vectors.append(vector)
        else:
            serial, path = key.split(":")
            ident = int(serial), path
            assert ident not in nodes and len(values) == 1
            node = values[0]
            assert node in ("x", "A", "B") or node.isdecimal() and int(node) < len(vectors)
            nodes[ident] = node
    return vectors, nodes


def check(table, tree_file, certificate, expansion, four, period, kernel, refined):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert period.PERIOD == 7 and 1 < expansion < 2
    vectors, nodes = read_certificate(certificate, expansion)
    raw = table.read_text().splitlines()
    assert raw[0].split() == ["#", "7", "129/80", str(period.SCALE)]
    rows = [tuple(map(int, line.split())) for line in raw[1:] if line and not line.startswith("#")]
    tilts, trees = refined.read_trees(tree_file)

    @cache
    def logs(z):
        low, high = kernel.enclosed_log(z)
        return F(floor(low*10**18),10**18), F(ceil(high*10**18),10**18)

    def log_sum(terms):
        return sum(c*logs(z)[int(c>=0)] for c,z in terms)

    @cache
    def power(b, s):
        if b == 1 or s == 0:
            return F(1)
        with localcontext() as ctx:
            ctx.prec = 55
            base = Decimal(b.numerator)/Decimal(b.denominator)
            exp = Decimal(s.numerator)/Decimal(s.denominator)
            proposed = (base.ln()*exp).exp() * Decimal("1.00000000000001")
            y = F(int((proposed*10**18).to_integral_value(rounding=ROUND_CEILING))+1,10**18)
        assert s >= 0 and logs(y)[0] >= s*logs(b)[1]
        return y

    @cache
    def spectral(params, raw, seed):
        v = four.positive_witness(period, params, raw, seed)
        return period.period_bound(v, *params, raw)

    def exponent(box, pars, seeds):
        (a,b),(l,h),(L,U) = box
        z1,z2,ell,mu,u,r,theta = pars
        r = min(r,1-l) if l else F(1)
        assert 0 < r <= 1-l and 0 <= L <= U <= F(1,2)
        f = l*a/(1-a)
        tr, touch = 1/(ell*mu), power(mu, expansion)
        m1 = (z1,tr,touch,u*power(1/theta, U if theta<=1 else L),1,theta)
        m2 = (z2,tr,touch,r,1-L*f,1-(1-U)*f)
        assert 0 < m2[-1] <= m2[-2] <= 1
        constant = log_sum([(F(1,7), spectral(m1,False,seeds[:4])),
                            (F(1,7), spectral(m2,True,seeds[4:])), (expansion/7,ell)])
        slopes = []
        for y in (l,h):
            terms = [(-y,u),(-1,z1*z2)]
            if y < 1-r:
                assert y > 0
                terms += [(y,y/(1-r)),(1-y,(1-y)/r)]
            slopes.append(log_sum(terms))
        return max(constant+x*max(slopes)+log_sum([(x,x),(1-x,1-x)]) for x in (a,b))

    def visit(serial, path, box, pars, seeds):
        node = nodes.pop((serial,path),None)
        if node in ("x","A","B"):
            axis = ("x","A","B").index(node)
            lo,hi = box[axis];mid = (lo+hi)/2
            for bit,part in enumerate(((lo,mid),(mid,hi))):
                child=list(box);child[axis]=part
                yield from visit(serial,path+str(bit),child,pars,seeds)
        else:
            assert node is not None or not path
            chosen = pars if node is None else vectors[int(node)]
            bound = exponent(box,chosen,seeds)
            assert bound < 0, (serial,path,bound)
            yield bound

    assert four.RANGES[0][0]==0 and four.RANGES[-1][1]==F(1,2)
    assert all(a[1]==b[0] for a,b in zip(four.RANGES,four.RANGES[1:]))
    serial, tested, peak, roots = 0,0,F(-1),[]
    for i,row in enumerate(rows):
        assert len(row) == 19
        a,b,l,h,z1,z2,ell,mu,u,r = [F(k, period.SCALE) for k in row[:10]]
        assert 0<a<b<=F(1,2) and 0<=l<h<=1 and 0<r<=1-l
        assert min(z1,z2,u)>0 and min(ell,mu)>=1 and min(row[11:])>0
        roots.append((a,b,l,h))
        for j,(lo,hi,theta) in enumerate(four.RANGES):
            for xx,aa,bb,t in refined.leaves(trees.pop((i,j),""),[(a,b),(l,h),(lo,hi)],theta,tilts):
                for bound in visit(serial,"",[xx,aa,bb],(z1,z2,ell,mu,u,r,t),row[11:]):
                    peak=max(peak,bound); tested+=1
                serial+=1
    assert not trees and not nodes
    xmin = kernel.check_coverage(roots)
    assert xmin == F(1,10**7)
    kernel.check_small_sets(7,expansion,xmin)
    print(f"Expansion {expansion}: {serial} original leaves, {tested} final boxes, "
          f"{4*tested} endpoint pairs; rational exponent <= {ceil(peak*10**15)}/10^15.",flush=True)
    return expansion
