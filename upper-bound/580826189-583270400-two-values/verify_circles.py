"""Certify the full period-61 cover with the coupled boundary cost and zero-set depletion."""
from fractions import Fraction as F
from functools import cache
from math import ceil, floor


def read_tree(path, expansion):
    heading, *lines = path.read_text().splitlines()
    assert heading == f"# period 61 expansion {expansion}"
    vectors, nodes = [], {}
    for line in lines:
        key, *values = line.split()
        if key == "w":
            pars = tuple(map(F, values))
            assert len(pars) == 9 and min(pars[:7]) > 0
            assert min(pars[2:4]) >= 1 and min(pars[7:]) >= 0
            vectors.append(pars)
        else:
            i, path = key.split(":")
            key = int(i), path
            assert key not in nodes and len(values) == 1
            node, = values
            assert node in ("x", "A", "B") or node.isdecimal() and int(node) < len(vectors)
            nodes[key] = node
    return vectors, nodes


def check(table, certificate, expansion, period, windows, wheel):
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    lines = table.read_text().splitlines()
    assert lines[0].split() == ["#", "44544544544545", "20001/20000", str(windows.SCALE)]
    assert sum(period.GAPS) == 61 and len(period.GAPS) == 14 and min(period.GAPS) == 4
    assert F(651,650) < expansion < 2
    assert period.RANGES[0][0] == 0 and period.RANGES[-1][1] == F(1,2)
    assert all(a[1] == b[0] for a, b in zip(period.RANGES, period.RANGES[1:]))
    vectors, nodes = read_tree(certificate, expansion)

    @cache
    def logbox(z):
        a, b = wheel.enclosed_log(z)
        return F(floor(a*10**18),10**18), F(ceil(b*10**18),10**18)

    def log_upper(terms):
        return sum(c*logbox(z)[int(c>=0)] for c,z in terms)

    @cache
    def spectral(params, raw, seed):
        return period.period_bound(windows, params, raw, seed)

    @cache
    def power(base, exp):
        if exp == 0 or base == 1:
            return F(1)
        # Small denominators may be checked by raising to integer powers;
        # interval logarithms also handle deeply bisected rational boxes.
        from decimal import Decimal, ROUND_CEILING, localcontext
        with localcontext() as ctx:
            ctx.prec = 60
            b = Decimal(base.numerator)/Decimal(base.denominator)
            s = Decimal(exp.numerator)/Decimal(exp.denominator)
            v = (b.ln()*s).exp()*Decimal("1.00000000000001")
            candidate = F(int((v*10**18).to_integral_value(rounding=ROUND_CEILING))+1,10**18)
        assert exp >= 0 and logbox(candidate)[0] >= exp*logbox(base)[1]
        return candidate

    def bound(box, pars, seeds):
        (a,b),(lo,hi),(L,U) = box
        z1,z2,ell,mu,u,r,theta,t,w = pars
        r = min(r, 1-lo) if lo else F(1)
        f = lo*a/(1-a)
        z, beta = (1-U)*f, L*f
        assert 0 <= beta <= z < 1
        k,j = z/(1-z),beta/(1-beta)
        extra = ((k-j)*t*t+j*w*w)/2
        tr,touch = 1/(ell*mu),power(mu, expansion)
        pars1 = (z1,tr,touch,u*power(1/theta,U if theta<=1 else L),F(1),theta)
        pars2 = (z2,tr,touch,r,(1-beta)/(1+j*w),(1-z)/((1+(k-j)*t)*(1+j*w)))
        assert 0 < pars2[-1] <= pars2[-2] <= 1
        constant = log_upper([(F(1,61),spectral(pars1,False,seeds[:4])),
                              (F(1,61),spectral(pars2,True,seeds[4:])),(14*expansion/61,ell)])
        slopes = []
        for y in (lo,hi):
            terms = [(-y,u),(-1,z1*z2)]
            if y < 1-r:
                assert y > 0
                terms += [(y,y/(1-r)),(1-y,(1-y)/r)]
            slopes.append(log_upper(terms))
        return max(constant+x*max(slopes)+(1-x)*extra+log_upper([(x,x),(1-x,1-x)]) for x in (a,b))

    def visit(i, path, box, old_pars, seed):
        action = nodes.pop((i,path),None)
        if action in ("x","A","B"):
            j = ("x","A","B").index(action)
            l,h = box[j]; mid = (l+h)/2
            for bit,interval in enumerate(((l,mid),(mid,h))):
                child = list(box)
                child[j] = interval
                yield from visit(i,path+str(bit),child,old_pars,seed)
        else:
            assert action is not None or not path
            chosen = old_pars if action is None else vectors[int(action)]
            value = bound(box,chosen,seed)
            assert value < 0, (i,path,float(value))
            yield value

    boxes, count, root_count, peak = [], 0, 0, F(-1)
    for line in lines[1:]:
        if not line or line.startswith("#"):
            continue
        row = list(map(int,line.split()))
        assert len(row)==19 and min(row[11:])>0
        a,b,lo,hi,z1,z2,ell,mu,u,r = (F(v,windows.SCALE) for v in row[:10])
        assert 0<a<b<=F(1,2) and 0<=lo<hi<=1 and 0<r<=1-lo
        assert min(z1,z2,u)>0 and min(ell,mu)>=1 and (lo or r==1)
        boxes.append((a,b,lo,hi))
        for L,U,theta in period.RANGES:
            pars = z1,z2,ell,mu,u,r,theta,F(0),F(0)
            for value in visit(root_count,"",[(a,b),(lo,hi),(L,U)],pars,tuple(row[11:])):
                peak = max(peak,value)
                count += 1
            root_count += 1
    assert not nodes and root_count==2068 and len(boxes)==517
    xmin = wheel.check_coverage(boxes)
    assert xmin == F(1,1000)
    wheel.check_small_sets(min(period.GAPS),expansion,xmin)
    print(f"Period 61, expansion {expansion}: {root_count} roots, {count} boxes, "
          f"{4*count} endpoint pairs, max exponent ≤ {ceil(peak*10**15)}/10^15.",flush=True)
    return expansion
