"""Verify the marked-zero partition with optional finite-population depletion."""
from types import SimpleNamespace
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


def partition(td,ta,ends):
    """Provide consecutive C/N bins through 1 as (upper endpoint, extraction tilt)."""
    td,ta = F(td),F(ta)
    bins = []
    left = F(0)
    assert td >= 0 and ta >= 0
    for right,psi in ends:
        right,psi = F(right),F(psi)
        assert left < right <= 1 and 0 < psi <= 1
        bins.append((left,right,psi))
        left = right
    assert left == 1
    return td,ta,tuple(bins)


PLAIN = partition(0,0,[(1,1)])


def read_choices(path, expansion):
    header, *lines = path.read_text().splitlines()
    assert header == f"# expansion {expansion}"
    vectors, choices = [], {}
    fallback = None
    splits = {}
    for line in lines:
        key, *terms = line.split()
        if key == "w":
            td,ta,c,psi = map(F, terms)
            ends = [(c,psi),(1,1)] if c else [(1,1)]
            vectors.append(partition(td,ta,ends))
        elif key == "p":
            td,ta,*terms = map(F,terms)
            assert terms and len(terms)%2 == 0
            vectors.append(partition(td,ta,zip(terms[::2],terms[1::2])))
        elif key == "split":
            address, axis = terms
            serial, bits = address.split(":")
            target = int(serial), bits
            assert set(bits) <= {"0", "1"} and axis in ("x", "A", "B") and target not in splits
            splits[target] = axis
        elif key == "fallback":
            index, = map(int,terms)
            assert fallback is None and 0 <= index < len(vectors)
            fallback = vectors[index]
        else:
            serial, bits = key.split(":")
            index, = map(int, terms)
            key = int(serial),bits
            assert key not in choices and 0 <= index < len(vectors)
            choices[key] = vectors[index]
    return choices, fallback, splits


def marked_window(vector, z, transition, touch, stub, single, double,
                  raw_zeros, left_mark, right_mark, marker, safe):
    result = []
    for previous, center in ((0,0), (0,1), (1,0), (1,1)):
        total = 0
        for following in (0,1):
            left, right = previous != center, center != following
            raw = int(left) + int(right)
            ordinary = int(left and not left_mark) + int(right and not right_mark)
            if center and ordinary == 2:
                continue
            weight = z if following else 1
            if right:
                weight *= transition
            if right_mark and (center or following):
                weight *= touch
            if center:
                if ordinary == 1:
                    weight *= stub
            else:
                degree = raw if raw_zeros else ordinary
                if degree == 1:
                    weight *= single
                if degree == 2:
                    weight *= double
                if ordinary == 1 and raw == 2:
                    weight *= marker
                if ordinary == 1 and raw == 1:
                    weight *= safe
            total += weight * vector[2*center+following]
        result.append(total)
    return result


def zero_exposure(v, z, lower, td, ta):
    """Return the baseline single, double, ordinary-single tilt and log compensation."""
    j, k = v / (1-v), z / (1-z)
    single = (1-v) / (1+j*ta)
    double = (1-z) / ((1+j*ta)*(1+(k-j)*td))
    ordinary = (1-v-lower) / (1-v)
    compensation = ((k-j)*td**2 + j*ta**2) / 2
    return single, double, ordinary, compensation


def check(table, tree_file, certificate, expansion, four, period, kernel, refined, choices_file, *,
          exposure=zero_exposure, price_overrides=None):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert period.PERIOD == 7 and 1 < expansion < 2
    vectors, nodes = read_certificate(certificate, F(92,57))
    choices, fallback, splits = read_choices(choices_file, expansion)
    price_overrides = dict(price_overrides or {})
    for vector in price_overrides.values():
        assert len(vector) == 7 and min(vector) > 0 and min(vector[2:4]) >= 1
    corrected_boxes = 0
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
    def spectral(params, raw, seed, marker, safe):
        if marker == safe == 1:
            v = four.positive_witness(period, params, raw, seed)
            return period.period_bound(v, *params, raw)
        assert 0 < marker <= 1 and 0 <= safe <= 1
        fm,fs = float(marker),float(safe)
        proposer = SimpleNamespace(apply_window=lambda *args: marked_window(*args,fm,fs))
        v = four.positive_witness(proposer, params, raw, seed)
        assert len(v) == 4 and min(v) > 0
        image = v
        for left,right in reversed([(False, False)]*5+[(False,True),(True,False)]):
            image = marked_window(image,*params,raw,left,right,marker,safe)
        ratio = max(F(a,b) for a,b in zip(image,v))
        bound = F(ceil(10**18*ratio),10**18)
        assert bound > 0 and all(a <= bound*b for a,b in zip(image,v))
        return bound

    def exponent(box, pars, seeds, correction):
        (a,b),(l,h),(L,U) = box
        z1,z2,ell,mu,u,r,theta = pars
        r = min(r,1-l) if l else F(1)
        assert 0 < r <= 1-l and 0 <= L <= U <= F(1,2)
        f = l*a/(1-a)
        tr, touch = 1/(ell*mu), power(mu, expansion)
        m1 = (z1,tr,touch,u*power(1/theta, U if theta<=1 else L),1,theta)
        td,ta,branches = correction
        v, z = L*f, (1-U)*f
        assert 0 <= v <= z < 1
        slopes = []
        for y in (l,h):
            terms = [(-y,u),(-1,z1*z2)]
            if y < 1-r:
                assert y > 0
                terms += [(y,y/(1-r)),(1-y,(1-y)/r)]
            slopes.append(log_sum(terms))
        bounds = []
        for lower,upper,marker in branches:
            # B and C are disjoint, so C/N <= 1-v.
            if lower > 1-v:
                continue
            single, double, safe, cost = exposure(v, z, lower, td, ta)
            assert 0 < double <= single <= 1 and 0 <= safe <= 1
            m2 = (z2,tr,touch,r,single,double)
            constant = log_sum([(F(1,7),spectral(m1,False,seeds[:4],marker,F(1))),
                                (F(1,7),spectral(m2,True,seeds[4:],F(1),safe)),
                                (expansion/7,ell)])
            for x in (a,b):
                base = constant+x*max(slopes)+(1-x)*cost+log_sum([(x,x),(1-x,1-x)])
                bounds.append(base + log_sum([(-(1-x)*upper,marker)]))
        return max(bounds)

    def bisect(box, split):
        axis = ("x", "A", "B").index(split)
        low, high = box[axis]
        midpoint = (low + high) / 2
        for bit, half in enumerate(((low, midpoint), (midpoint, high))):
            child = list(box)
            child[axis] = half
            yield str(bit), child

    def check_leaf(serial, path, box, chosen, seeds):
        nonlocal corrected_boxes
        chosen = price_overrides.pop((serial, path), chosen)
        split = splits.pop((serial, path), None)
        if split is not None:
            for bit, child in bisect(box, split):
                yield from check_leaf(serial, path + bit, child, chosen, seeds)
            return
        corr = choices.pop((serial, path), None)
        bound = exponent(box, chosen, seeds, PLAIN if corr is None else corr)
        if corr is not None:
            corrected_boxes += 1
        elif fallback is not None and bound >= -F(1,10**10):
            corrected_boxes += 1
            bound = min(bound, exponent(box, chosen, seeds, fallback))
        assert bound < 0, (serial, path, bound)
        yield bound

    def visit(serial, path, box, pars, seeds):
        node = nodes.pop((serial,path),None)
        if node in ("x", "A", "B"):
            for bit, child in bisect(box, node):
                yield from visit(serial, path + bit, child, pars, seeds)
        else:
            assert node is not None or not path
            chosen = pars if node is None else vectors[int(node)]
            yield from check_leaf(serial, path, box, chosen, seeds)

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
    assert not trees and not nodes and not choices and not splits and not price_overrides
    xmin = kernel.check_coverage(roots)
    assert xmin == F(1,10**7)
    kernel.check_small_sets(7,expansion,xmin)
    print(f"Expansion {expansion}: {serial} original leaves, {tested} final boxes, "
          f"{4*tested} distinct endpoint pairs; {corrected_boxes} corrected boxes; rational exponent <= {ceil(peak*10**15)}/10^15.",flush=True)
    return expansion
