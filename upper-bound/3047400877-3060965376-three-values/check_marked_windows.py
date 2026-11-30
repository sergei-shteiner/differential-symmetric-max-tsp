"""Small direct checks for the two marked transfer weights and all three exposure stages."""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial



def transfer_trace(marked_window, params, raw, marker, safe):
    total = 0
    for basis in range(4):
        image = [int(i == basis) for i in range(4)]
        for left,right in reversed([(False, False)]*5+[(False,True),(True,False)]):
            image = marked_window(image,*params,raw,left,right,marker,safe)
        total += image[basis]
    return total


def direct(words, params, raw, marker, safe):
    z,t,m,u,v,w = params
    total = 0
    for bits in words:
        # The gap (5,6) is the marked gap in the ordered seven-window product.
        crossing = [bits[i] != bits[(i+1)%7] for i in range(7)]
        ordinary = [crossing[i] and i != 5 for i in range(7)]
        weight = z**sum(bits) * t**sum(crossing) * m**int(bits[5] or bits[6])
        for i in range(7):
            od = int(ordinary[i-1]) + int(ordinary[i])
            rd = int(crossing[i-1]) + int(crossing[i])
            if bits[i]:
                weight *= (1,u,0)[od]
            else:
                degree = rd if raw else od
                weight *= (1,v,w)[degree]
                if (od,rd) == (1,2):
                    weight *= marker
                if (od,rd) == (1,1):
                    weight *= safe
        total += weight
    return total


def counts(n):
    for a in range(n+1):
        for b in range(n+1-a):
            for c in range(n+1-a-b):
                yield (a,b,c,n-a-b-c)


def check_matchings(n):
    permutations_ = list(permutations(range(n)))
    cases = 0
    for first in counts(n):
        b,c,g,_ = first
        z = b+c+g
        types = tuple(t for t,total in enumerate(first) for _ in range(total))
        for second in counts(n):
            d,o,m,_ = second
            valid = 0
            for pi in permutations_:
                # The double avoids the first three classes, the ordinary single
                # avoids the first two, and the marked single avoids only class 0.
                valid += (all(types[p] >= 3 for p in pi[:d])
                          and all(types[p] >= 2 for p in pi[d:d+o])
                          and all(types[p] >= 1 for p in pi[d+o:d+o+m]))
            bound = (1-F(z,n))**d * (1-F(b+c,n))**o * (1-F(b,n))**m
            assert F(valid,factorial(n)) <= bound
            cases += 1
    return cases


def check_windows(marked_window):
    params = tuple(F(a,b) for a,b in [(4,3),(8,9),(16,13),(6,7),(9,10),(4,5)])
    words = list(product((0,1), repeat=7))
    tested = 0
    for raw,marker,safe in product((False,True),(F(1),F(2,3)),(F(0),F(3,5),F(1))):
        assert direct(words,params,raw,marker,safe) == transfer_trace(marked_window,params,raw,marker,safe)
        tested += 1
    cases = sum(check_matchings(n) for n in range(1,6))
    print(f"{tested} exact traces for all 128 period-seven words; "
          f"{cases} ordered type-count pairs with all permutations up to size 5.")
