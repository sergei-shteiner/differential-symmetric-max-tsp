"""Check the local isolation events used in the tripartite high-girth bound."""
from fractions import Fraction
from itertools import product


def nearby_edges(c, n=13):
    layer, i = c
    return {frozenset((c,(layer,(i-1)%n))), frozenset((c,(layer,(i+1)%n)))}


def check(centers):
    edges = set.union(*(nearby_edges(c) for c in centers))
    touched = sorted(set.union(*(set(e) for e in edges)))
    total = 0
    for word in product(range(2), repeat=len(touched)):
        values = dict(zip(touched,word))
        total += all(len({values[v] for v in e})==2 for e in edges)
    assert Fraction(total,2**len(touched)) == Fraction(1,2**len(edges))
    return len(edges)


def main():
    assert check([(0,0),(1,0)]) == 4
    for a,b in product((1,2,3),repeat=2):
        r = (a==1)+(b==1)
        assert check([(0,0),(1,0),(0,a),(1,b)]) == 8-r
    assert check([(0,0),(1,0),(0,1),(2,0)]) == 7
    assert check([(0,0),(1,0),(2,0),(3,0)]) == 8
    g = Fraction(1,4)-Fraction(1,32)+Fraction(1,128)
    assert g == Fraction(29,128) and g/24 < Fraction(1,100)
    print("All local overlap types, starting expectation and final barrier passed.")


if __name__ == "__main__":
    main()
