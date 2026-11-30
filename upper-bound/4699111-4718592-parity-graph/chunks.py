"""Exact checks for the one-circle deterministic chunk construction."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, prod


def exponentiated_information(table):
    """For a joint count table return exp(sample size * total correlation)."""
    total = sum(table.values())
    coordinates = len(next(iter(table)))
    margins = [Counter() for _ in range(coordinates)]
    for labels, count in table.items():
        for i, label in enumerate(labels):
            margins[i][label] += count
    answer = Fraction(1)
    for labels, count in table.items():
        if count:
            denominator = prod(margins[i][label] for i, label in enumerate(labels))
            answer *= Fraction(count * total**(coordinates-1), denominator)**count
    return answer


def switches(word):
    return sum(bit != word[i-1] for i, bit in enumerate(word))


def check_offset_words():
    count = 0
    for labels in product((0, 1), repeat=4):
        if sum(labels) != 2:
            continue
        for raw in product((0,1), repeat=8):
            joint = Counter((labels[i//2], bit) for i, bit in enumerate(raw))
            offsets = (raw[::2], raw[1::2])
            offset_information = 1
            for word in offsets:
                assert switches(word) <= switches(raw)
                offset_information *= exponentiated_information(Counter(zip(labels, word)))
            assert exponentiated_information(joint) <= offset_information
            internal = sum(raw[i] != raw[i+1] for i in range(0,8,2))
            assert internal <= switches(raw)
            count += 1
    return count


def check_clause_types():
    k = 4
    multiplicities = defaultdict(Counter)
    words = list(product((0,1), repeat=k))
    for triple in product(words, repeat=3):
        margins = tuple(map(sum, triple))
        joint = Counter(zip(*triple))
        key = tuple(sorted(joint.items()))
        multiplicities[margins][key] += 1
    types = 0
    for margins, tables in multiplicities.items():
        total = prod(comb(k,w) for w in margins)
        assert sum(tables.values()) == total
        conditioning = Fraction(1)
        for w in margins:
            p = Fraction(w,k)
            conditioning *= comb(k,w) * p**w * (1-p)**(k-w)
        for key, count in tables.items():
            information = exponentiated_information(dict(key))
            probability = Fraction(count,total)
            assert probability * conditioning * information <= 1
            types += 1
    return types


def check_gap():
    r, u, v = 8, 37, 263
    sample = u**(2*r) * v**2
    tau = Fraction(100001,100000)
    noise = Fraction(1,100000)
    no_moment = (1+Fraction(1,sample))/2 + noise*(1-Fraction(1,sample))
    power = 1608
    product_bound = ((tau**4 * (1+Fraction(1,u))**3 * no_moment)**power
                     * 2**(3*power//r)
                     * (1+Fraction(1,v))**(3*(r-1)*power//r)
                     * sample**(power//201))
    assert product_bound < 1
    cutoff = 1 - Fraction(1,201)/Fraction(51,2)
    assert cutoff == Fraction(10249,10251)
    # The tilted count of all length-k strings is a product of free initial
    # chunk bits and independent internal transition positions.
    k = 6
    for width in (1,2,3,6):
        total = sum(Fraction(1,v)**sum(w[i] != w[i-1] for i in range(k) if i % width)
                    for w in product((0,1), repeat=k))
        assert total == 2**(k//width) * (1+Fraction(1,v))**(k-k//width)
    return cutoff


def check_accounting_limit():
    """The same tilted template count cannot certify kappa = 1/200."""
    # For r >= 20 the optimized variable term alone exceeds log 2, since
    # at r=20 its value is 3 h(1/15) and the optimum is nondecreasing in r.
    assert Fraction(15,14)**15 * 14 > 2**5
    for r in range(4,20):
        u = Fraction(300-r,r)
        v = Fraction(299*r-300,r)
        # Raise the optimistically minimized product to power 100*r.
        assert (2**300 * (1+1/u)**(300*r) * (1+1/v)**(300*(r-1))
                * u**(r*r) * v**r > 2**(100*r))


if __name__ == "__main__":
    check_accounting_limit()
    print(f"Exact cutoff {check_gap()}; {check_offset_words()} offset tests, "
          f"{check_clause_types()} clause type tables.")
