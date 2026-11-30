"""Exact two-sided bounds for the iid low-degree sampling first moment."""

from collections import Counter
from fractions import Fraction

from vector_label_certificate import independent, make_syndromes


def main():
    _, syndromes = make_syndromes()
    counts = Counter(independent(t).bit_count() for t in syndromes)
    prob = {loss:Fraction(n,len(syndromes)) for loss,n in counts.items()}
    z = Fraction(4,15)
    moment = sum(p*z**loss for loss,p in prob.items())
    tilt_mean = sum(p*loss*z**loss for loss,p in prob.items())/moment

    # 2^(15/2) E(z^F) < z^(7/5), raised to the tenth power.
    assert 2**75 * moment**10 < z**14
    assert Fraction(143,100) < tilt_mean < Fraction(287,200)
    # D(tilted || original) = mean log2(z) - log2(moment);
    # log(z)<0 and mean > 143/100, giving an exact upper certificate.
    assert z**143 < 2**750 * moment**100
    best_project_gap = Fraction(4859,1179648)
    assert Fraction(287,200) < 360*best_project_gap
    print('IID first moment, mean occurrence two: certified 7/5 < critical loss < 287/200')
    print('Current ceiling requires block loss >=',360*best_project_gap,'even at 180 cities')


if __name__=='__main__':
    main()
