"""A local violating cut in the random weighted bi-wheel of Theorem 5."""

from fractions import Fraction
from math import comb


def weighted_cut(k, blocks):
    # Cycle indices 11i are contacts, and 11i+1,...,11i+10 are checkers.
    assert k >= 12*blocks
    n = 11*k
    checkers = [i for i in range(n) if i % 11]
    chosen_a = [11*(2*j)+t for j in range(blocks) for t in range(1, 11)]
    chosen_b = [11*i+1 for i in range(10*blocks)]
    matched = dict(zip(chosen_a, chosen_b))
    matched.update(zip(sorted(set(checkers)-set(chosen_a)), sorted(set(checkers)-set(chosen_b))))
    assert set(matched) == set(checkers) == set(matched.values())
    cut_a = set(chosen_a) | {11*(2*j+s) for j in range(blocks) for s in (0, 1)}
    cut_b = set(chosen_b) | {i-1 for i in chosen_b}
    transitions = [sum((j in side) != ((j+1)%n in side) for j in range(n)) for side in (cut_a, cut_b)]
    matched_cross = sum((j in cut_a) != (matched[j] in cut_b) for j in checkers)
    contacts = sum(sum(j % 11 == 0 for j in side) for side in (cut_a, cut_b))
    cost = Fraction(sum(transitions), 2)+matched_cross
    assert transitions == [2*blocks, 20*blocks] and matched_cross == 0
    assert cost == 11*blocks < min(contacts, 2*k-contacts) == 12*blocks
    return cost, contacts


def main():
    for k, blocks in ((12, 1), (24, 2), (100, 7)):
        cost, contacts = weighted_cut(k, blocks)
        print(f'{k} contacts per circle; {blocks} witnesses; cut weight {cost}; smaller contact side {contacts}')
    for k in (24, 120, 1000):
        p = Fraction(comb(k, 10), comb(10*k, 10))
        joint = Fraction(comb(k, 20), comb(10*k, 20))
        assert joint <= p*p
    print('Exact negative-covariance checks passed')


if __name__ == '__main__':
    main()
