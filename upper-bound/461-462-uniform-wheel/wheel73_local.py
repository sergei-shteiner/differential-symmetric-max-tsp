"""Check the local canonical-flip arguments independently on checker circles."""
from fractions import Fraction as F
from itertools import product
from wheel73 import STATES, step


def runs(bits):
    if min(bits) == max(bits):
        return []
    result = []
    for start in range(len(bits)):
        if bits[start-1] == bits[start]:
            continue
        r = [start]
        while bits[(r[-1]+1) % len(bits)] == bits[start]:
            r.append((r[-1]+1) % len(bits))
        result.append(r)
    return result


def contact_data(bits, marks):
    m = len(bits)
    d = len(marks)
    J = sum(bits[i-1] != bits[i] for i in range(m))
    p = [sum(bits[i-1] == bits[i] == colour for i in marks) for colour in (0, 1)]
    C = min(d//2, d-p[0], d-p[1])
    if min(p) == d//2 and max(p) == d//2:
        return C, J, ("tie", 0)
    if max(p) >= d//2:
        return C, J, ("major", p.index(max(p)))
    return C, J, ("center", 0)


def flip(bits, indices):
    answer = list(bits)
    for i in indices:
        answer[i] ^= 1
    return tuple(answer)


def check_flips(bits, marks):
    C, J, (mode, pref) = contact_data(bits, marks)
    # Compare every possible contact choice with C-J directly.
    scores = []
    for contacts in product((0,1), repeat=len(marks)):
        marked = dict(zip(marks, contacts))
        outer = sum(int(bits[i-1] != bits[i]) if i not in marked else
                    int(bits[i-1] != marked[i])+int(bits[i] != marked[i]) for i in range(len(bits)))
        scores.append(min(sum(contacts), len(marks)-sum(contacts)) - outer)
    assert max(scores) == C-J
    for r in runs(bits):
        k = len(r)
        fav = mode == "center" or (mode == "major" and bits[r[0]] == pref)
        touches = bool((set(r) | {(r[-1]+1) % len(bits)}) & set(marks))
        if k <= 4:
            Cp, Jp, _ = contact_data(flip(bits, r), marks)
            for crossings in range(k+1):
                reject = (k == 1 or k == 2 and (fav or not touches) or
                          crossings > 0 and (k <= 3 or fav or not touches))
                if reject:
                    # This tests every possible matching contribution, using
                    # its upper bound on the change (internal pairs improve it).
                    assert (Cp-Jp - (k-2*crossings), -Jp) > (C-J, -J)
        if k >= 2:
            for boundary in (r[0],r[-1]):
                Cp, Jp, _ = contact_data(flip(bits,[boundary]),marks)
                assert (Cp-Jp+1, -Jp, 1) > (C-J, -J, 0)


def direct_weight(bits, marks, mode, pref, u, a, z, G, e0, e1):
    """List maximal runs first; do not use the ten-state transfer."""
    marked = set(marks)
    edges = [(bits[i-1], bits[i]) for i in range(len(bits))]
    J = sum(x != y for x, y in edges)
    if mode == "tie" and any(edges[i][0] != edges[i][1] for i in marks):
        return 0
    chosen = sum((edges[i][0] == edges[i][1] == pref if mode == "major"
                  else max(edges[i])) for i in marks)
    w = z**sum(bits) * (u*G)**J * a**chosen
    for r in runs(bits):
        k = len(r)
        touch = bool((set(r) | {(r[-1]+1) % len(bits)}) & marked)
        fav = mode == "center" or mode == "major" and bits[r[0]] == pref
        if k == 1 or (k == 2 and (not touch or fav)):
            return 0
        if k in (2,3) or (k == 4 and (not touch or fav)):
            w *= (e1 if bits[r[0]] else e0)**(k-2)
    return w


def check_trace(lengths):
    n = sum(lengths)
    marks = (0, lengths[0])
    all_words = list(product((0,1),repeat=n))
    for bits in all_words:
        check_flips(bits,marks)
    params = tuple(map(F, ("1/3", "3/2", "4/3", "3/4", "1/2", "2/3")))
    for mode,pref in (("plain",0),("center",0),("major",0),("major",1),("tie",0)):
        total = sum(direct_weight(w,marks,mode,pref,*params) for w in all_words)
        trace = 0
        for start in range(len(STATES)):
            col = [int(i==start) for i in range(len(STATES))]
            for g in reversed(lengths):
                for i in reversed(range(g)):
                    col = step((mode,pref),i,*params,col)
            trace += col[start]
        assert trace == total


def main():
    check_trace((5,5))
    check_trace((5,6))
    print("3,072 checker words, every contact labelling, all eligible local flips, "
          "and ten independent direct cyclic traces passed.")


if __name__ == "__main__":
    main()
