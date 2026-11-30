"""Every feasible two-colour endpoint pattern through nine components."""
from itertools import product


def order(types):
    red = [(1, 1)]*types.count(2)
    blue = [(0, 0)]*types.count(0)
    mixed = [(1, 0)]*types.count(1)
    if len(red) > len(blue):
        return None
    if not red:
        return blue + mixed
    pairs = [p for red_blue in zip(red, blue) for p in red_blue]
    return pairs + blue[len(red):] + mixed


def run():
    tested = 0
    for n in range(1, 10):
        for types in product(range(3), repeat=n):
            ordered = order(types)
            if ordered is None:
                assert sum(types) > n
                continue
            assert sorted(map(sum, ordered)) == sorted(types)
            assert all(not (a[1] and ordered[(i+1) % n][0]) for i, a in enumerate(ordered))
            tested += 1
    print(f'{tested} feasible endpoint multisets and input orders checked.')


if __name__ == '__main__':
    run()
