"""Exact Laurent-polynomial bounds on small cuts of the 6.5 and 6.8 wheels."""

from collections import Counter
from fractions import Fraction


def trace_coefficients(spacings):
    # Entries store powers of t; each monomial has coefficient 1.
    direct = ((0, 5), (5, 2))
    contact = ((0, 1), (1, -2))
    matrix = [[Counter({0: 1}), Counter()], [Counter(), Counter({0: 1})]]
    for spacing in spacings:
        for step in [direct] * (spacing - 1) + [contact]:
            result = [[Counter() for _ in range(2)] for _ in range(2)]
            for i in range(2):
                for j in range(2):
                    for k in range(2):
                        for degree, coefficient in matrix[i][k].items():
                            result[i][j][degree + step[k][j]] += coefficient
            matrix = result
    return matrix[0][0] + matrix[1][1]


def main():
    cap = Fraction(11, 50)
    assert cap**6 >= Fraction(1, 10_000)
    for spacings in [(6, 5), (6, 6, 6, 6, 5)]:
        coefficients = trace_coefficients(spacings)
        assert coefficients.pop(0) == 1
        assert min(coefficients) == 6
        assert all(c > 0 for c in coefficients.values())
        slope = sum(c * cap ** (d - 6) for d, c in coefficients.items()) / sum(spacings)
        assert slope < Fraction(2, 5)
    # e^(28/25) < e^(3/2) < 9/2. The second inequality
    # is verified by bounding the Taylor remainder with a geometric series.
    terms = [Fraction(1)]
    for j in range(1, 9):
        terms.append(terms[-1] * Fraction(3, 2 * j))
    first_omitted = terms[-1] * Fraction(3, 18)
    tail = first_omitted / (1 - Fraction(3, 20))
    assert sum(terms) + tail < Fraction(9, 2)
    assert Fraction(9, 2) * cap < 1
    print("Verified both exact period trace slopes < 2/5 and geometric ratio < 1.")


if __name__ == "__main__":
    main()
