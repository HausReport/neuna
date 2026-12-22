"""Check the R3 family-cancellation identity in Temperley--Lieb form.

With sigma_i = A + A^{-1} e_i and
    e_i^2 = d e_i,  e_1 e_2 e_1 = e_1,  e_2 e_1 e_2 = e_2,
the two R3 words differ by
    (A + A^{-3} + A^{-1} d)(e_1 - e_2).
Substituting the R2 circle value d = -A^2 - A^{-2} makes the difference
zero.  The check compares the state families before closing the braid.

Run with Python 3.9 or later:
    python3 r3_smoothing_check.py
"""

from collections import defaultdict
from functools import lru_cache
from math import comb

# A monomial is (net A-exponent, d-exponent).
Monomial = tuple[int, int]
Polynomial = dict[Monomial, int]


@lru_cache(None)
def reduce_word(word: tuple[int, ...]) -> dict[tuple[int, ...], Polynomial]:
    """Reduce a word in e_1, e_2 to a sum of reduced words."""
    for i in range(len(word) - 1):
        if word[i] == word[i + 1]:
            shortened = word[:i] + (word[i],) + word[i + 2:]
            result: dict[tuple[int, ...], Polynomial] = defaultdict(dict)
            for reduced, polynomial in reduce_word(shortened).items():
                result[reduced] = {
                    (x, y, d + 1): coefficient
                    for (x, y, d), coefficient in polynomial.items()
                }
            return dict(result)
    for i in range(len(word) - 2):
        if word[i : i + 3] in ((1, 2, 1), (2, 1, 2)):
            shortened = word[:i] + (word[i],) + word[i + 3:]
            return reduce_word(shortened)
    return {word: {(0, 0, 0): 1}}


def expand(sequence: tuple[int, ...]) -> dict[tuple[int, ...], Polynomial]:
    """Expand a product of sigma_i = A + A^{-1} e_i."""
    current: dict[tuple[int, ...], Polynomial] = {(): {(0, 0, 0): 1}}
    for generator in sequence:
        following: dict[tuple[int, ...], Polynomial] = defaultdict(
            lambda: defaultdict(int)
        )
        for word, polynomial in current.items():
            # A term: append nothing and multiply by A.
            for reduced, factor in reduce_word(word).items():
                for monomial, coefficient in polynomial.items():
                    for extra, factor_coefficient in factor.items():
                        exponent = (
                            monomial[0] + 1 + extra[0],
                            monomial[1] + extra[1],
                            monomial[2] + extra[2],
                        )
                        following[reduced][exponent] += coefficient * factor_coefficient
            # A^{-1} e_i term: append the generator and reduce the full word.
            for reduced, factor in reduce_word(word + (generator,)).items():
                for monomial, coefficient in polynomial.items():
                    for extra, factor_coefficient in factor.items():
                        exponent = (
                            monomial[0] + extra[0],
                            monomial[1] + 1 + extra[1],
                            monomial[2] + extra[2],
                        )
                        following[reduced][exponent] += coefficient * factor_coefficient
        current = {word: dict(polynomial) for word, polynomial in following.items()}
    return current


def difference(
    left: dict[tuple[int, ...], Polynomial],
    right: dict[tuple[int, ...], Polynomial],
) -> dict[tuple[int, ...], Polynomial]:
    """Return left minus right in canonical monomials, dropping zeros."""
    result: dict[tuple[int, ...], dict[Monomial, int]] = defaultdict(
        lambda: defaultdict(int)
    )
    for sign, side in ((1, left), (-1, right)):
        for word, polynomial in side.items():
            for (x, y, d), coefficient in polynomial.items():
                result[word][(x - y, d)] += sign * coefficient
    return {
        word: {
            monomial: coefficient
            for monomial, coefficient in polynomial.items()
            if coefficient
        }
        for word, polynomial in result.items()
        if any(polynomial.values())
    }


def substitute_circle_value(polynomial: Polynomial) -> dict[int, int]:
    """Substitute d = -A^2 - A^{-2}; return Laurent coefficients in A."""
    result: dict[int, int] = defaultdict(int)
    for (exponent, d), coefficient in polynomial.items():
        for k in range(d + 1):
            shifted = exponent + 4 * k - 2 * d
            result[shifted] += coefficient * (-1) ** d * comb(d, k)
    return {exponent: value for exponent, value in result.items() if value}


def main() -> None:
    left = expand((1, 2, 1))
    right = expand((2, 1, 2))
    delta = difference(left, right)

    expected_e1 = {(1, 0): 1, (-3, 0): 1, (-1, 1): 1}
    expected_e2 = {(1, 0): -1, (-3, 0): -1, (-1, 1): -1}
    other_words = {word: polynomial for word, polynomial in delta.items() if word not in ((1,), (2,))}

    print("R3 state-family difference")
    print("  e_1 coefficient : A + A^-3 + A^-1 d")
    print("  e_2 coefficient : -(A + A^-3 + A^-1 d)")
    print("  other words     :", other_words or "none")

    assert delta.get((1,), {}) == expected_e1
    assert delta.get((2,), {}) == expected_e2
    assert not other_words

    for word in ((1,), (2,)):
        reduced = substitute_circle_value(delta[word])
        print(f"  after d = -A^2 - A^-2, e_{word[0]} coefficient:", reduced or "0")
        assert not reduced

    print("R3 difference vanishes after the R2 circle relation: True")


if __name__ == "__main__":
    main()
