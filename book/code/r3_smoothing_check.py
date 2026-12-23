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
from itertools import combinations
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

    check_leaf_table()



# ---------------------------------------------------------------------------
# Leaf-by-leaf classification of the two R3 trees.
#
# A state chooses, at each crossing, either the vertical smoothing (identity,
# weight a = A) or the horizontal one (the cup-cap e_i, weight b = A^{-1}).
# Its reduced form records the boundary connectivity as a basis word, and the
# d-exponent records the number of closed circles.  In the all-positive
# all-downward configuration the collision count is twice the number of
# horizontal smoothings, so it is a function of the stratum alone.


def leaf(
    sequence: tuple[int, ...], horizontal: frozenset[int]
) -> dict[tuple[int, ...], Polynomial]:
    """Resolve one state, including the weights a = A and b = A^{-1}."""
    current: dict[tuple[int, ...], Polynomial] = {(): {(0, 0, 0): 1}}
    for position, generator in enumerate(sequence):
        if position not in horizontal:
            continue
        following: dict[tuple[int, ...], Polynomial] = defaultdict(
            lambda: defaultdict(int)
        )
        for word, polynomial in current.items():
            for reduced, factor in reduce_word(word + (generator,)).items():
                for monomial, coefficient in polynomial.items():
                    for extra, factor_coefficient in factor.items():
                        exponent = (
                            monomial[0] + extra[0],
                            monomial[1] + extra[1],
                            monomial[2] + extra[2],
                        )
                        following[reduced][exponent] += coefficient * factor_coefficient
        current = {word: dict(polynomial) for word, polynomial in following.items()}
    # Each vertical smoothing contributes A, each horizontal one A^{-1}.
    shift = len(sequence) - 2 * len(horizontal)
    return {
        word: {(x + shift, y, d): coefficient for (x, y, d), coefficient in polynomial.items()}
        for word, polynomial in current.items()
    }


def leaf_summary(
    state: dict[tuple[int, ...], Polynomial]
) -> list[tuple[tuple[int, ...], int, int]]:
    """Return [(basis word, net A exponent, d exponent)] for a resolved state."""
    summary = []
    for word, polynomial in state.items():
        for (x, y, d), coefficient in polynomial.items():
            assert coefficient == 1, "a single state should resolve to a monomial"
            summary.append((word, x - y, d))
    return sorted(summary)


def stratum_sums(
    sequence: tuple[int, ...], count: int
) -> dict[tuple[int, ...], Polynomial]:
    """Sum the resolved states with exactly `count` horizontal smoothings."""
    total: dict[tuple[int, ...], Polynomial] = defaultdict(lambda: defaultdict(int))
    for horizontal in combinations(range(len(sequence)), count):
        for word, polynomial in leaf(sequence, frozenset(horizontal)).items():
            for monomial, coefficient in polynomial.items():
                total[word][monomial] += coefficient
    return {
        word: {m: c for m, c in polynomial.items() if c}
        for word, polynomial in total.items()
        if any(polynomial.values())
    }


def check_leaf_table() -> None:
    left_word, right_word = (1, 2, 1), (2, 1, 2)
    rows = []
    for count in range(4):
        for horizontal in combinations(range(3), count):
            left = leaf_summary(leaf(left_word, frozenset(horizontal)))
            right = leaf_summary(leaf(right_word, frozenset(horizontal)))
            assert len(left) == 1 and len(right) == 1, "a state resolves to one monomial"
            (left_basis, left_exponent, left_circles) = left[0]
            (right_basis, right_exponent, right_circles) = right[0]
            assert left_exponent == right_exponent == 3 - 2 * count
            rows.append(
                (horizontal, left_basis, left_circles, right_basis, right_circles, 2 * count)
            )

    print()
    print("R3 leaf classification: basis word, circles, collisions")
    print(f"  {'horizontal at':<15}{'s1s2s1':<12}{'s2s1s2':<12}collisions")
    for horizontal, lb, lc, rb, rc, collisions in rows:
        position = ",".join(str(i + 1) for i in horizontal) or "none"
        left_name = ("d^%d " % lc if lc else "") + "".join(map(str, lb))
        right_name = ("d^%d " % rc if rc else "") + "".join(map(str, rb))
        print(f"  {position:<15}{left_name:<12}{right_name:<12}{collisions}")

    print()
    print("Stratum sums, and each stratum's difference")
    for count in range(4):
        left = stratum_sums(left_word, count)
        right = stratum_sums(right_word, count)
        print(f"  k={count}: left={sorted(left)}  right={sorted(right)}")
        delta = difference(left, right)
        unexpected = [word for word in delta if word not in ((1,), (2,))]
        assert not unexpected, f"stratum {count}: unexpected word {unexpected}"
        if delta:
            e1 = delta.get((1,), {})
            e2 = delta.get((2,), {})
            assert e1 == {m: -c for m, c in e2.items()}, (
                f"stratum {count}: difference is not a multiple of (e_1 - e_2)"
            )
            print(f"          difference = {sorted(e1.items())} (e_1 - e_2)")

    print("every stratum's difference is a multiple of (e_1 - e_2): True")


if __name__ == "__main__":
    main()
