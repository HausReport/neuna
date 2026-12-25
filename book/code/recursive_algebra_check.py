"""Finite checks for the book's recursive algebra examples, not move invariance."""
from itertools import product


def star(x: int, y: int) -> int:
    return (2 * x + y) % 5


def left_div(x: int, z: int) -> int:
    return (z - 2 * x) % 5


def right_div(z: int, y: int) -> int:
    return 3 * (z - y) % 5


def fold(leaves: tuple[int, ...], alpha: int, beta: int, constant: int) -> int:
    if len(leaves) == 1:
        return leaves[0]
    middle = len(leaves) // 2
    return (alpha * fold(leaves[:middle], alpha, beta, constant)
            + beta * fold(leaves[middle:], alpha, beta, constant) + constant) % 5


def affine_sum(leaves: tuple[int, ...], height: int,
               alpha: int, beta: int, constant: int) -> int:
    total = sum(pow(alpha, height - index.bit_count(), 5)
                * pow(beta, index.bit_count(), 5) * value
                for index, value in enumerate(leaves))
    return (total + sum(pow(alpha + beta, depth, 5) * constant
                        for depth in range(height))) % 5


def main() -> None:
    values = range(5)
    table = [[star(x, y) for y in values] for x in values]
    assert table == [[0, 1, 2, 3, 4], [2, 3, 4, 0, 1], [4, 0, 1, 2, 3],
                     [1, 2, 3, 4, 0], [3, 4, 0, 1, 2]]
    for x, y in product(values, repeat=2):
        z = star(x, y)
        assert left_div(x, z) == y and right_div(z, y) == x
    for a, b, c, d in product(values, repeat=4):
        assert star(star(a, b), star(c, d)) == star(star(a, c), star(b, d))
        root = star(star(a, b), star(c, d))
        assert right_div(right_div(root, star(c, d)), b) == a
        assert right_div(left_div(star(a, b), root), d) == c
    assert star(1, 2) != star(2, 1)
    assert star(star(1, 1), 1) != star(1, star(1, 1))
    assert all(star(0, x) == x for x in values)
    assert not any(all(star(x, r) == x for x in values) for r in values)
    assert star(1, 3) == star(2, 1) == 0
    # Exhaustive height-two leaves, every automorphism pair, every affine constant.
    for alpha, beta, constant in product(range(1, 5), range(1, 5), values):
        for height in range(3):
            for leaves in product(values, repeat=2 ** height):
                assert fold(leaves, alpha, beta, constant) == affine_sum(
                    leaves, height, alpha, beta, constant)
    # Deeper trees with independently varied leaf values, including nonzero constants.
    for height in range(3, 7):
        leaves = tuple((index * index + 3 * index + height) % 5
                       for index in range(2 ** height))
        for alpha, beta, constant in product(range(1, 5), range(1, 5), values):
            assert fold(leaves, alpha, beta, constant) == affine_sum(
                leaves, height, alpha, beta, constant)
    print('Mod-five table, divisions, mediality, R1 equations, and affine folds passed.')


if __name__ == '__main__':
    main()