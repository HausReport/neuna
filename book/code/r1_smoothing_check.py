"""Exhaustive local check for the R1 curl smoothing theorem.

Ports are numbered 0,1,2,3 clockwise.  At an R1 curl the crossing v
carries a self-loop edge.  Its two ports are the *loop ports*; the
other two ports are *outward ports*.  The strand pairing at v is the
opposite-port pairing ``tau(i) = i + 2 (mod 4)``.

The script enumerates all four adjacent placements of the loop, both
choices of the inherited orientation, and both local smoothings.  It
checks that the smoothing which closes the loop is collision-free and
that the smoothing which traverses the loop has exactly two
orientation collisions.

Run with:

    python3 r1_smoothing_check.py
"""

from itertools import product


def opposite(i: int) -> int:
    return (i + 2) % 4


def loop_placements() -> list[frozenset[int]]:
    """The four adjacent pairs of ports, each a possible loop edge."""
    return [frozenset((i, (i + 1) % 4)) for i in range(4)]


def smoothings() -> dict[str, dict[int, int]]:
    """The two parity-reversing involutions on four ports."""
    return {
        "s_L": {0: 1, 1: 0, 2: 3, 3: 2},
        "s_U": {0: 3, 1: 2, 2: 1, 3: 0},
    }


def orientation(loop: frozenset[int], first: int) -> dict[int, int]:
    """Return the compatible orientation assignment with eps(0) = first.

    The constraints are eps(i+2) = -eps(i) for opposite ports and
    eps(l_0) = -eps(l_1) for the two loop ports.  A unique assignment
    exists for each choice of first; the brute-force search makes the
    consistency check explicit rather than implicit.
    """
    l0, l1 = sorted(loop)
    for bits in product((1, -1), repeat=4):
        eps = dict(enumerate(bits))
        if eps[0] != first:
            continue
        if any(eps[opposite(i)] != -eps[i] for i in range(4)):
            continue
        if eps[l1] != -eps[l0]:
            continue
        return eps
    raise AssertionError("inconsistent local orientation data")


def collisions(s: dict[int, int], eps: dict[int, int]) -> int:
    """Count orientation collisions at the two smoothing joints."""
    return sum(1 for i in range(4) if eps[i] == eps[s[i]]) // 2


def main() -> None:
    rows: list[tuple[str, int, str, int, str]] = []
    for loop in loop_placements():
        l0, l1 = sorted(loop)
        for first in (1, -1):
            eps = orientation(loop, first)
            for name, s in smoothings().items():
                kind = "closes loop" if s[l0] == l1 else "traverses loop"
                rows.append((str([l0, l1]), first, name, collisions(s, eps), kind))

    print(f"{'loop ports':>12} | {'eps(0)':>6} | {'smoothing':>9} | "
          f"{'collisions':>10} | result")
    print("-" * 72)
    for loop, first, name, c, kind in rows:
        print(f"{loop:>12} | {first:>6} | {name:>9} | {c:>10} | {kind}")

    checked = all(
        (c == 2 and kind == "traverses loop") or (c == 0 and kind == "closes loop")
        for _, _, _, c, kind in rows
    )
    print()
    print("pre-image is the collisional child in every case:", checked)
    assert checked


if __name__ == "__main__":
    main()
