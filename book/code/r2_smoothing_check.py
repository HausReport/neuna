"""Exhaustive local check for the R2 identity-leaf theorem.

At a crossing, the two parity-reversing smoothings are ``s_L`` and
``s_U``.  Exactly one of them preserves traversal: it pairs ports with
opposite inherited orientation and therefore creates no collision.  The
other reverses traversal and creates two collisions.  Call them ``P`` and
``R``.

An R2 smoothing tree smooths two crossings, so its four leaves are
``(P,P)``, ``(P,R)``, ``(R,P)`` and ``(R,R)``.  The script checks that
the collision counts are ``0, 2, 2, 4`` and that ``(P,P)`` is the unique
collision-free leaf, for both local orientation patterns and for both
assignments of those patterns to the two crossings.

Run with:

    python3 r2_smoothing_check.py
"""

from itertools import product


def opposite(i: int) -> int:
    return (i + 2) % 4


def smoothings() -> dict[str, dict[int, int]]:
    """The two parity-reversing involutions on four ports."""
    return {
        "s_L": {0: 1, 1: 0, 2: 3, 3: 2},
        "s_U": {0: 3, 1: 2, 2: 1, 3: 0},
    }


def orientation(pattern: str) -> dict[int, int]:
    """Return a compatible local orientation assignment.

    Opposite ports have opposite signs.  The two patterns are the two
    distinct ways to orient a crossing, up to relabelling.
    """
    if pattern == "parallel":
        eps = {0: 1, 1: -1, 2: -1, 3: 1}
    elif pattern == "antiparallel":
        eps = {0: 1, 1: 1, 2: -1, 3: -1}
    else:
        raise ValueError(f"unknown orientation pattern: {pattern}")
    assert all(eps[opposite(i)] == -eps[i] for i in range(4))
    return eps


def collisions(s: dict[int, int], eps: dict[int, int]) -> int:
    """Count orientation collisions at the two smoothing joints."""
    return sum(1 for i in range(4) if eps[i] == eps[s[i]]) // 2


def classify(eps: dict[int, int]) -> dict[str, tuple[dict[int, int], int]]:
    """Label the two local smoothings P (preserving) and R (reversing)."""
    labelled = {name: (s, collisions(s, eps)) for name, s in smoothings().items()}
    preserving = [name for name, (_, c) in labelled.items() if c == 0]
    reversing = [name for name, (_, c) in labelled.items() if c == 2]
    assert len(preserving) == 1 and len(reversing) == 1
    p_name, r_name = preserving[0], reversing[0]
    return {
        "P": labelled[p_name],
        "R": labelled[r_name],
    }


def main() -> None:
    print("Local crossing data")
    print(f"{'pattern':>13} | {'P':>7} | {'R':>7}")
    print("-" * 34)
    local: dict[str, dict[str, tuple[dict[int, int], int]]] = {}
    for pattern in ("parallel", "antiparallel"):
        local[pattern] = classify(orientation(pattern))
        _, p_c = local[pattern]["P"]
        _, r_c = local[pattern]["R"]
        print(f"{pattern:>13} | {'P':>4} ({p_c}) | {'R':>4} ({r_c})")

    print()
    print("R2 leaves, for the two local patterns")
    print(f"{'pattern pair':>25} | {'leaf':>6} | {'collisions':>10}")
    print("-" * 52)
    all_ok = True
    for left, right in product(("parallel", "antiparallel"), repeat=2):
        totals = {}
        for choice in product(("P", "R"), repeat=2):
            c = local[left][choice[0]][1] + local[right][choice[1]][1]
            totals[choice] = c
            print(f"{left + ' / ' + right:>25} | {''.join(choice):>6} | {c:>10}")
        zero_leaves = [leaf for leaf, c in totals.items() if c == 0]
        ok = zero_leaves == [("P", "P")] and sorted(totals.values()) == [0, 2, 2, 4]
        all_ok = all_ok and ok
        print()

    print("identity leaf is the unique collision-free leaf:", all_ok)
    print("collision pattern (sorted):", [0, 2, 2, 4])
    assert all_ok


if __name__ == "__main__":
    main()
