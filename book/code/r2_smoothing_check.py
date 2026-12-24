"""Check R2 collisions AND boundary connectivity in a geometric braid frame.

Local ports run clockwise NW=0, NE=1, SE=2, SW=3.  This is a frame
for this standalone calculation, not an adapter for Lean/Python port zero.
I pairs the left and right vertical ends; E pairs the upper and lower ends.
Source strands use opposite ports.  Original edges join the two levels.
All four source strand orientations are checked.  Over/under is irrelevant
to both traversals; the geometric source is an R2 pair when the same physical
strand is over at both crossings.
"""

from itertools import product

PAIRINGS = {"I": (3, 2, 1, 0), "E": (1, 0, 3, 2)}
# First crossing 0..3; second crossing 4..7; boundary a,b,c,d = 8..11.
EDGES = ((8, 0), (9, 1), (2, 5), (3, 4), (6, 10), (7, 11))
EXPECTED = {
    "II": (frozenset({(8, 11), (9, 10)}), 0),
    "IE": (frozenset({(8, 9), (10, 11)}), 0),
    "EI": (frozenset({(8, 9), (10, 11)}), 0),
    "EE": (frozenset({(8, 9), (10, 11)}), 1),
}


def components(state: str) -> tuple[frozenset[tuple[int, int]], int]:
    """Trace edges and joints, keeping every closed component."""
    adjacency: dict[int, list[int]] = {i: [] for i in range(12)}
    edges = list(EDGES)
    for level, choice in enumerate(state):
        pairing = PAIRINGS[choice]
        edges.extend((4 * level + a, 4 * level + b)
                     for a, b in enumerate(pairing) if a < b)
    for a, b in edges:
        adjacency[a].append(b)
        adjacency[b].append(a)
    assert all(len(adjacency[i]) == (2 if i < 8 else 1) for i in adjacency)
    unseen = set(adjacency)
    pairs, circles = set(), 0
    while unseen:
        todo, visited = [min(unseen)], set()
        while todo:
            current = todo.pop()
            if current in visited:
                continue
            visited.add(current)
            todo.extend(adjacency[current])
        unseen -= visited
        boundary = tuple(sorted(i for i in visited if i >= 8))
        if boundary:
            assert len(boundary) == 2
            pairs.add(boundary)
        else:
            circles += 1
    return frozenset(pairs), circles


def orientations(reverse_left: bool, reverse_right: bool) -> list[int]:
    """Incoming +1, outgoing -1, for the two complete source strands."""
    eps = [1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1]
    for reverse, strand in ((reverse_left, (8, 0, 2, 5, 7, 11)),
                            (reverse_right, (9, 1, 3, 4, 6, 10))):
        if reverse:
            for dart in strand:
                eps[dart] *= -1
    assert all(eps[a] == -eps[b] for a, b in EDGES)
    assert all(eps[4 * v + i] == -eps[4 * v + (i + 2) % 4]
               for v in range(2) for i in range(4))
    return eps


def collision_count(state: str, eps: list[int]) -> int:
    """Count unordered equal-orientation joints once."""
    return sum(eps[4 * v + a] == eps[4 * v + b]
               for v, choice in enumerate(state)
               for a, b in enumerate(PAIRINGS[choice]) if a < b)


def main() -> None:
    for state in EXPECTED:
        assert components(state) == EXPECTED[state], state
    for left, right in product((False, True), repeat=2):
        eps = orientations(left, right)
        parallel = left == right
        totals = {state: collision_count(state, eps) for state in EXPECTED}
        assert list(totals.values()) == ([0, 2, 2, 4] if parallel else [4, 2, 2, 0])
        compatible = "II" if parallel else "EE"
        assert [s for s, count in totals.items() if count == 0] == [compatible]
        # Located joints have one black hole and one white hole per incompatible crossing.
        for state in EXPECTED:
            holes = [eps[4 * v + a]
                     for v, choice in enumerate(state)
                     for a, b in enumerate(PAIRINGS[choice])
                     if a < b and eps[4 * v + a] == eps[4 * v + b]]
            assert holes.count(1) == holes.count(-1)
        print(("parallel" if parallel else "antiparallel"),
              f"(reverse left={left}, right={right}):", totals)
    print("All connectivity, retained-circle and collision checks passed.")


if __name__ == "__main__":
    main()
