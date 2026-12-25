"""Trace codes for the two smoothing trees of the braid-like R3 move.

Boundary pseudo-vertices
------------------------
Place them at angle 240 - 60 i for i = 1..6:

    a = 180, b = 120, c = 60, d = 0, e = -60, f = -120

clockwise from a.  On three strands the upper positions 1,2,3 are a,b,c and the
lower positions 1,2,3 are f,e,d.  The reversal on the lower edge is a
consequence of the formula, not a separate convention.

Ports and joints
----------------
A crossing at positions (i,j) has four ports, written ni, sj, nj, si for the
upper ports at the two positions and the lower ports at the two positions:
port `n0` is the upper port at the left position of the crossing, `n1` the
upper port at the right one, `s0`/`s1` the corresponding lower ports.

Both strands point downward, so both upper ports carry one inherited
orientation and both lower ports the other.  The two smoothings and their
joints are therefore:

    I (through):   joints n0-s0 and n1-s1     both collision-free
    E (cup-cap): joints n0-n1 and s0-s1     both collisions

I and E name geometric tiles in this fixed diagnostic frame. They are not
additional A/B smoothing instructions. An adapter to signed A/B labels must
account for the crossing convention and local port frame.

Collision counting for a fixed geometric pairing uses co-orientation.
Its conversion to an A/B instruction is a separate convention.

A trace is a bracketed, comma-separated list of words, in the same envelope as
the tangle code.  A word runs from one boundary pseudo-vertex to another and
records, in order, the joints along that arc.  A joint is written k:PS where k
is the crossing and PS the pair of ports joined, marked * when the joint is a
collision.  Tokens inside a word are space-separated.

Run with Python 3.9 or later:
    python3 r3_trace_codes.py
"""

from collections import defaultdict
from itertools import combinations

UPPER = "abc"
LOWER = "fed"          # lower positions 1,2,3, from the 240 - 60i formula
CROSSING = "*"


def angle(label):
    """Return the canonical angle of a boundary pseudo-vertex."""
    for i, name in enumerate("abcdef", start=1):
        if name == label:
            return 240 - 60 * i
    raise KeyError(label)


def build(word, states):
    """Return (edges, legend) for a tangle whose crossings are resolved by states.

    states[level] is 'I', 'E', or None for a crossing that is still a crossing.
    An edge tag is (crossing, port pair, is_collision) or None.
    """
    levels = [(w - 1, w) for w in word]
    edges, legend = [], {}
    for q in range(3):
        edges.append((("boundary", UPPER[q]), ("n", 0, q), None))
        edges.append((("s", len(levels) - 1, q), ("boundary", LOWER[q]), None))
    for level, (p, p1) in enumerate(levels):
        k = level + 1
        for q in range(3):                      # strands not meeting this crossing
            if q not in (p, p1):
                edges.append((("n", level, q), ("s", level, q), None))
        state = states[level]
        if state is None:                       # untouched: the strands swap
            edges.append((("n", level, p), ("s", level, p1), None))
            edges.append((("n", level, p1), ("s", level, p), None))
        elif state == "I":                      # n0-s0 and n1-s1
            for q, side in ((p, 0), (p1, 1)):
                pair = f"n{side}s{side}"
                edges.append((("n", level, q), ("s", level, q), (k, pair, False)))
            legend[k] = ("I", ["n0s0", "n1s1"])
        elif state == "E":                      # n0-n1 and s0-s1, both collisions
            edges.append((("n", level, p), ("n", level, p1), (k, "n0n1", True)))
            edges.append((("s", level, p), ("s", level, p1), (k, "s0s1", True)))
            legend[k] = ("E", ["n0n1", "s0s1"])
        else:
            raise ValueError(f"Expected geometric tile I, E or None, got {state!r}")
    for level in range(len(levels) - 1):
        for q in range(3):
            edges.append((("s", level, q), ("n", level + 1, q), None))
    return edges, legend


def trace(word, states):
    """Walk the 1-manifold and return (start, [tags], end) per arc."""
    edges, legend = build(word, states)
    adj = defaultdict(list)
    for i, (a_node, b_node, tag) in enumerate(edges):
        adj[a_node].append((i, b_node, tag))
        adj[b_node].append((i, a_node, tag))
    for node, inc in adj.items():
        want = 1 if node[0] == "boundary" else 2
        assert len(inc) == want, (node, len(inc))
    used, arcs = set(), []

    def walk(cur, prev, acc):
        while True:
            step = [(i, o, t) for (i, o, t) in adj[cur] if i != prev]
            if not step:
                return acc, cur
            i, o, t = step[0]
            if i in used:
                return acc, cur
            used.add(i)
            if t:
                acc.append(t)
            cur, prev = o, i
            if cur[0] == "boundary":
                return acc, cur

    for label in "abcdef":
        node = ("boundary", label)
        if node not in adj or adj[node][0][0] in used:
            continue
        i, o, t = adj[node][0]
        used.add(i)
        tags, far = walk(o, i, [t] if t else [])
        arcs.append((label, tags, far[1]))
    while len(used) < len(edges):
        for i, (a_node, b_node, tag) in enumerate(edges):
            if i not in used:
                used.add(i)
                tags, _ = walk(b_node, i, [tag] if tag else [])
                arcs.append(("(circle)", tags, None))
                break
    return arcs, legend


def render(arcs):
    """One bracketed code, in the envelope the tangle code uses.

    A word is bracketed; its tokens are space-separated, because a boundary label
    takes a digit suffix and `a` next to `1:n0s0` would read as the label `a1`.  A
    closed word carries no marker: the bracket already says it has no ends, and a
    trace has no sense to write, so it is a bare word just like `[]` in a tangle
    code.
    """
    words = []
    for start, tags, end in arcs:
        parts = [f"{CROSSING if collision else ''}{k}:{pair}"
                 for (k, pair, collision) in tags]
        if end is None:
            words.append("[" + " ".join(parts) + "]")
        else:
            words.append("[" + " ".join([start] + parts + [end]) + "]")
    return "[" + ",".join(sorted(words)) + "]"


def leaves():
    for count in range(4):
        for cups in combinations(range(3), count):
            yield tuple("E" if level in cups else "I" for level in range(3))


def main():
    for name, word in (("sigma1 sigma2 sigma1", (1, 2, 1)),
                       ("sigma2 sigma1 sigma2", (2, 1, 2))):
        print("=" * 78)
        print(name)
        print("=" * 78)
        for states in leaves():
            arcs, legend = trace(word, states)
            collisions = sum(1 for (_, tags, _) in arcs for t in tags if t[2])
            carrying = sum(1 for (_, tags, _) in arcs if any(t[2] for t in tags))
            circles = sum(1 for (start, _, _) in arcs if start == "(circle)")
            print(f"  {''.join(states)}   arcs={len(arcs) - circles} circles={circles} "
                  f"collisions={collisions} collision-bearing arcs={carrying}")
            print(f"      {render(arcs)}")
        print(f"  legend: {legend}")
        print()
    print("boundary angles:", {lab: angle(lab) for lab in "abcdef"})


if __name__ == "__main__":
    main()
