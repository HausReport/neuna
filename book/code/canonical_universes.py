"""Enumerate connected four-valent sphere maps by canonical augmentation.

Darts are 0,...,4*n-1. The edge involution is stored as a tuple;
rotation is implicit. Isomorphisms preserve cyclic order. No strand
orientations, exterior face, nesting data or free circles are specified.

Run with Python 3.9 or later:
    python canonical_universes.py 7 --check
"""

from argparse import ArgumentParser
from itertools import combinations
from math import factorial
from time import perf_counter


def rot(d, k=1):
    """Rotate dart d by k ports without changing its vertex."""
    return 4 * (d // 4) + (d + k) % 4


def rooted_labeling(a, root):
    """Return the rooted code and the new-to-old dart labeling.

    The first dart discovered at each vertex receives port zero.
    Label the other ports in cyclic order. Scan the discovered darts
    in order, following edges to discover further vertices.
    """
    new = [-1] * len(a)       # old dart -> new dart
    old = []                  # new dart -> old dart

    def discover(d):
        for k in range(4):
            e = rot(d, k)
            new[e] = len(old)
            old.append(e)

    discover(root)
    i = 0
    while i < len(old):
        e = a[old[i]]
        if new[e] < 0:
            discover(e)
        i += 1
    if len(old) != len(a):
        raise ValueError("rooted labeling requires a connected map")
    return tuple(new[a[d]] for d in old), tuple(old)


def code(a, root):
    """Complete invariant of a map with a distinguished dart."""
    return rooted_labeling(a, root)[0]


def canonical(a):
    """Complete invariant of the unrooted, rotation-preserving map."""
    return min(code(a, d) for d in range(len(a)))


def automorphisms(a):
    """List the dart permutations preserving rotation and edge pairing.

    Two roots have equal codes exactly when an automorphism carries
    one to the other. Fix a minimizing root and match its labeling
    with the labelings of all other minimizing roots.
    """
    labelings = [rooted_labeling(a, d) for d in range(len(a))]
    least = min(t for t, _ in labelings)
    orders = [order for t, order in labelings if t == least]
    base = orders[0]
    for order in orders:
        g = [0] * len(a)
        for d, e in zip(base, order):
            g[d] = e
        yield tuple(g)


def faces(a):
    """Face cycles of phi = sigma composed with alpha."""
    seen = set()
    for d in range(len(a)):
        if d not in seen:
            f = []
            while d not in seen:
                seen.add(d)
                f.append(d)
                d = rot(a[d])
            yield f


def join(a, pairs):
    """Append a vertex and replace the specified edge pairings."""
    b = list(a) + [-1] * 4
    for x, y in pairs:
        b[x], b[y] = y, x
    return tuple(b)


def monogon(a, p):
    """Subdivide the edge of p and insert a loop on one side.

    The new vertex has darts c,...,c+3. Its loop occupies ports
    2 and 3; its remaining darts attach to the original edge ends.
    Choosing the edge partner of p specifies the other side.
    """
    c = len(a)
    return join(a, ((p, c), (a[p], c+1), (c+2, c+3)))


def cofacial(a, p, q):
    """Insert a vertex between two distinct edges of one face.

    Preconditions: p and q are distinct darts of a common face,
    and a[p] != q. Exchanging p and q rotates the new vertex by
    two ports, so the insertion site is an unordered dart pair.
    """
    c = len(a)
    return join(a, ((a[p], c), (p, c+1), (a[q], c+2), (q, c+3)))


def extensions(a):
    """Generate one candidate per automorphism orbit of insertion sites."""
    auts = list(automorphisms(a))

    # A monogon site is a dart (an edge with a specified side).
    seen = set()
    for p in range(len(a)):
        if p not in seen:
            seen.update(g[p] for g in auts)
            yield monogon(a, p)

    # A cofacial site is an unordered pair of distinct edge incidences.
    seen = set()
    for f in faces(a):
        for p, q in combinations(f, 2):
            site = frozenset((p, q))
            if a[p] != q and site not in seen:
                seen.update(frozenset((g[p], g[q])) for g in auts)
                yield cofacial(a, p, q)


def is_monogon_move(a, m):
    """Does m mark a loop removable by the inverse monogon move?"""
    return a[rot(m, 2)] == rot(m, 3)


def is_cofacial_move(a, m):
    """Does smoothing at m leave a connected map?

    Pair ports (0,1) and (2,3), relative to m, and splice their
    external edge partners. The two opposite markings m and
    rot(m,2) specify the same smoothing. Adjacent pairings are
    planar resolutions, not opposite-dart strand continuations.
    """
    v = m // 4
    if any(a[d] // 4 == v for d in range(4*v, 4*v+4)):
        return False          # only handle loopless vertices here
    b = list(a)
    for x, y in ((m, rot(m)), (rot(m, 2), rot(m, 3))):
        s, t = a[x], a[y]
        b[s], b[t] = t, s

    # Test connectivity of the remaining vertices, ignoring v.
    start = 1 if v == 0 else 0
    seen, stack = {start}, [start]
    while stack:
        u = stack.pop()
        for d in range(4*u, 4*u+4):
            w = b[d] // 4
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(a) // 4 - 1


def accept(c):
    """Return the canonical child only for a preferred reverse move.

    Give monogon reductions priority. Within the chosen move type,
    the smallest rooted code selects an automorphism orbit of marked
    reductions. The newest vertex must admit a marking in that orbit.
    """
    new = len(c) - 4
    if is_monogon_move(c, new):
        moves = [m for m in range(len(c)) if is_monogon_move(c, m)]
        mine = (new,)
    else:
        # Cofacial extensions lose to any available monogon reduction.
        if any(is_monogon_move(c, m) for m in range(len(c))):
            return None
        moves = [m for m in range(len(c)) if is_cofacial_move(c, m)]
        mine = (new, new+2)

    target = min(code(c, m) for m in mine)
    for m in moves:
        if code(c, m) < target:
            return None
    return canonical(c)


def children(a):
    """Canonical children, with a conservative per-parent deduplication.

    The set is local to this parent, not shared across the generation.
    Sorting makes the traversal order explicit and reproducible.
    """
    out = set()
    for c in extensions(a):
        k = accept(c)
        if k is not None:
            out.add(k)
    return sorted(out)


# Unique one-vertex sphere map, up to map isomorphism.
FIGURE_EIGHT = (3, 2, 1, 0)


def universes(n):
    """Depth-first enumeration at fixed order; not direct unranking."""
    if n < 1:
        raise ValueError("n must be positive")

    def visit(a):
        if len(a) == 4*n:
            yield a
        else:
            for b in children(a):
                yield from visit(b)

    yield from visit(canonical(FIGURE_EIGHT))


def tutte(n):
    """Classical count of rooted connected four-valent sphere maps."""
    return 2 * 3**n * factorial(2*n) // (factorial(n) * factorial(n+2))


def validate(a):
    """Check fixed-point-free involution, connectivity and genus zero."""
    n = len(a) // 4
    assert n > 0 and len(a) == 4*n
    assert all(0 <= d < len(a) for d in a)
    assert all(a[d] != d and a[a[d]] == d for d in range(len(a)))
    code(a, 0)                # raises if disconnected
    assert sum(1 for _ in faces(a)) == n + 2


def report(max_n, check=False):
    """Enumerate levels and compare rooted totals with Tutte's formula.

    The lists and global uniqueness test belong to the validation
    driver, not to the depth-first generator universes().
    """
    level = [canonical(FIGURE_EIGHT)]
    start = perf_counter()
    for n in range(1, max_n+1):
        if n > 1:
            level = [b for a in level for b in children(a)]
        rooted = sum(len({code(a, d) for d in range(4*n)}) for a in level)
        assert rooted == tutte(n), (n, rooted, tutte(n))
        if check:
            # Canonical tuple equality tests map isomorphism.
            assert len(level) == len(set(level)), (n, "duplicate")
            for a in level:
                validate(a)
                assert a == canonical(a)
        print(f"n={n}: {len(level)} unrooted, {rooted} rooted, "
              f"{perf_counter()-start:.2f}s", flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?', default=6)
    parser.add_argument('--check', action='store_true',
                        help='also check validity, canonicality, uniqueness')
    args = parser.parse_args()
    if args.n < 1:
        parser.error('n must be positive')
    report(args.n, args.check)
