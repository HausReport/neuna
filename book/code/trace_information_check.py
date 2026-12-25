"""Finite trace-information checks; no geometric move-invariance certificate.

P pairs opposite inherited arrows across the two source strands; R joins
incoming to incoming and outgoing to outgoing. Located joints are retained.
"""
from collections import defaultdict
from itertools import product, permutations
from math import sin, pi

MATCHINGS = ["af ed cb", "ab ef cd", "ad ef cb", "af eb cd", "ab ed cf"]
LEFT = [("a", [(1,"O"),(2,"U")], "d"),
        ("e", [(3,"U"),(1,"U")], "b"),
        ("c", [(2,"O"),(3,"O")], "f")]
RIGHT = [("a", [(2,"U"),(1,"O")], "d"),
         ("e", [(1,"U"),(3,"U")], "b"),
         ("c", [(3,"O"),(2,"O")], "f")]


def matching(text):
    return frozenset(frozenset(pair) for pair in text.split())


def trace(walks, state):
    adjacency = defaultdict(list)
    labels = set()
    def join(a, b, tag=None):
        adjacency[a].append((b, tag)); adjacency[b].append((a, tag))
    for start, visits, end in walks:
        for label, over in visits:
            labels.add(label)
        ends = [(label, over, direction) for label, over in visits
                for direction in ("in", "out")]
        if start is None:
            for a, b in zip(ends[1::2], ends[2::2] + ends[:1]):
                join(a, b)
        else:
            join(start, ends[0]) if ends else join(start, end)
            for a, b in zip(ends[1::2], ends[2::2]): join(a,b)
            if ends: join(ends[-1], end)
    for label in labels:
        oi, oo, ui, uo = [(label, o, d) for o,d in
                          (("O","in"),("O","out"),("U","in"),("U","out"))]
        if state[label] == "P":
            join(oi, uo); join(ui, oo)
        else:
            join(oi, ui, (label,"black")); join(oo, uo, (label,"white"))
    assert all(len(neighbors) == (1 if isinstance(node,str) else 2)
               for node,neighbors in adjacency.items())
    unseen = set(adjacency); components = []
    while unseen:
        todo=[next(iter(unseen))]; visited=set(); tags=[]
        while todo:
            node=todo.pop()
            if node in visited: continue
            visited.add(node)
            for other,tag in adjacency[node]:
                if tag is not None: tags.append(tag)
                todo.append(other)
        unseen -= visited
        # Every tagged edge was visited from both ends.
        holes=tuple(sorted(set(tags)))
        assert len(holes)*2 == len(tags)
        ends=frozenset(node for node in visited if isinstance(node,str))
        components.append((ends,holes))
    return components


def signature(components):
    return {" ".join(sorted(ends)): len(holes) for ends,holes in components if ends}


def closed_counts(components):
    assert all(not ends for ends,_ in components)
    counts=tuple(sorted(len(holes)//2 for _,holes in components))
    return len(counts), counts.count(0), sum(2*k for k in counts), counts


def alternating_cycles(first, second):
    adjacency=defaultdict(list)
    for pair in list(first)+list(second):
        a,b=tuple(pair);adjacency[a].append(b);adjacency[b].append(a)
    unseen=set(adjacency);count=0
    while unseen:
        todo=[next(iter(unseen))];seen=set()
        while todo:
            x=todo.pop()
            if x in seen: continue
            seen.add(x);todo.extend(adjacency[x])
        unseen-=seen;count+=1
    return count


def poly_add(*terms):
    result = defaultdict(int)
    for polynomial in terms:
        for degree, coefficient in polynomial.items():
            result[degree] += coefficient
    return {degree: coefficient for degree, coefficient in result.items() if coefficient}


def poly_shift(polynomial, degree, coefficient=1):
    return {power + degree: coefficient * value for power, value in polynomial.items()}


def delta_power(exponent):
    result = {0: 1}
    for _ in range(exponent):
        result = poly_add(poly_shift(result, 2, -1), poly_shift(result, -2, -1))
    return result


def normalized_fold(leaves):
    if len(leaves) == 1:
        return leaves[0]
    middle = len(leaves) // 2
    k, u = normalized_fold(leaves[:middle])
    j, v = normalized_fold(leaves[middle:])
    exponent = k - j
    assert abs(exponent) == 1  # Attained sibling pairs in these complete fixtures.
    sign = -1 if exponent % 2 else 1
    return min(k, j), poly_shift(
        poly_add(poly_shift(u, 1), poly_shift(v, -1)), 3 * exponent, sign)


def main():
    expected_left = ["af2 ed2 cb2", "ad2 ef0 cb2", "af2 eb2 cd0", "ab2 ef0 cd0",
                     "ab0 ed2 cf2", "ab0 ef0 cd2", "ab0 ef2 cd0", "ab0 ef0 cd0"]
    expected_right= ["ab2 ef2 cd2", "ad2 ef2 cb0", "af0 eb2 cd2", "af0 ed2 cb0",
                     "ab2 ed0 cf2", "af2 ed0 cb0", "af0 ed0 cb2", "af0 ed0 cb0"]
    for index, choices in enumerate(product("RP",repeat=3)):
        state=dict(enumerate(choices,start=1))
        sides=[trace(walks,state) for walks in (LEFT,RIGHT)]
        for actual,text in zip(sides,(expected_left[index],expected_right[index])):
            expected={" ".join(sorted(token[:2])):int(token[2:]) for token in text.split()}
            assert signature(actual)==expected, (choices,signature(actual),expected)
            circles=[holes for ends,holes in actual if not ends]
            assert len(circles)==(choices==("P","P","P"))
            assert sum(len(holes) for _,holes in actual)==2*choices.count("R")
        # Half-turn plus arrow reversal fixes crossing names and exchanges in/out.
        perm=dict(zip("abcdef","defabc"))
        transported={(frozenset(perm[x] for x in ends),
                      tuple(sorted((i,"white" if color=="black" else "black")
                                   for i,color in holes))) for ends,holes in sides[0]}
        assert transported == set(sides[1])
    matrix=[[alternating_cycles(matching(a),matching(b)) for b in MATCHINGS]
            for a in MATCHINGS]
    assert matrix==[[3,1,2,2,2],[1,3,2,2,2],[2,2,3,1,1],[2,2,1,3,1],[2,2,1,1,3]]
    all_four=[matching("ab cd"),matching("ac bd"),matching("ad bc")]
    for perm in (dict(zip("abcd",t)) for t in ("badc","cdab","dcba")):
        for pairs in all_four:
            assert frozenset(frozenset(perm[x] for x in pair) for pair in pairs)==pairs
    # Every two-incoming port pattern is preserved or complemented by these rotations.
    for incoming in (frozenset(p) for p in ("ab","ac","ad","bc","bd","cd")):
        for target in ("badc","cdab","dcba"):
            perm=dict(zip("abcd",target));out=frozenset(perm[x] for x in incoming)
            assert out in (incoming, frozenset("abcd")-incoming)
    trefoil=[(None,[(1,"O"),(2,"U"),(3,"O"),(1,"U"),(2,"O"),(3,"U")],None)]
    curled=[(None,[(i,"O"),(i,"U")],None) for i in (1,2,3)]
    for choices in product("PR",repeat=3):
        state=dict(enumerate(choices,start=1));k=choices.count("R")
        c,c0,q,_=closed_counts(trace(trefoil,state))
        d,d0,r,_=closed_counts(trace(curled,state))
        assert (c,c0,q)==([(2,2,0),(1,0,2),(2,0,4),(3,0,6)][k])
        assert (d,d0,r)==(6-k,6-2*k,2*k)
        assert 2**(c-c0)*3**q==2**(d-d0)*3**r==18**k
    r2 = [(None, [(1,"O"),(2,"O")], None),
          (None, [(1,"U"),(2,"U")], None)]
    r2_signs = {1: 1, 2: -1}
    for order, expected in (((2,1), [18,324,4,18]), ((1,2), [18,4,324,18])):
        values = []
        for address in product("AB", repeat=2):
            state = {label: ("P" if ((letter == "A") == (r2_signs[label] == 1))
                             else "R") for label, letter in zip(order, address)}
            count, _, q, _ = closed_counts(trace(r2, state))
            values.append(2**count * 3**q)
        assert values == expected
    # Check the pair-valued construction against the direct normalized state sum.
    for signs in product((1, -1), repeat=3):
        reference = None
        for order in permutations((1, 2, 3)):
            leaves = []; raw_terms = []
            q_extremes = []
            for address in product("AB", repeat=3):
                state = {label: ("P" if ((letter == "A") == (signs[label-1] == 1))
                                 else "R") for label, letter in zip(order, address)}
                count, _, q, _ = closed_counts(trace(trefoil, state))
                polynomial = delta_power(count - 1)
                leaves.append((q // 2, polynomial))
                raw_terms.append(poly_shift(polynomial, address.count("A")-address.count("B")))
                if len(set(address)) == 1:
                    q_extremes.append(q)
            q_a, q_b = q_extremes
            assert (q_a+q_b)//2 == 3 and (q_b-q_a)//2 == sum(signs)
            exponent = -sum(signs)
            normalized = poly_shift(poly_add(*raw_terms), 3*exponent,
                                    -1 if exponent % 2 else 1)
            assert normalized_fold(tuple(leaves)) == (0, normalized)
            if reference is None:
                reference = normalized
            assert normalized == reference
        if signs == (1, 1, 1):
            assert reference == {-4: 1, -12: 1, -16: -1}
        if signs == (-1, -1, -1):
            assert reference == {4: 1, 12: 1, 16: -1}
    # Corrected interior mutation: rotate AND reverse both internal strands.
    before=[("a",[(0,"O"),(0,"U")],"b"),("d",[],"c"),
            ("b",[(1,"O"),(1,"U"),(2,"O")],"d"),("c",[(2,"U")],"a")]
    after=[("a",[],"b"),("d",[(0,"U"),(0,"O")],"c"),*before[2:]]
    # Glue the four shared boundary labels by eliminating degree-two boundary nodes.
    # trace() permits open endpoints only, so combine the visits into their closed walk.
    first=[(None, before[0][1]+before[2][1]+before[1][1]+before[3][1],None)]
    second=[(None, after[0][1]+after[2][1]+after[1][1]+after[3][1],None)]
    assert closed_counts(trace(first,{0:"R",1:"R",2:"P"}))[3]==(0,2)
    assert closed_counts(trace(second,{0:"R",1:"R",2:"P"}))[3]==(1,1)
    assert abs(-2*sin(2*pi/5)+sin(pi/5))>1
    print('Eight cyclic R3 states, located-joint symmetry, closure matrix, four-port')
    print('mutation permutations, deleted-circle obstruction and pair redistribution passed.')
    print('Extreme-leaf writhe and normalized bracket folds passed for all eight')
    print('sign assignments and six crossing orders of the three-crossing fixture.')
    print('Closed R2 numerical values passed in both resolution orders.')


if __name__=='__main__': main()
