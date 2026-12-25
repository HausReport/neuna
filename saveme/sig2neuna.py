import regina

def to_neuna(sig: str) -> str:
    """Regina knot signature -> Neuna signed Gauss code (labels 1..n)."""
    L = regina.Link.fromKnotSig(sig)
    comps = []
    for c in range(L.countComponents()):
        start = L.component(c)
        if not start:                      # crossing-free circle
            comps.append("[]")
            continue
        enc, s = [], start
        while True:
            cr = s.crossing()
            enc.append(("O" if s.strand() == 1 else "U")
                       + str(cr.index() + 1)
                       + ("+" if cr.sign() > 0 else "-"))
            s = s.next()
            if s == start:
                break
        comps.append("[" + "".join(enc) + "]")
    return comps[0] if len(comps) == 1 else "[" + ",".join(comps) + "]"

def well_formed(code: str) -> bool:
    import re
    comps = re.findall(r"\[([^\]]*)\]", code)
    seen = {}
    for c in comps:
        for m in re.finditer(r"([OU])(\d+)([+-])", c):
            seen.setdefault(int(m.group(2)), []).append((m.group(1), m.group(3)))
    return all(len(v) == 2 and {v[0][0], v[1][0]} == {"O", "U"} and v[0][1] == v[1][1]
               for v in seen.values()) and sorted(seen) == list(range(1, len(seen) + 1))

if __name__ == "__main__":
    import csv, sys
    rows = [("4ah_1","eabcdbadcvbZa"),("5ah_1","fabcadebcedvf-p"),("5at_1","fabcdeabcdevf-p")]
    for name, sig in rows:
        code = to_neuna(sig)
        L = regina.Link.fromKnotSig(sig)
        print(name, code, well_formed(code), "writhe", L.writhe(), "jones", L.jones())
    # the signature does not distinguish a diagram from its mirror image
    L = regina.Link.fromKnotSig("fabcdeabcdevf-p"); N = regina.Link(L); N.reflect()
    print("mirror has same sig:", N.knotSig() == L.knotSig())
    # DT alone
    for dt in ["bcda","dceab","cdeab"]:
        K = regina.Link.fromDT(dt); print(dt, K.detail().splitlines()[2:5])
