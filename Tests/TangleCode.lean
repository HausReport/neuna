/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public meta import Neuna.Representations.TangleCodeIO

/-!
# Regressions for the tangle code

Parsing, canonical form, and the structural rejections of `docs/tangle-code-grammar.md`.
The four prime cases are the table in §3; the canonicalisation cases pair each with the
spelling it must normalise to.
-/

@[expose] public section

namespace Tests.TangleCode

open Neuna.Representations

/-! ## Shapes -/

#guard (parseTangleCode "[]").map printTangleCode = .ok "[]"
#guard (parseTangleCode "[[+]]").map printTangleCode = .ok "[[+]]"
#guard (parseTangleCode "[[-]]").map printTangleCode = .ok "[[-]]"
#guard (parseTangleCode "[[]]").map printTangleCode = .ok "[[]]"
#guard (parseTangleCode "[[ab]]").map printTangleCode = .ok "[[ab]]"

/-! ## The two realizable prime cases

The darts at the two ends of an open strand always point opposite ways, so only two of
the four prime combinations occur and the other two are rejected. -/

-- Plain arc with the flow.
#guard (parseTangleCode "[[ab]]").map printTangleCode = .ok "[[ab]]"

-- Plain arc against the flow.
#guard (parseTangleCode "[[a'b']]").map printTangleCode = .ok "[[a'b']]"

/-! ## Reversal of an open strand

Reading from the other end flips both primes and reverses the visits, which is why the
canonical start is the earlier end rather than a free choice.  Equal primes stay equal
under the flip. -/

#guard (parseTangleCode "[[ba]]").map printTangleCode = .ok "[[a'b']]"
#guard (parseTangleCode "[[bO1+U1+a]]").map printTangleCode = .ok "[[a'U1+O1+b']]"

/-! ## Closed strands -/

#guard (parseTangleCode "[[+O1+U1+]]").map printTangleCode = .ok "[[+O1+U1+]]"
#guard (parseTangleCode "[[-O1+U1+]]").map printTangleCode = .ok "[[-O1+U1+]]"

-- A closed strand with no marker has its direction unrecorded.
#guard (parseTangleCode "[[O1+U1+]]").map printTangleCode = .ok "[[O1+U1+]]"

-- A closed strand is canonicalised by rotation, never by reversal.
#guard (parseTangleCode "[[+U1+O1+]]").map printTangleCode = .ok "[[+O1+U1+]]"
#guard (parseTangleCode "[[-U1+O1+]]").map printTangleCode = .ok "[[-O1+U1+]]"

/-! ## Sorting -/

#guard (parseTangleCode "[[cd],[ab]]").map printTangleCode = .ok "[[ab],[cd]]"
#guard (parseTangleCode "[[+],[ab]]").map printTangleCode = .ok "[[ab],[+]]"
#guard (parseTangleCode "[[+],[O1+U1+]]").map printTangleCode = .ok "[[O1+U1+],[+]]"

#guard (parseTangleCode "[[cd],[ab],[+],[O1+U1+]]").map printTangleCode =
  .ok "[[ab],[cd],[O1+U1+],[+]]"

/-! ## Visits -/

#guard (parseTangleCode "[[aO1+U1+b]]").map printTangleCode = .ok "[[aO1+U1+b]]"

-- A crossing is over on one strand and under on the other.
#guard (parseTangleCode "[[aO1+U2-b],[cU1+O2-d]]").map printTangleCode =
  .ok "[[aO1+U2-b],[cU1+O2-d]]"
#guard (parseTangleCode "[[cU1+O2-d],[aO1+U2-b]]").map printTangleCode =
  .ok "[[aO1+U2-b],[cU1+O2-d]]"
#guard (parseTangleCode "[[aO1+U1+b],[cd]]").map printTangleCode = .ok "[[aO1+U1+b],[cd]]"

/-! ## Printing is idempotent -/

#guard (parseTangleCode "[[a'b']]").map printTangleCode = .ok "[[a'b']]"
#guard (parseTangleCode "[[ab],[cd]]").map printTangleCode = .ok "[[ab],[cd]]"

/-! ## The boundary index bridge

Labels run clockwise from `a`, indices counterclockwise, so for `m = 3` the six labels
sit at indices `a = 0`, `b = 5`, `c = 4`, `d = 3`, `e = 2`, `f = 1`. -/

#guard TangleCodeIO.boundaryIndex 3 ⟨'a', 0⟩ = 0
#guard TangleCodeIO.boundaryIndex 3 ⟨'b', 0⟩ = 5
#guard TangleCodeIO.boundaryIndex 3 ⟨'c', 0⟩ = 4
#guard TangleCodeIO.boundaryIndex 3 ⟨'d', 0⟩ = 3
#guard TangleCodeIO.boundaryIndex 3 ⟨'e', 0⟩ = 2
#guard TangleCodeIO.boundaryIndex 3 ⟨'f', 0⟩ = 1

/-! ## The label order is positional, not lexicographic -/

#guard TangleCodeIO.Label.position ⟨'a', 0⟩ = 0
#guard TangleCodeIO.Label.position ⟨'b', 0⟩ = 1
#guard TangleCodeIO.Label.position ⟨'z', 0⟩ = 25
#guard TangleCodeIO.Label.position ⟨'a', 1⟩ = 26

-- So `a1` is the 27th boundary label, and a two-ended tangle cannot use it.
#guard ((parseTangleCode "[[a1b]]").isOk) = false

/-! ## Structurally invalid codes -/

-- A boundary label used twice.
#guard ((parseTangleCode "[[ab],[ac]]").isOk) = false

-- A strand whose two ends are the same boundary vertex.
#guard ((parseTangleCode "[[aa]]").isOk) = false

-- The darts at the two ends would point the same way, which alternation forbids.
#guard ((parseTangleCode "[[a'b]]").isOk) = false
#guard ((parseTangleCode "[[ab']]").isOk) = false
#guard ((parseTangleCode "[[b'a]]").isOk) = false

-- Labels that are not the first ones in the label order.
#guard ((parseTangleCode "[[ac]]").isOk) = false

-- A crossing visited once.
#guard ((parseTangleCode "[[aO1+b],[cd]]").isOk) = false

-- Two over visits and no under visit.
#guard ((parseTangleCode "[[aO1+O1+b]]").isOk) = false

-- Inconsistent signs at one crossing.
#guard ((parseTangleCode "[[aO1+U1-b]]").isOk) = false

/-! ## Lexically invalid codes -/

-- Whitespace is not permitted.
#guard ((parseTangleCode "[[a b]]").isOk) = false
#guard ((parseTangleCode "[[ab], [cd]]").isOk) = false

-- Missing or extra brackets.
#guard ((parseTangleCode "[[ab").isOk) = false
#guard ((parseTangleCode "[[ab]]]").isOk) = false
#guard ((parseTangleCode "[[ab]]x").isOk) = false
#guard ((parseTangleCode "ab]]").isOk) = false

-- A visit after the closing end.
#guard ((parseTangleCode "[[abO1+],[cd]]").isOk) = false

-- Crossing labels are positive, with no leading zeros.
#guard ((parseTangleCode "[[aO0+U0+b]]").isOk) = false
#guard ((parseTangleCode "[[aO01+U01+b]]").isOk) = false

/-! ## A code derived from an example

Walking the strands of `R3aHigh` by `edge` then `opposite`, and reading the primes off
`incoming`, gives the code below.  The prose in `Examples/Tangles.lean` describes the
same three strands up to reversal and a cyclic shift of crossing labels.  The walk was
done by hand from the tables; it is not yet implemented in Lean. -/

#guard (parseTangleCode "[[a'O1+O2-d'],[bU1+O3+e],[c'U2-U3+f']]").map printTangleCode =
  .ok "[[a'O1+O2-d'],[bU1+O3+e],[c'U2-U3+f']]"

end Tests.TangleCode
