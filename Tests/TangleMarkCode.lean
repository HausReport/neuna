/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Tangle
public import Neuna.IO.DiagramCatalog
public import Neuna.Representations.Trace.ToMark
public import Examples.Tangles
public meta import Neuna.FRED.Tangle
public meta import Neuna.IO.DiagramCatalog
public meta import Neuna.Representations.Trace.ToMark
public meta import Examples.Tangles

/-! Marked-code regressions for open strands with conflicting endpoint orientations.
The checks read the existing FRED traces and compare emitted words with component-search
boundary blocks. They neither rebuild strand connectivity nor recompute collisions.
Run from the repository root for the catalog-backed checks. -/

public section
namespace Tests.TangleMarkCode

open Neuna Neuna.Representations Neuna.FRED

/-- Every boundary label occurs once, and the emitted unordered endpoint pairs are exactly
the trace's boundary blocks, with one word per open component. Primes do not change identity. -/
def endpointsAgree {n m : Nat} {S : Tangle n m} (T : TangleTrace S) : Bool :=
  let code := T.toMarkCode T.overChoice
  let labels := code.flatMap fun
    | .arc a b _ => [a.label, b.label]
    | .closed _ _ => []
  let pairs : List (Finset Label) := code.filterMap fun
    | .arc a b _ => some {a.label, b.label}
    | .closed _ _ => none
  let expectedLabels := (List.finRange (2 * m)).map (labelOfIndex m)
  let expectedPairs := T.boundaryBlocks.image fun block => block.image (labelOfIndex m)
  decide (labels.Perm expectedLabels) && decide (pairs.toFinset = expectedPairs) &&
    decide (pairs.length = T.openComponentCount)

-- A complete one-crossing state has one black-collision arc and a distinct white-collision arc.
#guard decide Examples.Tangles.Crossing.smoothedB.Complete
#guard endpointsAgree Examples.Tangles.Crossing.smoothedB
#guard printMarkCode (Examples.Tangles.Crossing.smoothedB.toMarkCode
    Examples.Tangles.Crossing.overChoice) = "[[a●d'],[c'○b]]"
#guard (Examples.Tangles.Crossing.smoothedB.toMarkCode
    Examples.Tangles.Crossing.overChoice).map MarkWord.holes = [[.black], [.white]]

/-- Root and intermediate words for the left catalog tangle under schedule [0,2,1].
These pin encounters, signs, physical collision colours, endpoint primes and entering-first
order. -/
def leftGoldens : List (String × String) :=
  [("", "[[aO1+U2+d],[eU3-U1+b],[cO2+O3-f]]"),
   ("A", "[[a●U3-e'],[d'U2+○b],[cO2+O3-f]]"),
   ("AA", "[[a●O2+c'],[ef],[d'U2+○b]]")]

/-- Build each requested catalog tree once, then check every node's coverage and boundary pairs.
The left tree's fixed intermediate codes are checked only under their designated schedule. -/
def checkCatalog (name : String) : IO Unit := do
  match ← Neuna.IO.DiagramCatalog.loadTangle name with
  | .error error => throw (IO.userError s!"{name}: {error}")
  | .ok ⟨n, m, source⟩ =>
    unless n == 3 && m == 3 do
      throw (IO.userError s!"{name}: expected 3 crossings and 3 boundary arcs, got {n}, {m}")
    for schedule in [[0, 2, 1], [0, 1, 2]] do
      let tree := FRED (TangleTrace.root source) schedule
      let nodes := tree.fold (fun nd => [nd]) (fun nd left right => nd :: (left ++ right))
      unless nodes.length == 15 do
        throw (IO.userError s!"{name}: expected 15 tree nodes, got {nodes.length}")
      for nd in nodes do
        unless endpointsAgree nd.trace do
          throw (IO.userError (s!"{name}, schedule {reprStr schedule}, node {nd.address.path}: " ++
            s!"endpoint coverage or pairing mismatch in " ++
            printMarkCode (nd.trace.toMarkCode nd.trace.overChoice)))
      if name == "omega_3a_left" && schedule == [0, 2, 1] then
        for (address, expected) in leftGoldens do
          let some nd := nodes.find? (fun nd => nd.address.path == address) |
            throw (IO.userError s!"missing left-tangle node {address}")
          let actual := printMarkCode (nd.trace.toMarkCode nd.trace.overChoice)
          unless actual == expected do
            throw (IO.userError s!"left-tangle node {address}: got {actual}; expected {expected}")

#eval checkCatalog "omega_3a_left"
#eval checkCatalog "omega_3a_right"

end Tests.TangleMarkCode
