/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna
public import Neuna.FRED.Visitors.Print
public import Neuna.IO.DiagramCatalog
meta import Neuna
meta import Neuna.FRED.Visitors.Print
meta import Neuna.IO.DiagramCatalog
public import Neuna.FRED.Link
public import Neuna.FRED.Tangle
public import Neuna.FRED.Visitors.Basic
public import Neuna.FRED
public import Neuna.Representations.Trace.ToGauss
public import Neuna.Representations.Trace.ToMark

/-!
# FRED demo: build one smoothing tree, then read it

Run from the repository root:

    lake env lean --run CLI/FREDDemo.lean
    lake env lean --run CLI/FREDDemo.lean omega_1a_left omega_1a_right

Every name is an entry of the library's tangle catalog; no path, section or field is named here.
Each line is one node of that tangle's smoothing tree: its address in the tree, the crossings it has
already resolved (`-` unsmoothed, `A`/`B` the weight `A` or `B` of that crossing, which is not the
same joint at every crossing), then the strand, graph and collision counts and the signed
free-circle counts of that partial trace. A second block reports each free circle's individual turn
signs, in the existing walk's traversal order, with zero-based crossing indices and a per-circle
collision count. No turn signs are summed and no sense is recomputed. Source circles without darts
have an empty turn list.

The tree is built here with an explicit crossing priority, which only fixes the order the addresses
are read in; the library's one-call reports are `Neuna.FRED.Visitors.reportTangle` and
`reportTangleCodes`. `Neuna.IO.DiagramCatalog.loadTangle` reads and disk-checks the entry. This file
loads, prints, and picks an exit code — that is all a client should have to do.
-/

public section

open Neuna Neuna.Representations Neuna.FRED Neuna.FRED.Visitors

/-- The entries reported when the program is given no names. -/
def defaultNames : List String := ["omega_3a_left", "omega_3a_right"]

/-- The crossing priority the demo builds its tree with: crossing `0` first, then `2`, then `1`,
then the least unsmoothed crossing. The tree is the same set of nodes for any priority, so this only
fixes the order the addresses are read in. -/
def crossingOrder : List Nat := [0, 2, 1]

/-- Report each free circle without changing its walk, arrows or sense. The existing walk takes
one step per joint; two joints at the same crossing remain two separate entries. -/
def freeCircleTurnDiagnostic {n m : Nat} {S : Tangle n m}
    (nd : SmoothingNode (TangleTrace S) Obs) : String :=
  let T := nd.trace
  let choices := (choiceString T.overChoice T.choice).toList.zipIdx |>.map
    (fun (choice, index) => s!"{index}:{choice}")
  let heading := s!"{label nd.address} choices=[{String.intercalate ", " choices}]"
  let representatives := (tangleFreeCircleComponents T).image TangleTrace.componentStart
  let starts := (TangleTrace.dartsOf n).filter fun d => decide (some d ∈ representatives)
  let created := starts.zipIdx |>.map fun (start, index) =>
    let visits := T.orbitVisits start (4 * n) start
    let turns := visits.map fun d =>
      (d.1.val, TangleTrace.turnSign (fun e => S.incoming (.inl e)) T.localPairing d)
    s!"{heading} circle={index} start=({start.1.val},{start.2.val}) " ++
      s!"turns={reprStr turns} collisions={(T.walkWord visits).length}"
  let original := (List.finRange S.freeCircles).map fun i =>
    s!"{heading} source-circle={i.val} turns=[] " ++
      s!"collisions={(S.circles.get i).sense.collisionCount}"
  let rows := created ++ original
  if rows.isEmpty then s!"{heading} free-circles=0"
  else String.intercalate ("\n" ++ indent nd.address.row) rows

/-- Report one catalog tangle: its smoothing tree's observations, then its free circles' turns. -/
def reportTangleTurns (name : String) : IO UInt32 := do
  match ← Neuna.IO.DiagramCatalog.loadTangle name with
  | .ok ⟨n, _, source⟩ =>
    let overChoice : Fin n → Bool := Tangle.importedOverChoice
    let t := FRED (TangleTrace.root source overChoice) crossingOrder
    let observations := FRED.visitNodes
      (fun nd => observationLine nd.address
        (choiceString nd.trace.overChoice nd.trace.choice)
        nd.statistics) t
    IO.println s!"== {name} =="
    IO.print (renderFrom 0 observations)
    IO.println "-- Free-circle turns (zero-based crossing indices) --"
    IO.print (renderFrom 0 (FRED.visitNodes freeCircleTurnDiagnostic t))
    return 0
  | .error error =>
    IO.eprintln error
    return 1

/-- Print the tree and free-circle turns of the named tangles, `omega_3a_left` and `omega_3a_right`
by default. -/
def main (args : List String) : IO UInt32 := do
  let names := if args.isEmpty then defaultNames else args
  let codes ← names.mapM reportTangleTurns
  return codes.foldl (fun acc code => if code == 0 then acc else code) 0
