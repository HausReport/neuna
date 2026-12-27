/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Link
public import Neuna.FRED.Tangle
public import Neuna.FRED.Visitors.Basic
public import Neuna.Representations.Tangle.Closed
public import Neuna.Representations.Tangle.OfCode
public import Neuna.Representations.Trace.ToGauss
public import Neuna.Representations.Trace.ToMark

/-!
# The print visitor: one line of code per node

`FRED.visitNodes` applies one function to every node and returns the tree of results; this module
supplies that function and a renderer for the result. The function fires exactly once per node,
root included, because it is the only way in.

Each node contributes one line: its path (`root` at depth zero), then the code of the trace it
holds. The renderer then indents by four spaces per level, so the layout is the tree's shape.

The code is a marked code — `Neuna.Representations.toMarkCode`, printed by `printMarkCode`:
encounters at crossings that are still crossings, a `●` or `○` where a smoothing has made the strand
collide, boundary labels on a tangle's arcs, and `+`/`-`/`?`/nothing for a strand with no crossings
left. At the root that reproduces the source code; at a leaf only the words remain.

Marked codes are what the reports print, because a count alone does not say *which* strand carried
the collision. A Gauss code (`toGaussCode`) reports a collision as a bare `?`, which cannot
distinguish two colliding strands from one that collided twice.
-/

@[expose] public section

namespace Neuna.FRED.Visitors

open Neuna.Representations

/-- Four spaces per level of depth. -/
def indent (row : Nat) : String := String.ofList (List.replicate (4 * row) ' ')

/-- The label a node prints under: its path, or `root` at depth zero. -/
def label (a : Address) : String := if a.path.isEmpty then "root" else a.path

/-- What one node contributes: its label, then the code of its trace. -/
def codeLine (print : τ → String) (nd : SmoothingNode τ σ) : String :=
  label nd.address ++ "  " ++ print nd.trace

/-- Render a tree of one-line results, four spaces per level, parent before children. -/
def renderFrom (depth : Nat) : Tree String → String
  | .leaf line => indent depth ++ line ++ "\n"
  | .node l line r =>
    indent depth ++ line ++ "\n" ++ renderFrom (depth + 1) l ++ renderFrom (depth + 1) r

/-- Print one line per node: `FRED` applies the function once per node, then the results are
rendered with four spaces per level. -/
def printCodes (print : τ → String) (t : Tree (SmoothingNode τ σ)) : String :=
  renderFrom 0 (FRED.visitNodes (codeLine print) t)

/-- The code of every node of a link tree. -/
def printLinkCodes {n : Nat} {S : TraceSource n}
    (t : Tree (SmoothingNode (LinkTrace S) Obs)) : String :=
  printCodes (fun T => printTangleCode (LinkTrace.toGaussCode T)) t

/-- The code of every node of a tangle tree.

The over assignment is read from the trace: a `Tangle` stores no over/under data, so the trace holds
it (`TangleTrace.overChoice`), and a tree is built over one source and one assignment. A link trace
needs none, since its imports put the overpass on ports 0 and 2. -/
def printTangleCodes {n m : Nat} {S : Tangle n m}
    (t : Tree (SmoothingNode (TangleTrace S) Obs)) : String :=
  printCodes (fun T => printMarkCode (T.toMarkCode T.overChoice)) t

/-! ## Observation reports

`codeLine` prints the code a node holds; the reports below print what the partial trace *counts*.
Both are the same visit-and-render, so a client never folds over a tree itself. -/

/-- Which smoothing each crossing carries: `-` unsmoothed, `A` or `B` once resolved.

The letter is the bracket weight and not the geometry, so the same joint prints differently at two
crossings: it is `A` when it is `TraceSmoothing.a` of that crossing's over bit, which is `adjacentA`
under an overpass on ports `0`/`2` and `adjacentB` under one on `1`/`3`. -/
def choiceString {n : Nat} (overChoice : Fin n → Bool)
    (ch : Fin n → Option TraceSmoothing) : String :=
  String.ofList ((List.finRange n).map fun v =>
    match ch v with
    | none => '-'
    | some s => if s = .a (overChoice v) then 'A' else 'B')

/-- What one node contributes: where it sits, which crossings it resolved, what it counts. -/
def observationLine (address : Address) (choices : String) (obs : Obs) : String :=
  label address ++ "  " ++ choices
    ++ "  strands=" ++ toString obs.strands
    ++ " graphs=" ++ toString obs.graphs
    ++ " collisions=" ++ toString obs.collisions
    ++ " circles=+" ++ toString obs.positiveCircles
    ++ "/-" ++ toString obs.negativeCircles
    ++ "/?" ++ toString obs.collidedCircles

/-- One line per node of a link tree: its address, its choices, its counts.

A link trace has no over assignment of its own -- its imports put the overpass on ports `0` and `2`
-- so the columns are labelled with that one. -/
def observeLink {n : Nat} {S : TraceSource n}
    (t : Tree (SmoothingNode (LinkTrace S) Obs)) : String :=
  renderFrom 0 (FRED.visitNodes
    (fun nd => observationLine nd.address
      (choiceString (fun _ => true) nd.trace.choice) nd.statistics) t)

/-- One line per node of a tangle tree: its address, its choices, its counts. -/
def observeTangle {n m : Nat} {S : Tangle n m}
    (t : Tree (SmoothingNode (TangleTrace S) Obs)) : String :=
  renderFrom 0 (FRED.visitNodes
    (fun nd => observationLine nd.address
      (choiceString nd.trace.overChoice nd.trace.choice) nd.statistics) t)

/-- What one node contributes about its free circles: where it sits, which crossings it resolved,
and each circle's visits with their turn signs and crossing labels.

The walk of each created circle is read as it stands -- one step per joint, so two joints at the
same crossing stay two entries -- and nothing is recomputed: no turn is summed and no sense is
read. A source circle with no darts has an empty turn list. -/
def circleTurnLine {n m : Nat} {S : Tangle n m}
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

/-- One block per node of a tangle tree: the circles the node created, then its source circles. -/
def observeTangleTurns {n m : Nat} {S : Tangle n m}
    (t : Tree (SmoothingNode (TangleTrace S) Obs)) : String :=
  renderFrom 0 (FRED.visitNodes circleTurnLine t)

/-- The heading of a report: its title, what the source is, and the tree's shape counts. -/
def heading {α : Type} (title source : String) (t : Tree α) : String :=
  "== " ++ title ++ " (" ++ source ++ ", " ++ toString t.size ++ " nodes, "
    ++ toString (countBelowRoot t) ++ " below the root, " ++ toString (countLeaves t)
    ++ " leaves) ==\n"

/-- A titled report of a link's smoothing tree: one line per node, root first. -/
def reportLink {n : Nat} (title : String) (S : TraceSource n)
    (order : List Nat := List.range n) : String :=
  let t := FRED (LinkTrace.root S) order
  heading title (toString n ++ " crossings") t ++ observeLink t ++ "\n"

/-- A titled report of a tangle's smoothing tree: one line per node, root first.

The over assignment is an argument because it is needed to build the tree: it decides which branch
of every node is called `A`. -/
def reportTangle {n m : Nat} (title : String) (S : Tangle n m)
    (overChoice : Fin n → Bool := Tangle.importedOverChoice)
    (order : List Nat := List.range n) : String :=
  let t := FRED (TangleTrace.root S overChoice) order
  heading title (toString n ++ " crossings, " ++ toString m ++ " boundary arcs") t
    ++ observeTangle t ++ "\n"

/-- A titled report of the code at every node of a link tree. -/
def reportLinkCodes {n : Nat} (title : String) (S : TraceSource n)
    (order : List Nat := List.range n) : String :=
  "== " ++ title ++ " (codes) ==\n" ++ printLinkCodes (FRED (LinkTrace.root S) order)

/-- A titled report of the code at every node of a tangle tree, under an over assignment.
Imported tangles default to the assignment their importer installs. -/
def reportTangleCodes {n m : Nat} (title : String) (S : Tangle n m)
    (overChoice : Fin n → Bool := Tangle.importedOverChoice)
    (order : List Nat := List.range n) : String :=
  "== " ++ title ++ " (codes) ==\n"
    ++ printTangleCodes (FRED (TangleTrace.root S overChoice) order)

/-- A titled report of the free circles of a tangle's smoothing tree, root first: which circles
each node created and how each of their visits turns. The over assignment and the crossing priority
are arguments for the same reason they are in `reportTangle`: they decide the tree's shape. -/
def reportTangleTurns {n m : Nat} (title : String) (S : Tangle n m)
    (overChoice : Fin n → Bool := Tangle.importedOverChoice)
    (order : List Nat := List.range n) : String :=
  let t := FRED (TangleTrace.root S overChoice) order
  heading title
      (toString n ++ " crossings, " ++ toString m ++ " boundary arcs, free-circle turns") t
    ++ observeTangleTurns t ++ "\n"

end Neuna.FRED.Visitors
