/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Link
public import Neuna.FRED.Tangle
public import Neuna.FRED.Visitors.Basic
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

set_option linter.missingDocs true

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

/-- The code of every node of a tangle tree, under an explicit over assignment.

The assignment is an argument because a `Tangle` stores no over/under data; a link trace does not
need one, since its imports put the overpass on ports 0 and 2. -/
def printTangleCodes {n m : Nat} {S : Tangle n m} (overChoice : Fin n → Bool)
    (t : Tree (SmoothingNode (TangleTrace S) Obs)) : String :=
  printCodes (fun T => printMarkCode (T.toMarkCode overChoice)) t

/-! ## Observation reports

`codeLine` prints the code a node holds; the reports below print what the partial trace *counts*.
Both are the same visit-and-render, so a client never folds over a tree itself. -/

/-- Which smoothing each crossing carries: `-` unsmoothed, `A` or `B` once resolved. -/
def choiceString {n : Nat} (ch : Fin n → Option TraceSmoothing) : String :=
  String.ofList ((List.finRange n).map fun v =>
    match ch v with
    | none => '-'
    | some .adjacentA => 'A'
    | some .adjacentB => 'B')

/-- What one node contributes: where it sits, which crossings it resolved, what it counts. -/
def observationLine (address : Address) (choices : String) (obs : Obs) : String :=
  label address ++ "  " ++ choices
    ++ "  strands=" ++ toString obs.strands
    ++ " graphs=" ++ toString obs.graphs
    ++ " collisions=" ++ toString obs.collisions
    ++ " circles=+" ++ toString obs.positiveCircles
    ++ "/-" ++ toString obs.negativeCircles
    ++ "/?" ++ toString obs.collidedCircles

/-- One line per node of a link tree: its address, its choices, its counts. -/
def observeLink {n : Nat} {S : TraceSource n}
    (t : Tree (SmoothingNode (LinkTrace S) Obs)) : String :=
  renderFrom 0 (FRED.visitNodes
    (fun nd => observationLine nd.address (choiceString nd.trace.choice) nd.statistics) t)

/-- One line per node of a tangle tree: its address, its choices, its counts. -/
def observeTangle {n m : Nat} {S : Tangle n m}
    (t : Tree (SmoothingNode (TangleTrace S) Obs)) : String :=
  renderFrom 0 (FRED.visitNodes
    (fun nd => observationLine nd.address (choiceString nd.trace.choice) nd.statistics) t)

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

/-- A titled report of a tangle's smoothing tree: one line per node, root first. -/
def reportTangle {n m : Nat} (title : String) (S : Tangle n m)
    (order : List Nat := List.range n) : String :=
  let t := FRED (TangleTrace.root S) order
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
    ++ printTangleCodes overChoice (FRED (TangleTrace.root S) order)

end Neuna.FRED.Visitors
