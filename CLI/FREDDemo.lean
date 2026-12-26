/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna
public import Neuna.FRED.Visitors
public import Neuna.FRED.Visitors.Print
public import Examples.Tangles
meta import Neuna
meta import Neuna.FRED.Visitors
meta import Neuna.FRED.Visitors.Print
meta import Examples.Tangles

/-!
# FRED demo: build one smoothing tree, then read it

Run from the repository root:

    lake env lean --run CLI/FREDDemo.lean

Prints the A/B smoothing tree for two small link fixtures and one tangle fixture, and, through the
Gauss importer, for the catalog's trefoils and the unknot. Every line is one node: its address
in the tree, which crossings it has already resolved (`-` unsmoothed, `A`/`B` the local
smoothing), and the strand, graph and collision counts of that partial trace.

To experiment, edit a fixture below or add one: any `TraceSource n` works, and the tree is
`FRED (LinkTrace.root source)`. Nothing here re-runs the smoothing — the tree is built once and
the printing folds over it.
-/

public section

open Neuna.CombinatorialMaps Neuna.Representations Neuna.FRED Neuna.FRED.Link

namespace FREDDemo

/-! ## Fixtures -/

/-- Edge table of the curl: each edge returns to the opposite port of the same crossing. -/
private def curlEdge (d : Dart 1) : Dart 1 :=
  match d.2.val with
  | 0 => (0, 2)
  | 1 => (0, 3)
  | 2 => (0, 0)
  | _ => (0, 1)

private def curlIncoming (d : Dart 1) : Bool :=
  match d.2.val with
  | 0 => true
  | 1 => true
  | 2 => false
  | _ => false

private def curlMap : Map4 1 where
  edge := { toFun := curlEdge, invFun := curlEdge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change ∀ d, curlEdge (curlEdge d) = d; decide
  edge_no_fixed := by decide

/-- One-crossing curl, the smallest nonempty link source. -/
def curlSource : TraceSource 1 where
  map := curlMap
  incoming := curlIncoming
  consistent := by unfold IsOrientation; decide

private def doubleCurlEdge (d : Dart 2) : Dart 2 :=
  match d.1.val, d.2.val with
  | 0, 0 => (0, 1)
  | 0, 1 => (0, 0)
  | 0, 2 => (1, 0)
  | 0, 3 => (1, 1)
  | 1, 0 => (0, 2)
  | 1, 1 => (0, 3)
  | 1, 2 => (1, 3)
  | 1, 3 => (1, 2)
  | _, _ => d

private def doubleCurlMap : Map4 2 where
  edge := { toFun := doubleCurlEdge, invFun := doubleCurlEdge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change ∀ d, doubleCurlEdge (doubleCurlEdge d) = d; decide
  edge_no_fixed := by decide

private def doubleCurlIncoming (d : Dart 2) : Bool :=
  match d.1.val, d.2.val with
  | 0, 0 => true
  | 0, 1 => false
  | 0, 2 => false
  | 0, 3 => true
  | 1, 0 => true
  | 1, 1 => false
  | 1, 2 => false
  | 1, 3 => true
  | _, _ => false

/-- Two crossings wired as a double curl. -/
def doubleCurlSource : TraceSource 2 where
  map := doubleCurlMap
  incoming := doubleCurlIncoming
  consistent := by unfold IsOrientation; decide

/-! ## Rendering -/

/-- Which smoothing each crossing carries: `-` unsmoothed, `A` or `B` once resolved. -/
private def choiceString {n : ℕ} (ch : Fin n → Option TraceSmoothing) : String :=
  String.ofList ((List.finRange n).map fun v =>
    match ch v with
    | none => '-'
    | some .adjacentA => 'A'
    | some .adjacentB => 'B')

private def addressString (a : Address) : String :=
  if a.path.isEmpty then "(root)" else a.path

/-- One line describing a node: where it sits, what it resolved, what it holds. -/
private def describe (address : Address) (choices : String) (obs : Obs) : String :=
  addressString address ++ "  " ++ choices
    ++ "  strands=" ++ toString obs.strands
    ++ " graphs=" ++ toString obs.graphs
    ++ " collisions=" ++ toString obs.collisions

/-- One line per node, depth first, in `A` then `B` order. -/
private def render {α : Type} (indent : String) (describeNode : α → String) :
    Neuna.FRED.Tree α → String
  | .leaf nd => indent ++ describeNode nd ++ "\n"
  | .node l nd r =>
    indent ++ describeNode nd ++ "\n" ++ render ("  " ++ indent) describeNode l
      ++ render ("  " ++ indent) describeNode r

/-- The tree over one link source, headed by its size. `order` is the crossing order. -/
private def dumpLink {n : ℕ} (title : String) (S : TraceSource n)
    (order : List Nat := List.range n) : String :=
  let t := FRED (LinkTrace.root S) order
  let describeNode (nd : SmoothingNode (LinkTrace S) Obs) : String :=
    describe nd.address (choiceString nd.trace.choice) nd.statistics
  "== " ++ title ++ " (" ++ toString n ++ " crossings, " ++ toString t.size ++ " nodes, "
    ++ toString (Neuna.FRED.Visitors.countBelowRoot t) ++ " below the root, "
    ++ toString (Neuna.FRED.Visitors.countLeaves t) ++ " leaves) ==\n"
    ++ render "" describeNode t ++ "\n"

/-- The tree over one tangle source, headed by its size. `order` is the crossing order. -/
private def dumpTangle {n m : ℕ} (title : String) (S : Tangle n m)
    (order : List Nat := List.range n) : String :=
  let t := FRED (TangleTrace.root S) order
  let describeNode (nd : SmoothingNode (TangleTrace S) Obs) : String :=
    describe nd.address (choiceString nd.trace.choice) nd.statistics
  "== " ++ title ++ " (" ++ toString n ++ " crossings, " ++ toString m ++ " boundary arcs, "
    ++ toString t.size ++ " nodes, "
    ++ toString (Neuna.FRED.Visitors.countBelowRoot t) ++ " below the root, "
    ++ toString (Neuna.FRED.Visitors.countLeaves t) ++ " leaves) ==\n"
    ++ render "" describeNode t ++ "\n"

/-- The tree over a signed Gauss code, when the importer accepts it. `order` is the crossing
order; omitting it uses the least-index-first schedule. -/
private def dumpCode (title : String) (D : Diagram) (order? : Option (List Nat) := none) : String :=
  match TraceSource.ofDiagram D with
  | none => "== " ++ title ++ ": rejected (not a well-formed signed Gauss code) ==\n"
  | some p =>
    match order? with
    | none => dumpLink (title ++ ", from its Gauss code") p.2
    | some order => dumpLink (title ++ ", from its Gauss code") p.2 order

/-- The trace code at every node of a link tree, one line per node, indented by depth. -/
private def dumpLinkCodes {n : ℕ} (title : String) (S : TraceSource n) : String :=
  "== " ++ title ++ " (codes) ==\n" ++ Neuna.FRED.Visitors.printLinkCodes (FRED (LinkTrace.root S))

/-- The trace code at every node of a tangle tree, under an explicit over assignment. -/
private def dumpTangleCodes {n m : ℕ} (title : String) (S : Tangle n m)
    (overChoice : Fin n → Bool) : String :=
  "== " ++ title ++ " (codes) ==\n"
    ++ Neuna.FRED.Visitors.printTangleCodes overChoice (FRED (TangleTrace.root S))

/-- The codes of a tree read off a signed Gauss code, when the importer accepts it. -/
private def dumpCodeTree (title : String) (D : Diagram) : String :=
  match TraceSource.ofDiagram D with
  | none => "== " ++ title ++ ": rejected (not a well-formed signed Gauss code) ==\n"
  | some p => dumpLinkCodes (title ++ ", from its Gauss code") p.2

/-- Print every tree, then the right trefoil again with the crossings resolved last-to-first. -/
def run : IO UInt32 := do
  IO.print (dumpLink "curl" curlSource)
  IO.print (dumpLink "double curl" doubleCurlSource)
  IO.print (dumpTangle "one-crossing tangle" Examples.Tangles.Crossing.diagram)
  IO.print (dumpCode "right trefoil" Neuna.trefoilRight)
  IO.print (dumpCode "left trefoil" Neuna.trefoilLeft)
  IO.print (dumpCode "unknot" Neuna.unknot)
  IO.print (dumpCode "right trefoil" Neuna.trefoilRight (some [2, 1, 0]))
  IO.print (dumpLinkCodes "curl" curlSource)
  IO.print (dumpTangleCodes "one-crossing tangle" Examples.Tangles.Crossing.diagram
    Examples.Tangles.Crossing.overChoice)
  IO.print (dumpCodeTree "right trefoil" Neuna.trefoilRight)
  return 0

end FREDDemo

/-- Entry point for `lake env lean --run CLI/FREDDemo.lean`. -/
def main (_args : List String) : IO UInt32 := FREDDemo.run
