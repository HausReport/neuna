/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Link
public import Neuna.FRED.Tangle
public import Neuna.Knots
public import Neuna.FRED.Visitors
public import Neuna.FRED.Visitors.Print
public import Neuna.Representations.Trace.OfCode
public import Neuna.Representations.Trace.ToCode
public import Neuna.Representations.Trace.ToGauss
public import Neuna.Representations.Trace.Counts
public import Examples.Tangles
import all Neuna.CombinatorialMaps.Basic
import all Neuna.Representations.Trace.Core
public meta import Neuna.FRED.Link
public meta import Neuna.FRED.Tangle
public meta import Neuna.FRED.Visitors
public meta import Neuna.Knots
public meta import Neuna.Representations.Trace.OfCode
public meta import Neuna.Representations.Trace.ToGauss
public meta import Neuna.Representations.Trace.Counts
public meta import Examples.Tangles

/-!
# FRED's crossing order and its visitors

The order is a priority list of crossing indices, so it may reorder the schedule but must not
change what the leaves say. These checks run the imported right trefoil under the default order and
under permutations, a partial list, the empty list and a list with an out-of-range index, and
compare a schedule-invariant summary of the leaves: their count, how many are collision-free, and
the total collisions. Nothing here is kernel-checked, for the same reason as `Tests.OfCode`.
-/

public section

namespace Tests.FRED

open Neuna Neuna.Representations Neuna.FRED Neuna.FRED.Visitors

/-- Schedule-invariant summary of a link tree's leaves: count, collision-free count, total. -/
def leafSummary {n : ℕ} (S : TraceSource n) (order : List Nat) : Nat × Nat × Nat :=
  let leaves := (FRED (LinkTrace.root S) order).fold
    (fun nd => [nd.statistics.collisions]) (fun _ l r => l ++ r)
  (leaves.length, (leaves.filter (· == 0)).length, leaves.foldl (· + ·) 0)

/-- The imported right trefoil: three crossings, eight leaves, one collision-free, 24 collisions. -/
def trefoilSummary : Nat × Nat × Nat :=
  match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ => leafSummary S [0, 1, 2]
  | _ => (0, 0, 0)

#guard trefoilSummary = (8, 1, 24)

/-- Every order tried gives the same leaf summary as the default. -/
def ordersAgree : Bool :=
  match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ =>
    [[2, 1, 0], [1, 0, 2], [2, 0, 1], [1], [], [7, 0], [0, 0, 0]].all
      (fun order => leafSummary S order == trefoilSummary)
  | _ => false

#guard ordersAgree

/-- The order changes the schedule, never the shape: fifteen nodes for every order tried. -/
def sizesAgree : Bool :=
  match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ =>
    [[2, 1, 0], [1], [], [7, 0]].all (fun order => (FRED (LinkTrace.root S) order).size == 15)
  | _ => false

#guard sizesAgree

/-! ## What the counter sees

`Tree.fold` visits every node, root included, so a three-crossing link has fifteen nodes and not
fourteen. These three statements are kernel-checked and cost no evaluation: they follow from
perfection alone, for every source rather than just the trefoil. -/

/-- The counter sees fifteen nodes on any three-crossing link. -/
theorem countNodes_three (S : TraceSource 3) :
    Visitors.countNodes (FRED (LinkTrace.root S)) = 15 := by
  have h := Visitors.countNodes_perfect (Link.perfect S)
  omega

/-- Fourteen of them hold a trace with at least one smoothing: the root holds the diagram. -/
theorem countBelowRoot_three (S : TraceSource 3) :
    Visitors.countBelowRoot (FRED (LinkTrace.root S)) = 14 := by
  rw [Visitors.countBelowRoot_eq, countNodes_three S]

/-- Eight of them are leaves: the complete states. -/
theorem countLeaves_three (S : TraceSource 3) :
    Visitors.countLeaves (FRED (LinkTrace.root S)) = 8 := by
  have h := Visitors.countLeaves_perfect (Link.perfect S)
  omega

/-- The imported right trefoil agrees with the kernel counts. -/
def trefoilCounts : Nat × Nat × Nat :=
  match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ =>
    let t := FRED (LinkTrace.root S)
    (Visitors.countNodes t, Visitors.countBelowRoot t, Visitors.countLeaves t)
  | _ => (0, 0, 0)

#guard trefoilCounts = (15, 14, 8)

/-! ## The printed code against the trace's own counts

`toTraceCode` walks the trace; the counts it must agree with are computed by other means. On every
node of the imported trefoil: one word per strand, `2 * n` joints (each crossing is a pairing, so it
contributes two), and as many collision markers as the trace's `collisionCount` reports. The codes
also parse back to themselves, so a printed tree is machine-readable line by line.
-/

/-- The joints of a code, in word order. -/
def codeJoints (c : TraceCode) : List Joint := (c.map CodeWord.payload).flatten

/-- The collisions a code marks. -/
def codeCollisions (c : TraceCode) : Nat :=
  (codeJoints c).foldl (fun k j => if j.collision then k + 1 else k) 0

/-- A code parses back to the string it printed. -/
def codeRoundTrips (c : TraceCode) : Bool :=
  (parseTraceCode (printTraceCode c)).map printTraceCode == .ok (printTraceCode c)

/-- Every pair in a code is adjacent, so the code has no passages. -/
def allAdjacent (c : TraceCode) : Bool := (codeJoints c).all Joint.adjacent

/-- The codes of the imported right trefoil agree with the traces they describe. -/
def codesAgree : Bool :=
  match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ =>
    let rows : List (SmoothingNode (LinkTrace S) Obs) :=
      (FRED (LinkTrace.root S)).fold (fun nd => [nd]) (fun nd l r => nd :: (l ++ r))
    rows.all fun nd =>
      let c := nd.trace.toTraceCode
      decide (c.length = nd.trace.strandComponentCount)
        && decide ((codeJoints c).length = 2 * 3)
        && decide (codeCollisions c = nd.trace.collisionCount)
        && (codeRoundTrips c == allAdjacent c)
  | _ => false

#guard codesAgree

/-! ## The encounter code: the code the printer shows

`toGaussCode` keeps the crossing labels and the signs and drops the ports, so at the root it must
reproduce the catalog's own code, and at a leaf no encounters may be left. -/

/-- The encounters a code still carries, in word order. -/
def codeEncounters (c : Code Encounter) : List Encounter := (c.map CodeWord.payload).flatten

/-- The root's code is the imported Gauss code, in tangle-code brackets. -/
def rootCode : String :=
  match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ => printTangleCode (LinkTrace.root S).toGaussCode
  | _ => ""

#guard rootCode = "[[O1+U2+O3+U1+O2+U3+]]"

/-- The root's code is the catalog's printed code, character for character: a knot is a link with
one component, so both are printed with outer and inner brackets. -/
def rootCodeMatchesCatalog : Bool :=
  rootCode == (printCode trefoilRight).toOption.getD "?"

#guard rootCodeMatchesCatalog

/-- A leaf has no crossings left, so its code carries no encounters. -/
def leavesHaveNoEncounters : Bool :=
  match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ =>
    let rows : List (SmoothingNode (LinkTrace S) Obs) :=
      (FRED (LinkTrace.root S)).fold (fun nd => [nd]) (fun nd l r => nd :: (l ++ r))
    rows.all fun nd =>
      decide (3 ≤ nd.address.row) → (codeEncounters nd.trace.toGaussCode).isEmpty
  | _ => false

#guard leavesHaveNoEncounters

/-! ## Strand counts

`strandComponentCount` is the union-find component count of the strand structure; `toGaussCode`
writes one word per strand by walking it. Two independent computations of the same number, so they
must agree at every node. -/

/-- Every node's path and strand count, for the imported trefoil. -/
def trefoilStrandTable : List (String × Nat) :=
  match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ =>
    let rows : List (SmoothingNode (LinkTrace S) Obs) :=
      (FRED (LinkTrace.root S)).fold (fun nd => [nd]) (fun nd l r => nd :: (l ++ r))
    rows.map fun nd => (nd.address.path, nd.trace.strandComponentCount)
  | _ => []

#guard trefoilStrandTable.length = 15
#guard (trefoilStrandTable.filter (fun e => e.1 = "")).map (fun e => e.2) = [1]
#guard (trefoilStrandTable.filter (fun e => e.1 = "BBB")).map (fun e => e.2) = [2]
#guard (trefoilStrandTable.filter (fun e => e.1 = "AAA")).map (fun e => e.2) = [3]

/-- The count agrees with the number of words in the code, at every node. -/
def strandCountMatchesCode : Bool :=
  match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ =>
    let rows : List (SmoothingNode (LinkTrace S) Obs) :=
      (FRED (LinkTrace.root S)).fold (fun nd => [nd]) (fun nd l r => nd :: (l ++ r))
    rows.all fun nd => nd.trace.strandComponentCount == nd.trace.toGaussCode.length
  | _ => false

#guard strandCountMatchesCode

-- The same function on a tangle: the one-crossing example has two strands at the root.
#guard (TangleTrace.root Examples.Tangles.Crossing.diagram).strandComponentCount = 2

/-! ## Collision counts

Zero at a root, because nothing is smoothed yet; two per colliding crossing afterwards. The
per-node check above already compares the count with the `*` markers in the joint code, so these
guards pin the values themselves. -/

/-- Every node's path and collision count, for the imported trefoil. -/
def trefoilCollisionTable : List (String × Nat) :=
  match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ =>
    let rows : List (SmoothingNode (LinkTrace S) Obs) :=
      (FRED (LinkTrace.root S)).fold (fun nd => [nd]) (fun nd l r => nd :: (l ++ r))
    rows.map fun nd => (nd.address.path, nd.trace.collisionCount)
  | _ => []

#guard trefoilCollisionTable.length = 15
#guard (trefoilCollisionTable.filter (fun e => e.1 = "")).map (fun e => e.2) = [0]
#guard (trefoilCollisionTable.filter (fun e => e.1 = "BBB")).map (fun e => e.2) = [0]
#guard (trefoilCollisionTable.filter (fun e => e.1 = "BBA")).map (fun e => e.2) = [2]
#guard (trefoilCollisionTable.filter (fun e => e.1 = "AAA")).map (fun e => e.2) = [6]

-- The count is even at every node, since a colliding crossing contributes both its joints.
#guard trefoilCollisionTable.all fun e => e.2 % 2 = 0

-- A tangle root has none either.
#guard (TangleTrace.root Examples.Tangles.Crossing.diagram).collisionCount = 0

-- The trefoil has no free circles at all, so both orientation counts are zero.
#guard (match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ => freeCircleSenseCount (LinkTrace.root S) true
      + freeCircleSenseCount (LinkTrace.root S) false
      + freeCircleCollisionCount (LinkTrace.root S)
  | _ => 99) = 0

/-- One line per node, so fifteen lines for the imported trefoil, opening at the root. -/
def printedLines : List String :=
  match TraceSource.ofDiagram trefoilRight with
  | some ⟨3, S⟩ => (printLinkCodes (FRED (LinkTrace.root S))).splitOn "\n"
  | _ => []

#guard (printedLines.filter (fun l => !l.isEmpty)).length = 15
#guard (printedLines.head?.getD "").startsWith "root  [["

/-! ## Fixed A/B names shared by trees and reports -/

/-- Both link children use the shared fixed branch definitions for every source and crossing. -/
theorem link_split_names {n : Nat} {S : TraceSource n} (T : LinkTrace S)
    (v : Fin n) (hv : T.choice v = none) :
    (Link.splitAt T v hv).1.choice v = some TraceSmoothing.a ∧
      (Link.splitAt T v hv).2.choice v = some TraceSmoothing.b := by
  exact ⟨TraceCore.smooth_choice_self T.choice v .a,
    TraceCore.smooth_choice_self T.choice v .b⟩

/-- Tangle branches use the same fixed names, for every retained over assignment. -/
theorem tangle_split_names {n m : Nat} {S : Neuna.Representations.Tangle n m}
    (T : TangleTrace S) (v : Fin n) (hv : T.choice v = none) :
    (Tangle.splitAt T v hv).1.choice v = some TraceSmoothing.a ∧
      (Tangle.splitAt T v hv).2.choice v = some TraceSmoothing.b := by
  exact ⟨TraceCore.smooth_choice_self T.choice v .a,
    TraceCore.smooth_choice_self T.choice v .b⟩

-- Explicit port tables pin the convention independently of constructor suffixes.
example : (List.finRange 4).map (fun p => (TraceSmoothing.a.port (p.val : ZMod 4)).val) =
    [3, 2, 1, 0] := by decide
example : (List.finRange 4).map (fun p => (TraceSmoothing.b.port (p.val : ZMod 4)).val) =
    [1, 0, 3, 2] := by decide

-- The reporter agrees with both fixed branch names and preserves unresolved columns.
#guard choiceString (fun i : Fin 3 =>
    if i = 0 then none else if i = 1 then some .a else some .b) = "-AB"

-- Flipping the over assignment changes neither branch's port pairing nor printed name.
#guard [true, false].all fun ov =>
  let T := TangleTrace.root Examples.Tangles.Crossing.diagram (fun _ => ov)
  let children := Tangle.splitAt T 0 rfl
  children.1.localPairing (0, 0) == (0, 3) &&
    children.2.localPairing (0, 0) == (0, 1) &&
    choiceString children.1.choice == "A" && choiceString children.2.choice == "B"

end Tests.FRED
