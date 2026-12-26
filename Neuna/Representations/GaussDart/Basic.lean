/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Clean.OrientedDiagram
public import Neuna.CombinatorialMaps.GroupTheory.Traversal
public import Neuna.Representations.GaussCode

/-!
# Signed Gauss codes and oriented darts

An imported crossing has incoming overpass at port 0. The incoming underpass
is one counterclockwise step away for a positive crossing, clockwise for a
negative one. This fixes a local frame without imposing planarity.

The ordered traversal descriptions retain starting points and empty slots.
Only the map supplies the successive encounters, their roles and signs.
-/

@[expose] public section

namespace Neuna.Representations.GaussDart

open Neuna.Clean

open Neuna.CombinatorialMaps

open Neuna
open Neuna.Representations

/-- A based traversal of a nonempty component. -/
structure Traversal (n : ℕ) where
  start : Dart n
  length : ℕ

/-- Additional coordinates for reproducing a linear, ordered Gauss code.
An empty slot denotes a crossing-free circle. -/
structure BasedDiagram where
  n : ℕ
  diagram : OrientedDiagram n
  label : Fin n → ℕ
  slots : List (Option (Traversal n))

/-- Determine the strand from the parity of the port and the overpass choice. -/
def isOver (D : OrientedDiagram n) (d : Dart n) : Bool :=
  D.over d.1 == (d.2 == 0 || d.2 == 2)

/-- The first dart of a crossing encountered by an ordered walk. -/
def firstEncounter (walk : List (Dart n)) (v : Fin n) : Option (Dart n) :=
  walk.find? fun d => decide (d.1 = v)

/-- Choose the over-strand at each crossing to agree with its first visit
in the walk. Crossings absent from the walk default to port parity zero. -/
def overFirst (walk : List (Dart n)) : Fin n → Bool :=
  fun v => (firstEncounter walk v).elim false fun d => d.2 == 0 || d.2 == 2

/-- Keep the wiring and orientation, replacing only the over/under choices. -/
def withOverFirst (D : OrientedDiagram n) (walk : List (Dart n)) : OrientedDiagram n :=
  { D with «over» := overFirst walk }

/-- Walk one directed strand component, based at `start`. Choosing a dart
from the opposite traversal starts the walk in the reverse direction. -/
noncomputable def universeWalk (M : Map4 n) (start : Dart n) : List (Dart n) :=
  Neuna.CombinatorialMaps.Traversal.cycle (pathPerm M) start

/-- A walk around the unique strand component encounters every crossing. -/
theorem universeWalk_covers (M : Map4 n) (start : Dart n)
    (hcomponents : Neuna.CombinatorialMaps.componentCount M = 1) :
    ∀ v, ∃ d ∈ universeWalk M start, d.1 = v := by
  intro v
  let d : Dart n := (v, 0)
  have hcard : (Neuna.CombinatorialMaps.components M).card = 1 := by
    rw [Neuna.CombinatorialMaps.card_components]
    exact hcomponents
  obtain ⟨c, hc, huniq⟩ := Finset.card_eq_one_iff_existsUnique.mp hcard
  have hdset : Neuna.CombinatorialMaps.componentOf M d ∈ Neuna.CombinatorialMaps.components M :=
    Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
  have hsset : Neuna.CombinatorialMaps.componentOf M start ∈ Neuna.CombinatorialMaps.components M :=
    Finset.mem_image.mpr ⟨start, Finset.mem_univ _, rfl⟩
  have hcomp :
      Neuna.CombinatorialMaps.componentOf M d =
        Neuna.CombinatorialMaps.componentOf M start :=
    (huniq _ hdset).trans (huniq _ hsset).symm
  have hd : d ∈ Neuna.CombinatorialMaps.componentOf M start := by
    rw [← hcomp]
    exact Finset.mem_union_left _ ((Neuna.CombinatorialMaps.mem_pathOf M).mpr (.refl _ _))
  rcases Finset.mem_union.mp hd with hforward | hreverse
  · have hs : (pathPerm M).SameCycle start d :=
      (Neuna.CombinatorialMaps.mem_pathOf M).mp hforward
    exact ⟨d, (Neuna.CombinatorialMaps.Traversal.mem_cycle _).mpr hs, rfl⟩
  · rw [← Neuna.CombinatorialMaps.reversePath_pathOf M start] at hreverse
    obtain ⟨e, he, hed⟩ := Finset.mem_image.mp hreverse
    have hs : (pathPerm M).SameCycle start (pathPerm M e) :=
      ((Neuna.CombinatorialMaps.mem_pathOf M).mp he).trans
        ((Equiv.Perm.SameCycle.refl (pathPerm M) e).apply_right)
    have hmem : opposite d ∈ Neuna.CombinatorialMaps.pathOf M start :=
      (Neuna.CombinatorialMaps.mem_pathOf M).mpr
        (by
          simpa [Neuna.CombinatorialMaps.pathPerm_apply,
            Neuna.CombinatorialMaps.pathNext, hed] using hs)
    exact ⟨opposite d, (Neuna.CombinatorialMaps.Traversal.mem_cycle _).mpr
      ((Neuna.CombinatorialMaps.mem_pathOf M).mp hmem), by simp [d, opposite]⟩

/-- Give the first visit on the chosen directed component the over-strand. -/
noncomputable def withOverFirstFrom (D : OrientedDiagram n) (start : Dart n) :
    OrientedDiagram n :=
  withOverFirst D (universeWalk D.toMap4 start)

theorem firstEncounter_vertex {walk : List (Dart n)} {v : Fin n} {d : Dart n}
    (h : firstEncounter walk v = some d) : d.1 = v := by
  induction walk with
  | nil => simp [firstEncounter] at h
  | cons x xs ih =>
    by_cases hx : x.1 = v
    · have hd : d = x := by simpa [firstEncounter, hx] using h.symm
      rw [hd]
      exact hx
    · apply ih
      simpa [firstEncounter, hx] using h

theorem firstEncounter_isSome {walk : List (Dart n)} {v : Fin n}
    (h : ∃ d ∈ walk, d.1 = v) : (firstEncounter walk v).isSome := by
  induction walk with
  | nil => simp at h
  | cons x xs ih =>
    rcases h with ⟨d, hd, hv⟩
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · simp [firstEncounter, hv]
    · by_cases hx : x.1 = v
      · simp [firstEncounter, hx]
      · have ht : ∃ d ∈ xs, d.1 = v := ⟨d, hd, hv⟩
        simpa [firstEncounter, hx] using ih ht

/-- Every first visit in the walk is assigned the over-strand. -/
theorem firstEncounter_over {D : OrientedDiagram n} {walk : List (Dart n)}
    {d : Dart n} (h : firstEncounter walk d.1 = some d) :
    isOver (withOverFirst D walk) d = true := by
  simp [isOver, withOverFirst, overFirst, h]

/-- A later visit on the other strand at the same crossing is under. -/
theorem otherStrand_under {D : OrientedDiagram n} {walk : List (Dart n)}
    {first later : Dart n}
    (hfirst : firstEncounter walk later.1 = some first)
    (hparity : (later.2 == 0 || later.2 == 2) ≠ (first.2 == 0 || first.2 == 2)) :
    isOver (withOverFirst D walk) later = false := by
  have hne : (first.2 == 0 || first.2 == 2) ≠ (later.2 == 0 || later.2 == 2) :=
    fun h => hparity h.symm
  simp [isOver, withOverFirst, overFirst, hfirst, hne]

/-- If the walk reaches every vertex, its first visit determines an
over-strand at every crossing. -/
theorem firstEncounter_covers (D : OrientedDiagram n) (walk : List (Dart n))
    (hcover : ∀ v, ∃ d ∈ walk, d.1 = v) :
    ∀ v, ∃ d, firstEncounter walk v = some d ∧
      isOver (withOverFirst D walk) d = true := by
  intro v
  have hs := firstEncounter_isSome (hcover v)
  cases h : firstEncounter walk v with
  | none => simp [h] at hs
  | some d =>
    have h' := h
    rw [← firstEncounter_vertex h] at h'
    exact ⟨d, rfl, firstEncounter_over h'⟩

/-- The first-encounter rule determines the over/under choice uniquely
whenever the walk visits every crossing. -/
theorem overFirst_unique {walk : List (Dart n)}
    (hcover : ∀ v, ∃ d ∈ walk, d.1 = v) (chooseOver : Fin n → Bool)
    (hfirst : ∀ v d, firstEncounter walk v = some d →
      (chooseOver v == (d.2 == 0 || d.2 == 2)) = true) :
    chooseOver = overFirst walk := by
  funext v
  have hs := firstEncounter_isSome (hcover v)
  cases h : firstEncounter walk v with
  | none => simp [h] at hs
  | some d =>
    have hv := hfirst v d h
    simpa [overFirst, h] using hv

/-- The first encounter along a based universe walk is over. -/
theorem universeWalk_first_over (D : OrientedDiagram n) (start : Dart n)
    {d : Dart n}
    (h : firstEncounter (universeWalk D.toMap4 start) d.1 = some d) :
    isOver (withOverFirstFrom D start) d = true :=
  firstEncounter_over h

/-- Every crossing of a one-component universe receives a first-visit
over-strand, regardless of the chosen basepoint and traversal direction. -/
theorem withOverFirstFrom_covers (D : OrientedDiagram n) (start : Dart n)
    (hcomponents : Neuna.CombinatorialMaps.componentCount D.toMap4 = 1) :
    ∀ v, ∃ d, firstEncounter (universeWalk D.toMap4 start) v = some d ∧
      isOver (withOverFirstFrom D start) d = true :=
  firstEncounter_covers D _ (universeWalk_covers D.toMap4 start hcomponents)

/-- The first-encounter assignment is the unique assignment that makes each
crossing's first visit over on a one-component universe. -/
theorem withOverFirstFrom_unique (D : OrientedDiagram n) (start : Dart n)
    (hcomponents : Neuna.CombinatorialMaps.componentCount D.toMap4 = 1) (chooseOver : Fin n → Bool)
    (hfirst : ∀ v d, firstEncounter (universeWalk D.toMap4 start) v = some d →
      (chooseOver v == (d.2 == 0 || d.2 == 2)) = true) :
    chooseOver = overFirst (universeWalk D.toMap4 start) :=
  overFirst_unique (universeWalk_covers D.toMap4 start hcomponents) chooseOver hfirst

/-- With ports clockwise, a positive crossing has the outgoing underpass
clockwise from the incoming overpass. See Knot Atlas, Planar Diagrams, Xp. -/
def crossingSign (D : OrientedDiagram n) (v : Fin n) : Sign :=
  let a : Dart n := (v, if D.over v then 0 else 1)
  let b := if D.incoming a then a else opposite a
  if D.incoming (rotate b) then .negative else .positive

/-- Follow the outgoing port to the incoming port of the next encounter. -/
def nextIncoming (D : OrientedDiagram n) (d : Dart n) : Dart n :=
  D.edge (opposite d)

theorem nextIncoming_orientation (D : OrientedDiagram n) (d : Dart n) :
    D.incoming (nextIncoming D d) = D.incoming d := by
  rw [nextIncoming, D.consistent.1, D.consistent.2, Bool.not_not]

def BasedDiagram.read (B : BasedDiagram) (d : Dart B.n) : Encounter :=
  ⟨B.label d.1, if isOver B.diagram d then .over else .under, crossingSign B.diagram d.1⟩

def BasedDiagram.walk (B : BasedDiagram) : ℕ → Dart B.n → Component
  | 0, _ => []
  | k + 1, d => B.read d :: B.walk k (nextIncoming B.diagram d)

/-- Read ordered signed encounters from the dart wiring. -/
def BasedDiagram.toGaussCode (B : BasedDiagram) : Diagram :=
  B.slots.map fun
    | none => []
    | some t => B.walk t.length t.start

namespace Gauss

def port (e : Encounter) : ZMod 4 :=
  match e.strand, e.sign with
  | .over, _ => 0
  | .under, .positive => 3
  | .under, .negative => 1

/-- In the chosen local frame the decoded role and sign recover the incoming
port. This uses only the orientation laws, independently of the importer. -/
theorem port_read (B : BasedDiagram) (v : Fin B.n) (i : ZMod 4)
    (ho : B.diagram.over v = true) (hz : B.diagram.incoming (v, 0) = true)
    (hi : B.diagram.incoming (v, i) = true) : port (B.read (v, i)) = i := by
  have h₂ : B.diagram.incoming (v, 2) = false := by
    change B.diagram.incoming (opposite (v, 0)) = false
    rw [B.diagram.consistent.2, hz]
    rfl
  have h₃ : B.diagram.incoming (v, 3) = !B.diagram.incoming (v, 1) :=
    B.diagram.consistent.2 (v, 1)
  have hall : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hall i with rfl | rfl | rfl | rfl
  · simp [BasedDiagram.read, isOver, ho, port]
  · simp [BasedDiagram.read, isOver, ho, port, crossingSign, hz, rotate, hi]
    rfl
  · simp [h₂] at hi
  · rw [h₃] at hi
    simp at hi
    simp [BasedDiagram.read, isOver, ho, port, crossingSign, hz, rotate, hi]
    rfl

def locate (labels : List ℕ) (e : Encounter) : Option (Dart labels.length) :=
  let i := labels.idxOf e.crossing
  if h : i < labels.length then some (⟨i, h⟩, port e) else none

/-- Join each outgoing port to the next incoming port, including the wraparound. -/
def wires (c : List (Dart n)) : List (Dart n × Dart n) :=
  (c.map opposite).zip (c.rotate 1)

def slot (c : List (Dart n)) : Option (Traversal n) :=
  c.head?.map fun d => ⟨d, c.length⟩

def wireMap (pairs : List (Dart n × Dart n)) (d : Dart n) : Dart n :=
  ((pairs.lookup d).orElse fun _ => (pairs.map Prod.swap).lookup d).getD d

/-- Certify the wiring before constructing the permutation. -/
def assemble (cs : List (List (Dart n))) : Option (OrientedDiagram n) :=
  let edge := wireMap (cs.flatMap wires)
  let incoming := fun d => cs.flatten.contains d
  if h : (∀ d, edge (edge d) = d) ∧ (∀ d, edge d ≠ d) ∧
      (∀ d, incoming (edge d) = !incoming d) ∧
      (∀ d, incoming (opposite d) = !incoming d) then
    some {
      edge := Function.Involutive.toPerm edge h.1
      edge_involutive := h.1
      edge_no_fixed := h.2.1
      «over» := fun _ => true
      incoming := incoming
      consistent := h.2.2
      circles := List.replicate (cs.count []) Neuna.Clean.Circle.unoriented
    }
  else none

def candidate (D : Diagram) : Option BasedDiagram := do
  let labels := ((encounters D).map Encounter.crossing).eraseDups
  let cs ← D.mapM (List.mapM (locate labels))
  let A ← assemble cs
  return ⟨labels.length, A, labels.get, cs.map slot⟩

/-- The same construction, with the caller's circle marks instead of all-unoriented ones. -/
def candidateWith (D : Diagram) (marks : List Neuna.Clean.Circle) : Option BasedDiagram :=
  (candidate D).map fun B => { B with diagram := { B.diagram with circles := marks } }

end Gauss

/-- A successful import certifies structural validity and exact reconstruction.
Completeness for all well-formed codes is a separate obligation. -/
def fromGaussCodeWith (D : Diagram) (marks : List Neuna.Clean.Circle) : Option BasedDiagram := do
  guard (wellFormedCheck D)
  let B ← Gauss.candidateWith D marks
  guard (B.toGaussCode == D)
  return B

def fromGaussCode (D : Diagram) : Option BasedDiagram := do
  guard (wellFormedCheck D)
  let B ← Gauss.candidate D
  guard (B.toGaussCode == D)
  return B

/--
A parsed directed code as an oriented diagram, carrying its marks.

The marks travel as an argument rather than being recomputed, so `[+]` reaches the model as
`Circle.positive`.  `none` when the code does not determine a map, or when the marks do not match
its crossing-free components.
-/
def DirectedDiagram.toOrientedDiagram? (X : DirectedDiagram) : Option BasedDiagram :=
  fromGaussCodeWith X.diagram X.dirs

theorem fromGaussCode_sound {D : Diagram} {B : BasedDiagram} (h : fromGaussCode D = some B) :
    WellFormed D ∧ B.toGaussCode = D := by
  unfold fromGaussCode at h
  cases hw : wellFormedCheck D with
  | false => simp [hw] at h
  | true =>
    refine ⟨(wellFormedCheck_eq_true_iff D).mp hw, ?_⟩
    cases hc : Gauss.candidate D with
    | none => simp [hw, hc] at h
    | some A =>
      by_cases he : A.toGaussCode = D
      · have hab : A = B := by simpa [hw, hc, he] using h
        exact hab ▸ he
      · simp [hw, hc, he] at h

theorem fromGaussCode_injective {D E : Diagram} {B : BasedDiagram}
    (hd : fromGaussCode D = some B) (he : fromGaussCode E = some B) : D = E :=
  (fromGaussCode_sound hd).2.symm.trans (fromGaussCode_sound he).2

namespace Gauss

/-- Enumerate the two incoming darts at each crossing in vertex order. -/
def visits (D : OrientedDiagram n) : List (Dart n) :=
  (List.finRange n).flatMap fun v =>
    ([(v, 0), (v, 1)] : List (Dart n)).map fun d =>
      if D.incoming d then d else opposite d

/-- Passage through a vertex, then along its outgoing edge. -/
def incomingPerm (D : OrientedDiagram n) : Equiv.Perm (Dart n) :=
  (oppositePerm n).trans D.edge

/-- Stop before revisiting the starting dart, retaining singleton orbits. -/
def orbit (D : OrientedDiagram n) (start : Dart n) : ℕ → Dart n → List (Dart n) :=
  Neuna.CombinatorialMaps.Traversal.bounded (incomingPerm D) start

/-- Pick the first unvisited incoming dart of each strand. -/
def traversals (D : OrientedDiagram n) (seen ds : List (Dart n)) :
    List (Option (Traversal n)) :=
  (Neuna.CombinatorialMaps.Traversal.starts (incomingPerm D) (2 * n) seen ds).map fun d =>
    some ⟨d, (orbit D d (2 * n) d).length⟩

end Gauss

/-- Supply fresh labels and basepoints, placing crossing-free circles last.
The empty map with no circles exports to the raw empty list. -/
def withDefaultBases (D : OrientedDiagram n) : BasedDiagram :=
  ⟨n, D, fun v => v.val + 1,
    Gauss.traversals D [] (Gauss.visits D) ++ List.replicate D.freeCircleTotal none⟩

def toGaussCode (D : OrientedDiagram n) : Diagram :=
  (withDefaultBases D).toGaussCode

/--
An oriented diagram as a directed code: the exported code, with one direction per crossing-free
circle.

This is the route from the model's `circles` to a printed `[+]`, `[-]` or `[?]`. The direction list
and the crossing-free components of the code are built from the same `circles` field, so a
`Consistent` check on the result is expected to be automatic; that it is automatic is
`DirectedDiagram.ofOrientedDiagram_consistent`, which is not yet proved.
-/
def DirectedDiagram.ofOrientedDiagram (D : OrientedDiagram n) : DirectedDiagram where
  diagram := toGaussCode D
  dirs := D.circles
theorem toGaussCode_unlink (m : ℕ) :
    toGaussCode (OrientedDiagram.unlink m) = List.replicate m [] := by
  simp [toGaussCode, withDefaultBases, Gauss.visits, Gauss.traversals,
    Neuna.CombinatorialMaps.Traversal.starts,
    BasedDiagram.toGaussCode,
    OrientedDiagram.unlink, OrientedDiagram.freeCircleTotal,
    Neuna.Clean.Circle.count, Neuna.Clean.Circle.ofCount]

end Neuna.Representations.GaussDart
