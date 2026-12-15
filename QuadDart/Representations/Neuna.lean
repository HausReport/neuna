module

public import QuadDart.OrientedDiagram
public import QuadDart.GroupTheory.Traversal
public import Neuna.GaussCode

/-!
# Signed Gauss codes and oriented darts

An imported crossing has incoming overpass at port 0. The incoming underpass
is one counterclockwise step away for a positive crossing, clockwise for a
negative one. This fixes a local frame without imposing planarity.

The ordered traversal descriptions retain starting points and empty slots.
Only the map supplies the successive encounters, their roles and signs.
-/

@[expose] public section

namespace QuadDart.Representations

open Neuna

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
def BasedDiagram.toNeuna (B : BasedDiagram) : Diagram :=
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
      freeCircles := cs.count []
    }
  else none

def candidate (D : Diagram) : Option BasedDiagram := do
  let labels := ((encounters D).map Encounter.crossing).eraseDups
  let cs ← D.mapM (List.mapM (locate labels))
  let A ← assemble cs
  return ⟨labels.length, A, labels.get, cs.map slot⟩

end Gauss

/-- A successful import certifies structural validity and exact reconstruction.
Completeness for all well-formed codes is a separate obligation. -/
def fromNeuna (D : Diagram) : Option BasedDiagram := do
  guard (wellFormedCheck D)
  let B ← Gauss.candidate D
  guard (B.toNeuna == D)
  return B

theorem fromNeuna_sound {D : Diagram} {B : BasedDiagram} (h : fromNeuna D = some B) :
    WellFormed D ∧ B.toNeuna = D := by
  unfold fromNeuna at h
  cases hw : wellFormedCheck D with
  | false => simp [hw] at h
  | true =>
    refine ⟨(wellFormedCheck_eq_true_iff D).mp hw, ?_⟩
    cases hc : Gauss.candidate D with
    | none => simp [hw, hc] at h
    | some A =>
      by_cases he : A.toNeuna = D
      · have hab : A = B := by simpa [hw, hc, he] using h
        exact hab ▸ he
      · simp [hw, hc, he] at h

theorem fromNeuna_injective {D E : Diagram} {B : BasedDiagram}
    (hd : fromNeuna D = some B) (he : fromNeuna E = some B) : D = E :=
  (fromNeuna_sound hd).2.symm.trans (fromNeuna_sound he).2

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
  QuadDart.Traversal.bounded (incomingPerm D) start

/-- Pick the first unvisited incoming dart of each strand. -/
def traversals (D : OrientedDiagram n) (seen ds : List (Dart n)) :
    List (Option (Traversal n)) :=
  (QuadDart.Traversal.starts (incomingPerm D) (2 * n) seen ds).map fun d =>
    some ⟨d, (orbit D d (2 * n) d).length⟩

end Gauss

/-- Supply fresh labels and basepoints, placing crossing-free circles last.
The empty map with no circles exports to the raw empty list. -/
def withDefaultBases (D : OrientedDiagram n) : BasedDiagram :=
  ⟨n, D, fun v => v.val + 1,
    Gauss.traversals D [] (Gauss.visits D) ++ List.replicate D.freeCircles none⟩

def toNeuna (D : OrientedDiagram n) : Diagram :=
  (withDefaultBases D).toNeuna

theorem toNeuna_unlink (m : ℕ) : toNeuna (OrientedDiagram.unlink m) = List.replicate m [] := by
  simp [toNeuna, withDefaultBases, Gauss.visits, Gauss.traversals, QuadDart.Traversal.starts,
    BasedDiagram.toNeuna,
    OrientedDiagram.unlink]

end QuadDart.Representations
