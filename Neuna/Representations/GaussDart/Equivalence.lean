/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussDart.Basic

/-!
# Changes of coordinates for oriented diagrams and signed Gauss codes

The intended correspondence forgets component order as well as the choice
of first encounter. Neither relation includes Reidemeister moves.
-/

@[expose] public section

namespace Neuna.Representations.GaussDart

open Neuna.Clean

open Neuna.CombinatorialMaps
open Neuna.Representations

/-- A dart bijection commuting with rotation maps each vertex to a vertex
and permits cyclic changes of its local port frame. Reflections are excluded. -/
structure DiagramIso (D : OrientedDiagram n) (E : OrientedDiagram m) where
  darts : Dart n ≃ Dart m
  edge : ∀ d, darts (D.edge d) = E.edge (darts d)
  rotation : ∀ d, darts (rotate d) = rotate (darts d)
  orientation : ∀ d, D.incoming d = E.incoming (darts d)
  strand : ∀ d, isOver D d = isOver E (darts d)
  circles : D.freeCircleTotal = E.freeCircleTotal

namespace DiagramIso

variable {D : OrientedDiagram n} {E : OrientedDiagram m} {F : OrientedDiagram k}

def refl (A : OrientedDiagram n) : DiagramIso A A :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

def symm (f : DiagramIso D E) : DiagramIso E D where
  darts := f.darts.symm
  edge d := by apply f.darts.injective; rw [Equiv.apply_symm_apply, f.edge, Equiv.apply_symm_apply]
  rotation d := by
    apply f.darts.injective
    rw [Equiv.apply_symm_apply, f.rotation, Equiv.apply_symm_apply]
  orientation d := by rw [f.orientation, Equiv.apply_symm_apply]
  strand d := by rw [f.strand, Equiv.apply_symm_apply]
  circles := f.circles.symm

def trans (f : DiagramIso D E) (g : DiagramIso E F) : DiagramIso D F where
  darts := f.darts.trans g.darts
  edge d := by simp only [Equiv.trans_apply, f.edge, g.edge]
  rotation d := by simp only [Equiv.trans_apply, f.rotation, g.rotation]
  orientation d := (f.orientation d).trans (g.orientation _)
  strand d := (f.strand d).trans (g.strand _)
  circles := f.circles.trans g.circles

theorem next (f : DiagramIso D E) (d : Dart n) :
    f.darts (nextIncoming D d) = nextIncoming E (f.darts d) := by
  have h {k : ℕ} (x : Dart k) : opposite x = rotate (rotate x) := by
    rcases x with ⟨v, i⟩
    change (v, i + 2) = (v, i + 1 + 1)
    congr 1
    ring
  rw [nextIncoming, nextIncoming, f.edge, h, h, f.rotation, f.rotation]

end DiagramIso

/-- Well-formed codes include at least one component, possibly an empty circle. -/
abbrev ValidCode :=
  {D : Neuna.Representations.Diagram // Neuna.Representations.WellFormed D}

/-- Elementary representation changes preserve orientation and signed strand data. -/
inductive CodeChange : ValidCode → ValidCode → Prop where
  | rename (D E : ValidCode) (p : Equiv.Perm ℕ) (zero : p 0 = 0)
      (h : Neuna.Representations.relabel p D.val = E.val) : CodeChange D E
  | reorder (D E : ValidCode) (h : D.val.Perm E.val) : CodeChange D E
  | rebase (D E : ValidCode) (h : List.Forall₂ List.IsRotated D.val E.val) : CodeChange D E

def gaussSetoid : Setoid ValidCode where
  r := Relation.EqvGen CodeChange
  iseqv := Relation.EqvGen.equivalence _

/-- Exclude precisely the empty map with no crossing-free circles. -/
abbrev LinkDiagram := {A : Σ n, OrientedDiagram n // 0 < A.1 ∨ 0 < A.2.freeCircleTotal}

def diagramSetoid : Setoid LinkDiagram where
  r D E := Nonempty (DiagramIso D.val.2 E.val.2)
  iseqv := ⟨fun _ => ⟨DiagramIso.refl _⟩, fun ⟨f⟩ => ⟨f.symm⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

end Neuna.Representations.GaussDart
