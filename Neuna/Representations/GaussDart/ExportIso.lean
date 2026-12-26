/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.GroupTheory.Rebasing
public import Neuna.Representations.GaussDart.Export
public import Neuna.Representations.GaussDart.Equivalence

/-!
# Export respects oriented diagram isomorphisms

A dart isomorphism induces a permutation of positive labels. It transports
incoming cycles, up to reordering and changes of basepoint.
-/

public section

namespace Neuna.Representations.GaussDart

open Neuna.Clean

open Neuna.CombinatorialMaps

open Neuna Gauss Neuna.CombinatorialMaps.Traversal
open Neuna.Representations

variable {n m : ℕ} {D : OrientedDiagram n} {E : OrientedDiagram m}

namespace DiagramIso

variable (f : DiagramIso D E)

theorem vertex (d : Dart n) : (f.darts d).1 = (f.darts (d.1, 0)).1 := by
  obtain ⟨v, i⟩ := d
  have h (j : ZMod 4) : (f.darts (v, j+1)).1 = (f.darts (v, j)).1 :=
    by simpa only [rotate] using congrArg Prod.fst (f.rotation (v, j))
  have hall : ∀ j : ZMod 4, j = 0 ∨ j = 0+1 ∨ j = 0+1+1 ∨ j = 0+1+1+1 := by decide
  rcases hall i with rfl | rfl | rfl | rfl
  · rfl
  · exact h 0
  · exact (h _).trans (h 0)
  · exact (h _).trans ((h _).trans (h 0))

def vertices : Fin n ≃ Fin m where
  toFun v := (f.darts (v, 0)).1
  invFun w := (f.darts.symm (w, 0)).1
  left_inv v := (f.symm.vertex (f.darts (v, 0))).symm.trans
    (congrArg Prod.fst (f.darts.symm_apply_apply (v, 0)))
  right_inv w := (f.vertex (f.darts.symm (w, 0))).symm.trans
    (congrArg Prod.fst (f.darts.apply_symm_apply (w, 0)))

private def positiveLabels (k : ℕ) : Fin k ≃ {i : ℕ // 0 < i ∧ i ≤ k} where
  toFun v := ⟨v.val+1, by omega⟩
  invFun i := ⟨i.val-1, by omega⟩
  left_inv _ := rfl
  right_inv i := Subtype.ext (by dsimp; omega)

theorem label_perm : ∃ r : Equiv.Perm ℕ, r 0 = 0 ∧
    ∀ d, r (d.1.val + 1) = (f.darts d).1.val + 1 := by
  have h : n = m := by simpa using Fintype.card_congr f.vertices
  subst m
  refine ⟨Equiv.Perm.extendDomain f.vertices (positiveLabels n),
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp), fun d => ?_⟩
  rw [f.vertex d]
  exact Equiv.Perm.extendDomain_apply_image f.vertices (positiveLabels n) d.1

private theorem sign_at {A : OrientedDiagram n} (d : Dart n)
    (hi : A.incoming d = true) (ho : isOver A d = true) :
    crossingSign A d.1 = if A.incoming (rotate d) then .negative else .positive := by
  obtain ⟨v, i⟩ := d
  have hall : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hall i with rfl | rfl | rfl | rfl
  · have h : A.over v = true := by simpa [isOver] using ho
    simp [crossingSign, hi, h]
  · have h : A.over v = false := by
      cases he : A.over v <;> first | rfl | simp only [isOver, he] at ho; contradiction
    simp [crossingSign, hi, h]
  · have h : A.over v = true := by simpa [isOver] using ho
    have hz : A.incoming (v, 0) = false := by
      change A.incoming (opposite (v, 0)) = true at hi
      simpa [A.consistent.2] using hi
    simp only [crossingSign, h, hz, ↓reduceIte, Bool.false_eq_true]
    rfl
  · have h : A.over v = false := by
      cases he : A.over v <;> first | rfl | simp only [isOver, he] at ho; contradiction
    have hz : A.incoming (v, 1) = false := by
      change A.incoming (opposite (v, 1)) = true at hi
      simpa [A.consistent.2] using hi
    simp only [crossingSign, h, hz, ↓reduceIte, Bool.false_eq_true]
    rfl

theorem sign (d : Dart n) : crossingSign D d.1 = crossingSign E (f.darts d).1 := by
  obtain ⟨a, hv, hi, ho⟩ : ∃ a : Dart n, a.1 = d.1 ∧ D.incoming a = true ∧ isOver D a = true := by
    rcases pair_strands D d.1 with ⟨h₀, h₁⟩
    cases h : D.over d.1
    · exact ⟨_, enter_vertex D (d.1, 1), enter_incoming D _, h₁.trans (by rw [h]; rfl)⟩
    · exact ⟨_, enter_vertex D (d.1, 0), enter_incoming D _, h₀.trans h⟩
  have he : (f.darts d).1 = (f.darts a).1 := by rw [f.vertex d, f.vertex a, hv]
  rw [he, ← hv, sign_at a hi ho, sign_at (f.darts a) ((f.orientation a).symm.trans hi)
    ((f.strand a).symm.trans ho), f.orientation, f.rotation]

end DiagramIso

private def reps (A : OrientedDiagram n) :=
  starts (incomingPerm A) (2 * n) [] (visits A)

private def readDart (A : OrientedDiagram n) (d : Dart n) :=
  (withDefaultBases A).read d

private noncomputable def component (A : OrientedDiagram n) (d : Dart n) :=
  (cycle (incomingPerm A) d).map (readDart A)

private theorem export_eq (A : OrientedDiagram n) :
    toGaussCode A = (reps A).map (component A) ++ List.replicate A.freeCircleTotal [] := by
  simp only [toGaussCode, BasedDiagram.toGaussCode, withDefaultBases, traversals, List.map_append,
    List.map_replicate, List.map_map]
  congr 1
  apply List.map_inj_left.mpr
  intro d hd
  have hv := starts_subset _ _ _ _ hd
  simp only [Function.comp_apply, orbit_eq_cycle A hv, BasedDiagram.walk_eq, length_cycle]
  rfl

private theorem reps_match (f : DiagramIso D E) :
    ∃ zs, zs.Perm (reps E) ∧
      List.Forall₂ (fun a b => (incomingPerm E).SameCycle (f.darts a) b) (reps D) zs := by
  have h : ((visits D).map f.darts).Perm (visits E) := by
    apply (List.perm_ext_iff_of_nodup ((visits_nodup D).map f.darts.injective)
      (visits_nodup E)).mpr
    intro x
    obtain ⟨d, rfl⟩ := f.darts.surjective x
    rw [List.mem_map_of_injective f.darts.injective, mem_visits, mem_visits, f.orientation]
  have hp := ((traversal_perm D).map f.darts).trans (h.trans (traversal_perm E).symm)
  have he : ((reps D).map f.darts).flatMap (cycle (incomingPerm E)) =
      ((reps D).flatMap (cycle (incomingPerm D))).map f.darts := by
    rw [List.flatMap_map, List.map_flatMap]
    simp only [cycle_map (incomingPerm D) (incomingPerm E) f.darts.injective f.next]
  have hp' : (((reps D).map f.darts).flatMap (cycle (incomingPerm E))).Perm
      ((reps E).flatMap (cycle (incomingPerm E))) := by
    rw [he]
    exact hp
  have hn := (traversal_perm E).nodup_iff.mpr (visits_nodup E)
  obtain ⟨zs, hz, hr⟩ := match_cycles _ (hp'.nodup_iff.mpr hn) hp'
  exact ⟨zs, hz, List.forall₂_map_left_iff.mp hr⟩

private theorem append_circles {xs ys : Diagram} (m : ℕ)
    (h : List.Forall₂ List.IsRotated xs ys) :
    List.Forall₂ List.IsRotated (xs ++ List.replicate m []) (ys ++ List.replicate m []) := by
  induction h with
  | nil => exact List.forall₂_same.mpr (fun _ _ => List.IsRotated.refl _)
  | cons h _ ih => exact .cons h ih

theorem DiagramIso.export_match (f : DiagramIso D E) :
    ∃ (r : Equiv.Perm ℕ) (Z : Diagram), r 0 = 0 ∧ Z.Perm (toGaussCode E) ∧
      List.Forall₂ List.IsRotated (relabel r (toGaussCode D)) Z := by
  obtain ⟨r, hz, hr⟩ := f.label_perm
  obtain ⟨zs, hp, hm⟩ := reps_match f
  refine ⟨r, zs.map (component E) ++ List.replicate E.freeCircleTotal [], hz, ?_, ?_⟩
  · rw [export_eq]
    exact (hp.map _).append_right _
  have he (d : Dart n) : relabelEncounter r (readDart D d) = readDart E (f.darts d) := by
    simp only [readDart, BasedDiagram.read, withDefaultBases, relabelEncounter,
      hr, f.strand, f.sign]
    rfl
  rw [export_eq, relabel, List.map_append, List.map_replicate, List.map_nil, f.circles]
  apply append_circles
  rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply hm.imp
  intro a b hab
  simp only [Function.comp_apply, component, List.map_map]
  have he' : relabelEncounter r ∘ readDart D = readDart E ∘ f.darts := funext he
  rw [he', ← List.map_map, cycle_map (incomingPerm D) (incomingPerm E) f.darts.injective f.next]
  exact ((isRotated_iff _).mpr hab).map _

/-- Export with the proof that the code is structurally valid. -/
def exportCode (A : LinkDiagram) : ValidCode :=
  ⟨toGaussCode A.val.2, (toGaussCode_wellFormed_iff _).mpr A.property⟩

private theorem valid_perm {X Y : Diagram} (h : X.Perm Y) (hy : WellFormed Y) :
    WellFormed X := by
  refine ⟨fun he => hy.1 ((he ▸ h : ([] : Diagram).Perm Y).symm.eq_nil), ?_⟩
  intro e he
  have hp : (encounters X).Perm (encounters Y) := h.flatten
  rw [hp.countP_eq, hp.mem_iff]
  exact hy.2 e (hp.mem_iff.mp he)

theorem exportCode_respects {A B : LinkDiagram} (h : diagramSetoid.r A B) :
    gaussSetoid.r (exportCode A) (exportCode B) := by
  obtain ⟨f⟩ := h
  obtain ⟨r, Z, hz, hp, hr⟩ := f.export_match
  have hw := (exportCode A).property
  have hpos : ∀ k ∈ labels (exportCode A).val, 0 < r k := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact Nat.pos_of_ne_zero (fun h' =>
      (hw.2 e he).1.ne' (r.injective (h'.trans hz.symm)))
  let R : ValidCode := ⟨_, relabel_wellFormed hw r hpos (fun _ _ _ _ he => r.injective he)⟩
  let W : ValidCode := ⟨Z, valid_perm hp (exportCode B).property⟩
  exact Relation.EqvGen.trans _ R _ (.rel _ _ (.rename _ _ r hz rfl))
    (.trans _ W _ (.rel _ _ (.rebase _ _ hr)) (.rel _ _ (.reorder _ _ hp)))

/-- Export descends to diagrams modulo isomorphism. -/
def exportQuotient : Quotient diagramSetoid → Quotient gaussSetoid :=
  Quotient.map exportCode (fun _ _ => exportCode_respects)

end Neuna.Representations.GaussDart
