/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussDart.Wiring
public import Neuna.Representations.GaussDart.Circles

/-!
# Completeness of signed Gauss code import

Each label contributes a two-element fiber. Its local ports determine the
orientation, and the cyclic wiring determines the complete based traversal.
-/

public section

namespace Neuna.Representations.GaussDart

open Neuna.Clean

open Neuna.CombinatorialMaps

open Neuna Gauss Neuna.CombinatorialMaps.Traversal
open Neuna.Representations

private theorem distinct_labels (xs : List ℕ) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, distinct_labels _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem mapM_some {α β : Type} {xs : List α} {g : α → Option β} {f : α → β}
    (h : ∀ x ∈ xs, g x = some (f x)) : xs.mapM g = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

namespace Gauss

variable {X : Diagram} {n : ℕ} {L : Fin n → ℕ} {g : Encounter → Dart n}

private theorem mate_fiber (hw : WellFormed X) {e} (he : e ∈ encounters X) :
    ((encounters X).filter (fun a => decide (a.crossing = e.crossing))).Perm [e, e.mate] := by
  obtain ⟨_, hc, hm⟩ := hw.2 e he
  have hn : [e, e.mate].Nodup := by
    rcases e with ⟨k, s, t⟩
    cases s <;> simp [Encounter.mate, Strand.other]
  apply List.Perm.symm
  apply (hn.subperm ?_).perm_of_length_le
  · rw [← List.countP_eq_length_filter, hc]; exact le_rfl
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_filter.mpr ⟨he, by simp⟩
    · exact List.mem_filter.mpr ⟨hm, by simp [Encounter.mate]⟩

private def underPort : Sign → ZMod 4
  | .positive => 3
  | .negative => 1

private theorem local_pairs (hw : WellFormed X) (hl : Function.Injective L)
    (hg : ∀ e ∈ encounters X, L (g e).1 = e.crossing ∧ (g e).2 = port e)
    {e} (he : e ∈ encounters X) :
    (((encounters X).map g).filter (fun d => decide (d.1 = (g e).1))).Perm
      [((g e).1, 0), ((g e).1, underPort e.sign)] := by
  have hf : (encounters X).filter ((fun d : Dart n => decide (d.1 = (g e).1)) ∘ g) =
      (encounters X).filter (fun a => decide (a.crossing = e.crossing)) := by
    apply List.filter_congr
    intro a ha
    simp only [Function.comp_apply, ← (hg a ha).1, ← (hg e he).1, hl.eq_iff]
  rw [List.filter_map, hf]
  apply ((mate_fiber hw he).map g).trans
  have hm := (hw.2 e he).2.2
  have h₁ : g e = ((g e).1, port e) := Prod.ext rfl (hg e he).2
  have h₂ : g e.mate = ((g e).1, port e.mate) :=
    Prod.ext (hl ((hg _ hm).1.trans (hg _ he).1.symm)) (hg _ hm).2
  simp only [List.map_cons, List.map_nil]
  conv => lhs; rw [h₂, h₁]
  rcases e with ⟨k, s, t⟩
  cases s <;> cases t <;> first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _

private theorem transversal (hw : WellFormed X) (hl : Function.Injective L)
    (hg : ∀ e ∈ encounters X, L (g e).1 = e.crossing ∧ (g e).2 = port e)
    (hs : ∀ v, L v ∈ labels X) : Transversal (X.map (List.map g)) := by
  have hf (v : Fin n) : ∃ s, (((encounters X).map g).filter
      (fun d => decide (d.1 = v))).Perm [(v, 0), (v, underPort s)] := by
    obtain ⟨e, he, hv⟩ := List.mem_map.mp (hs v)
    have h := local_pairs hw hl hg he
    rw [hl ((hg e he).1.trans hv)] at h
    exact ⟨e.sign, h⟩
  unfold Transversal
  rw [← List.map_flatten]
  change ((encounters X).map g).Nodup ∧ _
  constructor
  · apply List.nodup_iff_count_le_one.mpr
    rintro ⟨v, i⟩
    obtain ⟨s, hp⟩ := hf v
    have hn : ([(v, 0), (v, underPort s)] : List (Dart n)).Nodup := by
      have h : (0 : ZMod 4) ≠ underPort s := by cases s <;> decide
      simp [h]
    have hc := List.nodup_iff_count_le_one.mp (hp.nodup_iff.mpr hn) (v, i)
    rwa [List.count_filter (by simp)] at hc
  · rintro ⟨v, i⟩
    obtain ⟨s, hp⟩ := hf v
    have hm (j : ZMod 4) : (v, j) ∈ (encounters X).map g ↔ j = 0 ∨ j = underPort s := by
      simpa using (hp.mem_iff (a := (v, j)))
    change (v, i+2) ∈ (encounters X).map g ↔ (v, i) ∉ (encounters X).map g
    rw [hm, hm]
    revert i
    cases s <;> decide

private theorem read_located (hw : WellFormed X) (hl : Function.Injective L)
    (hg : ∀ e ∈ encounters X, L (g e).1 = e.crossing ∧ (g e).2 = port e)
    (D : OrientedDiagram n) (ho : ∀ v, D.over v = true)
    (hi : ∀ d, D.incoming d = true ↔ d ∈ (encounters X).map g)
    (slots : List (Option (Traversal n))) (e : Encounter) (he : e ∈ encounters X) :
    (BasedDiagram.mk n D L slots).read (g e) = e := by
  have hp := local_pairs hw hl hg he
  have hm (j : ZMod 4) :
      D.incoming ((g e).1, j) = true ↔ j = 0 ∨ j = underPort e.sign := by
    rw [hi]
    simpa using (hp.mem_iff (a := ((g e).1, j)))
  have hz := (hm 0).mpr (Or.inl rfl)
  have hsign : crossingSign D (g e).1 = e.sign := by
    simp only [crossingSign, ho, ↓reduceIte, hz, rotate, zero_add, hm]
    cases e.sign <;> rfl
  have hrole : (if isOver D (g e) then Strand.over else .under) = e.strand := by
    rw [isOver, ho, (hg e he).2]
    rcases e with ⟨k, s, t⟩
    cases s <;> cases t <;> rfl
  simp only [BasedDiagram.read, (hg e he).1, hrole, hsign]

private theorem reconstruct (hw : WellFormed X) (hl : Function.Injective L)
    (hg : ∀ e ∈ encounters X, L (g e).1 = e.crossing ∧ (g e).2 = port e)
    (hs : ∀ v, L v ∈ labels X) :
    ∃ D, assemble (X.map (List.map g)) = some D ∧
      (BasedDiagram.mk n D L ((X.map (List.map g)).map slot)).toGaussCode = X := by
  let cs := X.map (List.map g)
  have ht := transversal hw hl hg hs
  obtain ⟨D, ha, hedge⟩ := assemble_exists ht
  have hfields : (∀ v, D.over v = true) ∧
      ∀ d, D.incoming d = true ↔ d ∈ (encounters X).map g := by
    unfold assemble at ha
    dsimp only at ha
    split at ha
    · cases ha
      simp [encounters, List.map_flatten]
    · contradiction
  refine ⟨D, ha, ?_⟩
  let B := BasedDiagram.mk n D L (cs.map slot)
  change B.toGaussCode = X
  rw [BasedDiagram.toGaussCode]
  change ((X.map (List.map g)).map slot).map _ = X
  rw [List.map_map, List.map_map]
  conv => rhs; rw [← List.map_id X]
  apply List.map_inj_left.mpr
  intro c hc
  cases c with
  | nil => rfl
  | cons e es =>
    have hm : g e :: es.map g ∈ cs :=
      List.mem_map.mpr ⟨e :: es, hc, rfl⟩
    have he := recover_cycle ht.1 D hedge hm
    have hwlk : walk (incomingPerm D) (es.map g).length.succ (g e) = g e :: es.map g := by
      rw [show (es.map g).length.succ = Function.minimalPeriod (incomingPerm D) (g e) by
        rw [← length_cycle, he]; rfl]
      exact he
    change B.walk (es.map g).length.succ (g e) = e :: es
    rw [BasedDiagram.walk_eq]
    change (walk (incomingPerm D) _ _).map B.read = _
    rw [hwlk, ← List.map_cons, List.map_map]
    conv => rhs; rw [← List.map_id (e :: es)]
    exact List.map_inj_left.mpr (fun a ha' =>
      read_located hw hl hg D hfields.1 hfields.2 _ a (List.mem_flatten.mpr ⟨_, hc, ha'⟩))

end Gauss
private theorem candidate_complete {X : Diagram} (hw : WellFormed X)
    (L : List ℕ) (hl : L = (labels X).eraseDups) (hn : 0 < L.length) :
    ∃ B, candidate X = some B ∧ B.toGaussCode = X := by
  let g (e : Encounter) : Dart L.length :=
    (locate L e).getD (⟨0, hn⟩, 0)
  have hloc (e) (he : e ∈ encounters X) :
      locate L e = some (g e) ∧ L.get (g e).1 = e.crossing ∧ (g e).2 = port e := by
    have h : L.idxOf e.crossing < L.length :=
      List.idxOf_lt_length_iff.mpr (by
        rw [hl, List.mem_eraseDups]
        exact List.mem_map.mpr ⟨e, he, rfl⟩)
    simp only [g, locate, dite_eq_left h, Option.getD_some]
    exact ⟨trivial, List.idxOf_get h, trivial⟩
  have hi : Function.Injective L.get := by
    have hd : L.Nodup := hl.symm ▸ distinct_labels (labels X)
    exact fun _ _ he => hd.get_inj_iff.mp he
  have hs (v) : L.get v ∈ labels X := by
    have hm := L.get_mem v
    exact List.mem_eraseDups.mp (hl ▸ hm : L.get v ∈ (labels X).eraseDups)
  obtain ⟨D, ha, he⟩ := Gauss.reconstruct hw hi (fun e h => (hloc e h).2) hs
  have hm : X.mapM (List.mapM (locate L)) = some (X.map (List.map g)) :=
    mapM_some (fun c hc => mapM_some (fun e h =>
      (hloc e (List.mem_flatten.mpr ⟨_, hc, h⟩)).1))
  refine ⟨_, ?_, he⟩
  unfold candidate
  change (do
    let cs ← X.mapM (List.mapM (locate (labels X).eraseDups))
    let A ← assemble cs
    pure (BasedDiagram.mk _ A (labels X).eraseDups.get (cs.map slot))) = _
  rw [← hl, hm]
  simp [ha]

/-- All structurally valid Gauss codes import successfully, including arbitrary
positive labels, singleton components and any number of empty slots. -/
theorem fromGaussCode_complete {X : Diagram} (hw : WellFormed X) :
    ∃ B, fromGaussCode X = some B := by
  by_cases hn : 0 < (labels X).eraseDups.length
  · obtain ⟨B, hb, he⟩ := candidate_complete hw _ rfl hn
    refine ⟨B, ?_⟩
    have hcheck := (wellFormedCheck_eq_true_iff X).mpr hw
    simp [fromGaussCode, hcheck, hb, he]
  · have hx : X = unlink X.length := by
      have hem : (labels X).eraseDups = [] := List.length_eq_zero_iff.mp (by omega)
      have hnil : ∀ c ∈ X, c = [] := by
        intro c hc
        by_contra h
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
        have hm : e.crossing ∈ (labels X).eraseDups := List.mem_eraseDups.mpr
          (List.mem_map.mpr ⟨e, List.mem_flatten.mpr ⟨_, hc, he⟩, rfl⟩)
        rw [hem] at hm
        contradiction
      exact List.eq_replicate_iff.mpr ⟨rfl, hnil⟩
    obtain ⟨B, hb, _⟩ := import_unlink X.length (List.length_pos_iff.mpr hw.1)
    exact ⟨B, by rw [hx]; exact hb⟩

theorem fromGaussCode_iff (X : Diagram) : (∃ B, fromGaussCode X = some B) ↔ WellFormed X :=
  ⟨fun ⟨_, h⟩ => (fromGaussCode_sound h).1, fromGaussCode_complete⟩

end Neuna.Representations.GaussDart
