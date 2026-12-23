/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.RotationMapSearch

/-! Finite occupied-edge counts and connected saturation for rotation maps.
These facts concern dart incidences, retaining loops and parallel edges. -/

@[expose] public section
namespace Neuna.CombinatorialMaps.RotationMap
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Choosing either end of an edge recovers the same unordered incidence pair. -/
theorem edge_of_eq_of_mem (M : RotationMap D) {d e : D} (h : e ∈ M.edgeOf d) :
    M.edgeOf e = M.edgeOf d := by
  simp only [edgeOf, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · rfl
  · change {M.edge d, M.edge (M.edge d)} = {d, M.edge d}
    rw [M.edge_involutive]
    exact Finset.pair_comm _ _

/-- Two distinct dart-labeled edges have disjoint incidence sets. -/
theorem edges_pairwise_disjoint (M : RotationMap D) :
    (M.edges : Set (Finset D)).PairwiseDisjoint id := by
  intro a ha b hb hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hb
  exact hne ((M.edge_of_eq_of_mem hx).symm.trans (M.edge_of_eq_of_mem hy))

/-- Every occupied dart belongs to exactly one edge incidence pair. -/
theorem edges_biUnion (M : RotationMap D) : M.edges.biUnion id = Finset.univ := by
  ext d
  constructor
  · intro _; exact Finset.mem_univ d
  · intro _
    exact Finset.mem_biUnion.mpr ⟨M.edgeOf d,
      Finset.mem_image_of_mem _ (Finset.mem_univ d), by simp [edgeOf]⟩

/-- A fixed-point-free edge involution partitions the dart carrier into pairs. -/
theorem card_darts_eq_twice_edge_count (M : RotationMap D) :
    Fintype.card D = 2 * M.edgeCount := by
  have h := Finset.card_biUnion M.edges_pairwise_disjoint
  rw [M.edges_biUnion] at h
  have hs : ∑ e ∈ M.edges, e.card = 2 * M.edges.card := by
    calc
      _ = ∑ _e ∈ M.edges, 2 := by
        apply Finset.sum_congr rfl
        intro e he
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
        exact M.edgeOf_card d
      _ = _ := by simp [Nat.mul_comm]
  simp only [Finset.card_univ, id_eq] at h
  rw [hs] at h
  exact h

/-- Connected nonempty maps have exactly one component under the certified search. -/
theorem search_component_count_eq_one (M : RotationMap D) [Nonempty D] (h : M.Connected) :
    Search.componentCount M = 1 := by
  have hc (d : D) : Search.close M {d} = Finset.univ := by
    ext e
    rw [Search.mem_close]
    exact ⟨fun _ => Finset.mem_univ _, fun _ => h d e⟩
  have he : Search.components M = {Finset.univ} := by
    ext c
    constructor
    · intro hi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hi
      simp only [hc, Finset.mem_singleton]
    · intro hi
      obtain ⟨d⟩ := ‹Nonempty D›
      rw [Finset.mem_singleton] at hi
      subst c
      exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, hc d⟩
  rw [Search.componentCount, he, Finset.card_singleton]

/-- Two face anchors determine the same boundary orbit precisely when they share a cycle. -/
theorem face_of_eq_iff (M : RotationMap D) (d e : D) :
    M.faceOf d = M.faceOf e ↔ M.facePerm.SameCycle d e :=
  M.dual.vertexOf_eq_iff d e

/-- Membership in a face is membership in its facial permutation orbit. -/
@[simp] theorem mem_face_of (M : RotationMap D) (d e : D) :
    e ∈ M.faceOf d ↔ M.facePerm.SameCycle d e := by simp [faceOf]

/-- Advancing the facial walk does not change its face. -/
@[simp] theorem face_of_face_perm (M : RotationMap D) (d : D) :
    M.faceOf (M.facePerm d) = M.faceOf d :=
  (M.face_of_eq_iff _ _).mpr ((Equiv.Perm.SameCycle.refl _ _).apply_right.symm)

/-- Count rotation orbits using a complete label set with chosen representative darts. -/
theorem vertex_count_eq_card_of_labels {L : Type*} [Fintype L] (M : RotationMap D)
    (label : D → L) (rep : L → D) (hr : ∀ x, label (rep x) = x)
    (hc : ∀ d e, M.rotation.SameCycle d e ↔ label d = label e) :
    M.vertexCount = Fintype.card L := by
  let equiv : L ≃ M.Vertex := Equiv.ofBijective
    (fun x => ⟨M.vertexOf (rep x), M.vertexOf_mem_vertices (rep x)⟩) (by
      constructor
      · intro x y h
        have he := (M.vertexOf_eq_iff _ _).mp (congrArg Subtype.val h)
        simpa only [hr] using (hc _ _).mp he
      · rintro ⟨v, hv⟩
        obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hv
        refine ⟨label d, Subtype.ext ?_⟩
        change M.vertexOf (rep (label d)) = v
        rw [← hd]
        exact (M.vertexOf_eq_iff _ _).mpr ((hc _ _).mpr (hr _)))
  have h := Fintype.card_congr equiv
  simpa [vertexCount, Vertex] using h.symm

end Neuna.CombinatorialMaps.RotationMap

namespace Neuna.CombinatorialMaps.RotationMap
variable {D : Type*} [Fintype D]

/-- Rotation-cycle membership gives occupied graph connectivity. -/
theorem connected_of_rotation_cycle (M : RotationMap D) {d e : D}
    (h : M.rotation.SameCycle d e) : M.sameGraphComponent d e := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    simpa [pow_succ', Equiv.Perm.mul_apply, sameGraphComponent] using
      Relation.EqvGen.trans _ _ _ ih (.rel _ _ (Or.inr rfl))

end Neuna.CombinatorialMaps.RotationMap
