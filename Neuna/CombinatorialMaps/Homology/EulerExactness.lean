module

public import Neuna.CombinatorialMaps.Homology.Boundary
public import Neuna.CombinatorialMaps.LinearAlgebra.Exactness
public import Neuna.CombinatorialMaps.Euler
/-!
Exactness of the cellular chain complex for spherical maps, including disconnected maps.
-/
@[expose] public section

namespace Neuna.CombinatorialMaps.Homology

open Neuna.GraphTheory
open Module

-- variable {n : ℕ}

/-- The first boundary operator has rank V - 1
    for a connected, nonempty map. -/
theorem finrank_range_boundary1 (M : Map4 n)
    (hn : 0 < n) (hc : Connected M) :
    finrank (ZMod 2) (LinearMap.range (boundary1 M))
      + 1 = n := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [boundary1, incidenceMap,
    Matrix.finrank_range_mulVecLin]
  simpa only [Fintype.card_fin] using
    incidenceRank_connected
      (primalGraph M) (primalGraph_connected M hc)

/-- The second boundary operator has rank F - 1
    for a connected, nonempty map. -/
theorem finrank_range_boundary2 (M : Map4 n)
    (hn : 0 < n) (hc : Connected M) :
    finrank (ZMod 2) (LinearMap.range (boundary2 M))
      + 1 = faceCount M := by
  let : Nonempty (Face M) :=
    ⟨faceIndex M (⟨0, hn⟩, 0)⟩
  rw [boundary2, incidenceTranspose,
    Matrix.finrank_range_mulVecLin,
    Matrix.rank_transpose]
  simpa only [card_Face] using
    incidenceRank_connected
      (dualGraph M) (dualGraph_connected M hc)

/-- The dimension of the edge chain space is 2n. -/
theorem finrank_C1 (M : Map4 n) :
    finrank (ZMod 2) (C1 M) = 2 * n := by
  change finrank (ZMod 2) (Edge M → ZMod 2) = 2 * n
  rw [Module.finrank_fintype_fun_eq_card, card_Edge]

/-- For either incidence matrix, a vector in the transpose kernel pulls
back to a dart labeling constant on graph components. -/
private theorem rank_bound (M : Map4 n) {V : Type} [Fintype V] [DecidableEq V]
    (G : EndpointGraph V (Edge M)) (π : Dart n → V) (hs : Function.Surjective π)
    (ht : ∀ e, G.tail e = π (edgeRep M e))
    (hh : ∀ e, G.head e = π (M.edge (edgeRep M e)))
    (hr : ∀ d, π (rotate d) = π d ∨ π (rotate d) = π (M.edge d)) :
    Fintype.card V ≤ (incidenceMatrix G).rank + graphComponentCount M := by
  classical
  let K := LinearMap.ker (incidenceTranspose G)
  have he (x : K) (d : Dart n) : x.val (π d) = x.val (π (M.edge d)) := by
    have h := (mem_ker_incidenceTranspose_iff G x.val).mp x.property (edgeIndex M d)
    rw [ht, hh] at h
    rcases edgeRep_cases M d with hd | hd
    · rwa [hd] at h
    · rw [hd, M.edge_involutive] at h
      exact h.symm
  let L : K →ₗ[ZMod 2] (GraphComponent M → ZMod 2) :=
    { toFun := fun x => Quot.lift (fun d => x.val (π d)) (by
        rintro d e (rfl | rfl)
        · exact he x d
        · rcases hr d with h | h
          · rw [h]
          · rw [h]; exact he x d)
      map_add' := by intro x y; funext q; exact Quot.inductionOn q fun _ => rfl
      map_smul' := by intro a x; funext q; exact Quot.inductionOn q fun _ => rfl }
  have hinj : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    funext v
    obtain ⟨d, rfl⟩ := hs v
    exact congrFun h (Quot.mk _ d)
  let := Fintype.ofFinite (GraphComponent M)
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hk
  have h := (incidenceTranspose G).finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at h
  unfold K incidenceTranspose at hk
  unfold incidenceTranspose at h
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose] at h
  unfold graphComponentCount
  omega

private theorem boundary_rank_bounds (M : Map4 n) :
    n ≤ finrank (ZMod 2) (LinearMap.range (boundary1 M)) + graphComponentCount M ∧
    faceCount M ≤ finrank (ZMod 2) (LinearMap.range (boundary2 M)) + graphComponentCount M := by
  rw [boundary1, incidenceMap, boundary2, incidenceTranspose,
    Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  constructor
  · simpa only [Fintype.card_fin] using rank_bound M (primalGraph M) Prod.fst
      (fun v => ⟨(v, 0), rfl⟩) (fun _ => rfl) (fun _ => rfl) (fun _ => Or.inl rfl)
  · simpa only [card_Face] using rank_bound M (dualGraph M) (faceIndex M)
      (faceIndex_surjective M) (fun _ => rfl) (fun _ => rfl)
      (fun d => Or.inr (faceIndex_rotate M d))

private theorem boundary_rank_sum_le (M : Map4 n) :
    finrank (ZMod 2) (LinearMap.range (boundary2 M)) +
    finrank (ZMod 2) (LinearMap.range (boundary1 M)) ≤ 2 * n := by
  have h := Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr (boundary1_comp_boundary2 M))
  have he := (boundary1 M).finrank_range_add_finrank_ker
  rw [finrank_C1] at he
  omega

/-- Every graph component contributes at most two to the Euler characteristic. -/
theorem _root_.Neuna.CombinatorialMaps.eulerChar_le (M : Map4 n) :
    eulerChar M ≤ 2 * (graphComponentCount M : ℤ) := by
  obtain ⟨h₁, h₂⟩ := boundary_rank_bounds M
  have h := boundary_rank_sum_le M
  rw [eulerChar_eq]
  omega

/-- The cellular chain complex of a planar map is exact at C1. -/
theorem range_boundary2_eq_ker_boundary1
    (M : Map4 n) (hp : IsPlanar M) :
    LinearMap.range (boundary2 M) = LinearMap.ker (boundary1 M) := by
  obtain ⟨h₁, h₂⟩ := boundary_rank_bounds M
  have h := boundary_rank_sum_le M
  rw [isPlanar_iff_faceCount] at hp
  apply Neuna.CombinatorialMaps.LinearAlgebra.range_eq_ker_of_finrank_add_eq
    (boundary2 M) (boundary1 M) (boundary1_comp_boundary2 M)
  rw [finrank_C1]
  omega

end Neuna.CombinatorialMaps.Homology
