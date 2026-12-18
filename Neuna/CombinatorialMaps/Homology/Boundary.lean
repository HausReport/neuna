module

public import Neuna.CombinatorialMaps.Duality
/-!
  Boundary operators for 4-valent combinatorial maps.
 -/
@[expose] public section

namespace Neuna.CombinatorialMaps.Homology

open Neuna.GraphTheory
open Module
open scoped BigOperators

/-- Vertex chains over F₂. -/
abbrev C0 (n : ℕ) := Fin n → ZMod 2

/-- Edge chains over F₂. -/
abbrev C1 (M : Map4 n) := Edge M → ZMod 2

/-- Face chains over F₂. -/
abbrev C2 (M : Map4 n) := Face M → ZMod 2

/-- The edge-to-vertex boundary operator. -/
noncomputable def boundary1 (M : Map4 n) :
    C1 M →ₗ[ZMod 2] C0 n :=
  incidenceMap (primalGraph M)

/-- The face-to-edge boundary operator. -/
noncomputable def boundary2 (M : Map4 n) :
    C2 M →ₗ[ZMod 2] C1 M :=
  incidenceTranspose (dualGraph M)

theorem edgeIndex_edge (M : Map4 n) (d : Dart n) :
    edgeIndex M (M.edge d) = edgeIndex M d := by
  apply Subtype.ext
  exact edgeOf_edge M d

theorem edgeIndex_edgeRep (M : Map4 n) (e : Edge M) :
    edgeIndex M (edgeRep M e) = e := by
  apply Subtype.ext
  exact edgeOf_edgeRep M e

/-- The boundary coefficient of an edge is the sum
    of the coefficients of its two incident faces. -/
theorem boundary2_apply (M : Map4 n)
    (c : C2 M) (d : Dart n) :
    boundary2 M c (edgeIndex M d) =
      c (faceIndex M d) +
      c (faceIndex M (M.edge d)) := by
  unfold boundary2
  rw [incidenceTranspose_apply]
  rcases edgeRep_cases M d with h | h
  · simp only [dualGraph, h]
  · simp only [dualGraph, h, M.edge_involutive d,
      add_comm]

/-- The boundary coefficient at a vertex is the
    sum of the edge coefficients at its four ports. -/
theorem boundary1_apply (M : Map4 n)
    (x : C1 M) (v : Fin n) :
    boundary1 M x v =
      ∑ i : ZMod 4, x (edgeIndex M (v, i)) := by
  change Matrix.mulVec
    (incidenceMatrix (primalGraph M)) x v = _
  rw [Matrix.mulVec_apply_eq_sum]
  calc
    _ = ∑ e : Edge M,
          ((if (edgeRep M e).1 = v
            then x (edgeIndex M (edgeRep M e))
            else 0) +
           (if (M.edge (edgeRep M e)).1 = v
            then x (edgeIndex M (M.edge (edgeRep M e)))
            else 0)) := by
              apply Finset.sum_congr rfl
              intro e he
              simp only [incidenceMatrix, primalGraph, add_mul,
                edgeIndex_edge, edgeIndex_edgeRep]
              by_cases ht : (edgeRep M e).1 = v <;>
                by_cases hh : (M.edge (edgeRep M e)).1 = v <;>
                simp only [ht, hh, ite_true, ite_false, one_mul, zero_mul]
    _ = ∑ d : Dart n,
          (if d.1 = v then x (edgeIndex M d)
            else 0) := by
          exact sum_edge_ends M
            (fun d => if d.1 = v
              then x (edgeIndex M d) else 0)
    _ = _ := by
          rw [Fintype.sum_prod_type]
          calc
            _ = ∑ u : Fin n,
                  (if u = v then
                    (∑ i : ZMod 4,
                      x (edgeIndex M (u, i)))
                  else 0) := by
                  apply Finset.sum_congr rfl
                  intro u hu
                  by_cases h : u = v <;> simp [h]
            _ = _ := by simp

/-- The boundary of a boundary is zero. -/
theorem boundary1_comp_boundary2 (M : Map4 n) :
    boundary1 M ∘ₗ boundary2 M = 0 := by
  apply LinearMap.ext
  intro c
  funext v
  change boundary1 M (boundary2 M c) v = 0
  rw [boundary1_apply]
  calc
    _ = ∑ i : ZMod 4,
          (c (faceIndex M (v, i)) +
           c (faceIndex M (v, i + 1))) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [boundary2_apply, ← faceIndex_rotate]
          ; rfl
    _ = 0 := by
          rw [Finset.sum_add_distrib]
          have hs :
              (∑ i : ZMod 4,
                c (faceIndex M (v, i + 1))) =
              ∑ i : ZMod 4,
                c (faceIndex M (v, i)) := by
            exact Fintype.sum_equiv
              (Equiv.addRight (1 : ZMod 4))
              _ _ (fun _ => rfl)
          rw [hs]
          have htwo : ∀ a : ZMod 2,
              a + a = 0 := by decide
          exact htwo _

end Neuna.CombinatorialMaps.Homology
