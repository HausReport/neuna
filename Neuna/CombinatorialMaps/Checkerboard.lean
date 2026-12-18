module

public import Neuna.CombinatorialMaps.Homology.EulerExactness
public import Neuna.GraphTheory.CycleSpace
public import Neuna.CombinatorialMaps.Duality

/-!
# Checkerboard colorings of planar maps
-/

@[expose] public section

namespace Neuna.CombinatorialMaps

open Neuna.GraphTheory Homology

/-- Each vertex has four darts, counting both ends of a loop. -/
theorem primalGraph_degree (M : Map4 n) (v : Fin n) :
    (primalGraph M).degree v = 4 := by
  let f : Dart n → ℕ := fun d => if d.1 = v then 1 else 0
  calc
    _ = ∑ d : Dart n, f d := sum_edge_ends M f
    _ = 4 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [f, ZMod.card]

/-- The two faces incident to each edge have different colors. -/
def IsCheckerboard (M : Map4 n) (c : C2 M) : Prop :=
  ∀ d : Dart n,
    c (faceIndex M d) +
    c (faceIndex M (M.edge d)) = 1

/-- Every planar four-valent map admits a checkerboard coloring. -/
theorem checkerboard_exists (M : Map4 n)
    (hp : IsPlanar M) :
    ∃ c : C2 M, IsCheckerboard M c := by
  have hz :
      (fun _ : Edge M => (1 : ZMod 2)) ∈
        LinearMap.ker (boundary1 M) := by
    change (fun _ : Edge M => (1 : ZMod 2)) ∈
      cycleSpace (primalGraph M)
    apply (ones_mem_cycleSpace_iff (primalGraph M)).2
    intro v
    rw [primalGraph_degree]
    decide
  rw [← range_boundary2_eq_ker_boundary1 M hp] at hz
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hz
  refine ⟨c, ?_⟩
  intro d
  have h := congrFun hc (edgeIndex M d)
  rw [boundary2_apply] at h
  exact h

end Neuna.CombinatorialMaps
