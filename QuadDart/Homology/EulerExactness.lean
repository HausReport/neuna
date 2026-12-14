module

public import QuadDart.Homology.Boundary
public import QuadDart.LinearAlgebra.Exactness
public import QuadDart.Euler
/-!
Exactness of the cellular chain complex for connected spherical maps.
-/
@[expose] public section

namespace QuadDart.Homology

open QuadDart.GraphTheory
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

/-- The cellular chain complex of a connected spherical
    map is exact at C1. -/
theorem range_boundary2_eq_ker_boundary1
    (M : Map4 n) (hp : IsPlanar M) :
    LinearMap.range (boundary2 M) =
      LinearMap.ker (boundary1 M) := by
  obtain ⟨hn, hc, hχ⟩ := hp
  have h1 := finrank_range_boundary1 M hn hc
  have h2 := finrank_range_boundary2 M hn hc
  have hE := finrank_C1 M
  unfold eulerChar at hχ
  rw [edgeCount_eq] at hχ
  apply QuadDart.LinearAlgebra.range_eq_ker_of_finrank_add_eq
    (boundary2 M) (boundary1 M)
  · exact boundary1_comp_boundary2 M
  · omega

end QuadDart.Homology
