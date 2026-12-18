module

public import Mathlib
/-!
  Familiar result about image/ and kernel
-/
@[expose] public section

namespace Neuna.CombinatorialMaps.LinearAlgebra

open Module

/-- Exactness from a rank count.
    Only the middle space must be finite-dimensional. -/
theorem range_eq_ker_of_finrank_add_eq
    {K : Type*} [DivisionRing K]
    {U V W : Type*}
    [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] V)
    (g : V →ₗ[K] W)
    (hgf : g ∘ₗ f = 0)
    (hrank :
      finrank K (LinearMap.range f) +
      finrank K (LinearMap.range g) =
      finrank K V) :
    LinearMap.range f = LinearMap.ker g := by
  have hle : LinearMap.range f ≤ LinearMap.ker g :=
    LinearMap.range_le_ker_iff.mpr hgf
  have hnull := g.finrank_range_add_finrank_ker
  have hdim :
      finrank K (LinearMap.range f) =
      finrank K (LinearMap.ker g) := by
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

end Neuna.CombinatorialMaps.LinearAlgebra
