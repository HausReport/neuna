module

public import Neuna.CombinatorialMaps.EulerParity
public import Neuna.CombinatorialMaps.Homology.EulerExactness

/-!
# Total genus of the closed orientable surfaces of a map
-/

@[expose] public section

namespace Neuna.CombinatorialMaps

/-- Sum of the genera over the graph components. -/
noncomputable def totalGenus (M : Map4 n) : ℕ :=
  (2 * (graphComponentCount M : ℤ) - eulerChar M).toNat / 2

/-- Neither natural-number truncation nor division loses information. -/
theorem eulerChar_add_twice_genus (M : Map4 n) :
    eulerChar M + 2 * (totalGenus M : ℤ) = 2 * (graphComponentCount M : ℤ) := by
  obtain ⟨k, hk⟩ := eulerChar_even M
  have h := eulerChar_le M
  unfold totalGenus
  omega

theorem totalGenus_eq (M : Map4 n) :
    totalGenus M = (2 * graphComponentCount M + n - faceCount M) / 2 := by
  have h := eulerChar_add_twice_genus M
  rw [eulerChar_eq] at h
  omega

theorem isPlanar_iff_totalGenus_eq_zero (M : Map4 n) :
    IsPlanar M ↔ totalGenus M = 0 := by
  have h := eulerChar_add_twice_genus M
  unfold IsPlanar
  omega

@[simp] theorem totalGenus_empty (M : Map4 0) : totalGenus M = 0 :=
  (isPlanar_iff_totalGenus_eq_zero M).mp (isPlanar_empty M)

end Neuna.CombinatorialMaps
