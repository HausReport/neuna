module

public import Neuna.CombinatorialMaps.Basic
/-!
# Strand traversal in 4-valent combinatorial maps
-/

@[expose] public section


namespace Neuna.CombinatorialMaps

/-- Follow an edge and pass straight through the next vertex. -/
def pathNext (M : Map4 n) (d : Dart n) : Dart n :=
  opposite (M.edge d)

/-- The permutation describing directed strand traversal. -/
def pathPerm (M : Map4 n) : Equiv.Perm (Dart n) :=
  M.edge.trans (oppositePerm n)

theorem pathPerm_apply (M : Map4 n) (d : Dart n) :
    pathPerm M d = pathNext M d := by
  rfl

/-- Whether two darts lie on the same directed strand cycle. -/
def samePath (M : Map4 n) (d e : Dart n) : Prop :=
  (pathPerm M).SameCycle d e

/-- All darts belonging to the directed cycle containing d. -/
def pathOf (M : Map4 n) (d : Dart n) :
    Finset (Dart n) :=
  Finset.univ.filter ((pathPerm M).SameCycle d)

/-- The collection of all directed strand cycles. -/
def paths (M : Map4 n) : Finset (Finset (Dart n)) :=
  Finset.univ.image (pathOf M)

/-- The number of directed strand cycles. -/
def pathCount (M : Map4 n) : ℕ :=
  (paths M).card

variable {n : ℕ} (M : Map4 n) {d e : Dart n}

@[simp] theorem mem_pathOf :
    e ∈ pathOf M d ↔ (pathPerm M).SameCycle d e := by
  simp [pathOf]

theorem pathOf_mem_paths (d : Dart n) : pathOf M d ∈ paths M :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem pathOf_eq_iff :
    pathOf M d = pathOf M e ↔ (pathPerm M).SameCycle d e := by
  constructor
  · intro h
    apply (mem_pathOf M).mp
    rw [h]
    exact (mem_pathOf M).mpr (.refl _ _)
  · intro h
    ext x
    rw [mem_pathOf, mem_pathOf]
    exact ⟨h.symm.trans, h.trans⟩

/-- Traversing an edge backwards conjugates the step to its inverse. -/
theorem edge_conj_pathPerm :
    M.edge * pathPerm M * M.edge⁻¹ = (pathPerm M)⁻¹ := by
  ext d : 1
  apply (pathPerm M).injective
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  change opposite (M.edge (M.edge (opposite (M.edge (M.edge⁻¹ d))))) = d
  rw [M.edge_involutive, opposite_involutive, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

theorem sameCycle_edge (h : (pathPerm M).SameCycle d e) :
    (pathPerm M).SameCycle (M.edge d) (M.edge e) := by
  have hr := h.conj (g := M.edge)
  rw [edge_conj_pathPerm] at hr
  exact hr.of_inv

/-- A traversal to the reversed dart would have a fixed edge or opposite
at its midpoint. Strip one step from each end to reach that midpoint. -/
theorem not_sameCycle_edge (d : Dart n) :
    ¬ (pathPerm M).SameCycle d (M.edge d) := by
  intro h
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  clear h
  induction k using Nat.twoStepInduction generalizing d with
  | zero => exact M.edge_no_fixed d hk.symm
  | one =>
    rw [pow_one] at hk
    exact opposite_no_fixed (M.edge d) hk
  | more k ih _ =>
    have hs : (pathPerm M ^ k) (pathPerm M d) = M.edge (pathPerm M d) := by
      apply (pathPerm M).injective
      rw [pow_succ', pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hk
      rw [hk]
      change M.edge d = opposite (M.edge (M.edge (opposite (M.edge d))))
      rw [M.edge_involutive, opposite_involutive]
    exact ih _ hs

/-- Reverse every dart of a directed strand along its edge. -/
def reversePath (p : Finset (Dart n)) := p.image M.edge

@[simp] theorem reversePath_pathOf (d : Dart n) :
    reversePath M (pathOf M d) = pathOf M (M.edge d) := by
  ext x
  rw [reversePath, Finset.mem_image, mem_pathOf]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact sameCycle_edge M ((mem_pathOf M).mp hy)
  · intro h
    refine ⟨M.edge x, (mem_pathOf M).mpr ?_, M.edge_involutive x⟩
    simpa only [M.edge_involutive d] using sameCycle_edge M h

theorem reversePath_involutive : Function.Involutive (reversePath M) := by
  intro p
  simp [reversePath, Finset.image_image, Function.comp_def, M.edge_involutive _]

theorem reversePath_card (p : Finset (Dart n)) :
    (reversePath M p).card = p.card :=
  Finset.card_image_of_injective _ M.edge.injective

theorem reversePath_mem {p} (hp : p ∈ paths M) : reversePath M p ∈ paths M := by
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hp
  rw [reversePath_pathOf]
  exact pathOf_mem_paths M _

theorem reversePath_ne {p} (hp : p ∈ paths M) : reversePath M p ≠ p := by
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hp
  rw [reversePath_pathOf, ne_eq, eq_comm, pathOf_eq_iff]
  exact not_sameCycle_edge M d

/-- The directed cycles partition the darts. -/
theorem mem_path_iff {p} (hp : p ∈ paths M) :
    d ∈ p ↔ pathOf M d = p := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
  rw [mem_pathOf, pathOf_eq_iff, Equiv.Perm.sameCycle_comm]

theorem sum_path_lengths : ∑ p ∈ paths M, p.card = 4 * n := by
  have h : (Finset.univ : Finset (Dart n)).card = ∑ p ∈ paths M, p.card := by
    rw [Finset.card_eq_sum_card_image (pathOf M)]
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    ext d
    simp [mem_path_iff M hp]
  rw [← h]
  simp [Dart, ZMod.card, Nat.mul_comm]

end Neuna.CombinatorialMaps
