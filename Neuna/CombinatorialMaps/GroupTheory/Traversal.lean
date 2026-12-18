module

public import Mathlib

/-!
# Enumerating cycles of a finite permutation

Unlike the support-based cycle factorization, this traversal keeps fixed
points as singleton cycles. The seed order chooses the basepoint of each
cycle. A forward-invariant list suffices, even for a larger ambient type.
-/

@[expose] public section

namespace Neuna.CombinatorialMaps.Traversal

open Function Equiv.Perm

variable {α : Type*} (p : Equiv.Perm α)

/-- Read k successive points, including the starting point when k is positive. -/
def walk : ℕ → α → List α
  | 0, _ => []
  | k + 1, x => x :: walk k (p x)

@[simp] theorem length_walk (k : ℕ) (x : α) : (walk p k x).length = k := by
  induction k generalizing x <;> simp [walk, *]

theorem getElem_walk (k : ℕ) (x : α) (i : ℕ) (hi : i < (walk p k x).length) :
    (walk p k x)[i] = p^[i] x := by
  induction k generalizing x i with
  | zero => simp at hi
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [walk, List.getElem_cons_succ, iterate_succ_apply] using
        ih (p x) i (by simp at hi ⊢; omega)

theorem walk_succ (k : ℕ) (x : α) : walk p (k+1) x = x :: walk p k (p x) := rfl

theorem walk_snoc (k : ℕ) (x : α) :
    walk p (k+1) x = walk p k x ++ [p^[k] x] := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [walk, ih, iterate_succ_apply, walk_succ p k x, List.cons_append]

theorem map_walk (k : ℕ) (x : α) : (walk p k x).map p = walk p k (p x) := by
  induction k generalizing x <;> simp [walk, *]

/-- One complete traversal, with no repetition of the initial point. -/
noncomputable def cycle (x : α) : List α := walk p (minimalPeriod p x) x

@[simp] theorem length_cycle (x : α) : (cycle p x).length = minimalPeriod p x :=
  length_walk _ _ _

theorem nodup_cycle (x : α) : (cycle p x).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij
  unfold cycle at hi hj ⊢
  rw [getElem_walk, getElem_walk]
  rw [length_walk] at hi hj
  exact fun he => hij.ne ((iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp he)

variable [Finite α]

theorem period_pos (x : α) : 0 < minimalPeriod p x := by
  obtain ⟨i, hi, _, he⟩ := (SameCycle.refl p x).exists_pow_eq''
  rw [coe_pow] at he
  exact IsPeriodicPt.minimalPeriod_pos hi he

theorem mem_cycle {x y : α} : y ∈ cycle p x ↔ p.SameCycle x y := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    unfold cycle at hi ⊢
    rw [getElem_walk, ← coe_pow]
    exact (SameCycle.refl p x).pow_right
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    refine List.mem_iff_getElem.mpr ⟨i % minimalPeriod p x, ?_, ?_⟩
    · rw [length_cycle]; exact Nat.mod_lt _ (period_pos p x)
    · unfold cycle
      rw [getElem_walk, iterate_mod_minimalPeriod_eq, coe_pow]

/-- The last point links back to the first, also for singleton cycles. -/
theorem map_cycle (x : α) : (cycle p x).map p = (cycle p x).rotate 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (period_pos p x).ne'
  have h : p^[k.succ] x = x := by rw [← hk]; exact iterate_minimalPeriod
  rw [iterate_succ_apply] at h
  rw [cycle, hk, map_walk, walk_snoc, h, walk_succ p k x, List.rotate_cons_succ,
    List.rotate_zero]

/-- On a finite permutation cycle, the sum of any successor differences
vanishes over `ZMod 2`. -/
theorem sum_cycle_successor_add (f : α → ZMod 2) (x : α) :
    ((cycle p x).map fun y => f (p y) + f y).sum = 0 := by
  rw [List.sum_map_add]
  have hmap : (cycle p x).map (fun y => f (p y)) =
      ((cycle p x).map p).map f := by
    simp
  rw [hmap, map_cycle, List.map_rotate, List.sum_rotate]
  have hdouble (y : ZMod 2) : y + y = 0 := by fin_cases y <;> decide
  simp [hdouble]

theorem period_le_length {xs : List α} (closed : ∀ x ∈ xs, p x ∈ xs)
    {x : α} (hx : x ∈ xs) : minimalPeriod p x ≤ xs.length := by
  rw [← length_cycle]
  apply (nodup_cycle p x).length_le_of_subset
  intro y hy
  obtain ⟨i, rfl⟩ := ((mem_cycle p).mp hy).exists_nat_pow_eq
  rw [coe_pow]
  clear hy
  induction i with
  | zero => exact hx
  | succ i ih => rw [iterate_succ_apply']; exact closed _ ih

variable [DecidableEq α]

/-- Executable traversal with a bound on the number of points. -/
def bounded (start : α) : ℕ → α → List α
  | 0, _ => []
  | k + 1, x => x :: if p x = start then [] else bounded start k (p x)

theorem bounded_eq_cycle (x : α) (fuel : ℕ) (hf : minimalPeriod p x ≤ fuel) :
    bounded p x fuel x = cycle p x := by
  suffices h : ∀ k i : ℕ, i < minimalPeriod p x → minimalPeriod p x ≤ i + k →
      bounded p x k (p^[i] x) = walk p (minimalPeriod p x - i) (p^[i] x) by
    simpa [cycle] using h fuel 0 (period_pos p x) (by omega)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro i hi hk
    rw [bounded, show minimalPeriod p x - i = (minimalPeriod p x - (i+1)) + 1 by omega,
      walk, ← iterate_succ_apply' p]
    by_cases he : i + 1 = minimalPeriod p x
    · rw [he, show i.succ = minimalPeriod p x from he, iterate_minimalPeriod,
        ite_eq_left rfl, Nat.sub_self, walk]
    · have hlt : i + 1 < minimalPeriod p x := by omega
      have hne : p^[i+1] x ≠ x := fun h =>
        he (by have := IsPeriodicPt.minimalPeriod_le (Nat.succ_pos i)
                  (show IsPeriodicPt p (i+1) x from h)
               omega)
      rw [ite_eq_right hne, ih (i+1) hlt (by omega)]

/-- Select the first seed of each orbit. The bound must cover every period. -/
def starts (fuel : ℕ) (seen : List α) : List α → List α
  | [] => []
  | x :: xs =>
    if x ∈ seen then starts fuel seen xs
    else x :: starts fuel (bounded p x fuel x ++ seen) xs

omit [Finite α] in
theorem starts_subset (fuel : ℕ) (seen xs : List α) :
    starts p fuel seen xs ⊆ xs := by
  induction xs generalizing seen with
  | nil => simp [starts]
  | cons x xs ih =>
    rw [starts]
    split
    · exact List.Subset.trans (ih _) (List.subset_cons_of_subset _ (by rfl))
    · exact List.cons_subset_cons _ (ih _)

/-- Invariant for a partial scan. Previously visited points form a union of
whole cycles. Every remaining seed is covered, with no repeats or overlap. -/
private theorem scan (fuel : ℕ) (xs seen : List α)
    (bound : ∀ x ∈ xs, minimalPeriod p x ≤ fuel)
    (sat : ∀ x ∈ seen, ∀ y, p.SameCycle x y → y ∈ seen) :
    let out := (starts p fuel seen xs).flatMap (cycle p)
    out.Nodup ∧ (∀ x ∈ out, x ∉ seen) ∧ ∀ x ∈ xs, x ∈ seen ∨ x ∈ out := by
  induction xs generalizing seen with
  | nil => simp [starts]
  | cons x xs ih =>
    have hb := bound x List.mem_cons_self
    have ht : ∀ y ∈ xs, minimalPeriod p y ≤ fuel :=
      fun y hy => bound y (List.mem_cons_of_mem _ hy)
    rw [starts]
    split
    · rename_i hx
      obtain ⟨hn, hd, hc⟩ := ih seen ht sat
      refine ⟨hn, hd, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | h
      · exact Or.inl hx
      · exact hc _ h
    · rename_i hx
      rw [bounded_eq_cycle p x fuel hb, List.flatMap_cons]
      have hs : ∀ a ∈ cycle p x ++ seen, ∀ b, p.SameCycle a b → b ∈ cycle p x ++ seen := by
        intro a ha b hab
        rw [List.mem_append] at ha ⊢
        exact ha.imp (fun h => (mem_cycle p).mpr (((mem_cycle p).mp h).trans hab))
          (fun h => sat a h b hab)
      obtain ⟨hn, hd, hc⟩ := ih _ ht hs
      refine ⟨List.nodup_append.mpr ⟨nodup_cycle p x, hn, ?_⟩, ?_, ?_⟩
      · rintro a ha b hb rfl
        exact hd a hb (List.mem_append_left _ ha)
      · intro y hy h
        rcases List.mem_append.mp hy with h' | h'
        · exact hx (sat y h x ((mem_cycle p).mp h').symm)
        · exact hd y h' (List.mem_append_right _ h)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact Or.inr (List.mem_append_left _ ((mem_cycle p).mpr (.refl _ _)))
        · have := hc _ h
          simp only [List.mem_append] at this ⊢
          tauto

/-- Scanning a finite invariant list enumerates each point exactly once.
The order of cycles and their basepoints may depend on the seed order. -/
theorem flatten_perm {xs : List α} (hn : xs.Nodup)
    (closed : ∀ x ∈ xs, p x ∈ xs) {fuel : ℕ} (hf : xs.length ≤ fuel) :
    ((starts p fuel [] xs).flatMap (cycle p)).Perm xs := by
  obtain ⟨ho, _, hc⟩ := scan p fuel xs []
    (fun _ hx => (period_le_length p closed hx).trans hf) (by simp)
  apply (List.perm_ext_iff_of_nodup ho hn).mpr
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hy
    have hxs := starts_subset p fuel [] xs hx
    obtain ⟨i, rfl⟩ := ((mem_cycle p).mp h).exists_nat_pow_eq
    rw [coe_pow]
    clear hy h
    induction i with
    | zero => exact hxs
    | succ i ih => rw [iterate_succ_apply']; exact closed _ ih
  · exact fun h => (hc y h).resolve_left (by simp)

end Neuna.CombinatorialMaps.Traversal
