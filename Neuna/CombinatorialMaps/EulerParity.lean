module

public import Neuna.CombinatorialMaps.Euler

/-!
# Euler parity via permutation signs

Count singleton cycles explicitly, since Mathlib's cycle type omits them.
-/

public section

namespace Neuna.CombinatorialMaps

open Equiv.Perm Finset

private theorem image_card_eq {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  choose rep hr he using (fun b (hb : b ∈ s.image f) => mem_image.mp hb)
  apply card_bij (fun b hb => g (rep b hb))
  · exact fun b hb => mem_image_of_mem _ (hr b hb)
  · intro a ha b hb hab
    exact (he a ha).symm.trans (((h _ (hr a ha) _ (hr b hb)).mpr hab).trans (he b hb))
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    have hf := mem_image_of_mem f hx
    exact ⟨f x, hf, (h _ (hr _ hf) _ hx).mp (he _ hf)⟩

private theorem sign_darts {β : Type} [DecidableEq β] (p : Equiv.Perm (Dart n))
    (f : Dart n → β) (h : ∀ d e, f d = f e ↔ p.SameCycle d e) :
    sign p = (-1 : ℤˣ) ^ (univ.image f).card := by
  have hm : (p.support.image f).card = p.cycleType.card := by
    rw [image_card_eq p.support f p.cycleOf (fun x hx y hy =>
      (h x y).trans (sameCycle_iff_cycleOf_eq_of_mem_support hx hy))]
    have he : p.support.image p.cycleOf = p.cycleFactorsFinset := by
      ext c
      constructor
      · intro hc
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
        exact cycleOf_mem_cycleFactorsFinset_iff.mpr hx
      · intro hc
        obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
        have he := cycle_is_cycleOf hx hc
        rw [he] at hc
        exact mem_image.mpr ⟨x, cycleOf_mem_cycleFactorsFinset_iff.mp hc, he.symm⟩
    simp [he, cycleType]
  have hf : (p.supportᶜ.image f).card = p.supportᶜ.card := by
    apply card_image_of_injOn
    intro x hx y _ he
    exact ((h x y).mp he).eq_of_left (notMem_support.mp (mem_compl.mp hx))
  have hd : Disjoint (p.support.image f) (p.supportᶜ.image f) := by
    rw [disjoint_left]
    intro b hb hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    obtain ⟨y, hy, he⟩ := mem_image.mp hc
    have hy' := mem_compl.mp hy
    exact hy' ((((h y x).mp he).eq_of_left (notMem_support.mp hy')).symm ▸ hx)
  have hc : (univ.image f).card = p.cycleType.card + p.supportᶜ.card := by
    rw [← union_compl p.support, image_union, card_union_of_disjoint hd, hm, hf]
  have ht := card_add_card_compl p.support
  rw [dart_card] at ht
  rw [sign_of_cycleType, sum_cycleType, hc]
  have hn : (-1 : ℤˣ) ^ (4 * n) = 1 := (show Even (4 * n) from ⟨2*n, by omega⟩).neg_one_pow
  calc
    _ = (-1 : ℤˣ) ^ (p.support.card + p.cycleType.card + 2 * p.supportᶜ.card) := by
      rw [pow_add _ _ (2 * p.supportᶜ.card), (even_two_mul _).neg_one_pow, mul_one]
    _ = _ := by
      rw [show p.support.card + p.cycleType.card + 2 * p.supportᶜ.card =
        4 * n + (p.cycleType.card + p.supportᶜ.card) by omega, pow_add, hn, one_mul]

private theorem invariant {β : Type} (p : Equiv.Perm (Dart n)) (f : Dart n → β)
    (hf : ∀ d, f (p d) = f d) {d e} (h : p.SameCycle d e) : f d = f e := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply, hf, ← ih]

private theorem sign_edge (M : Map4 n) : sign M.edge = 1 := by
  rw [sign_darts M.edge (edgeOf M) ?_]
  · change (-1 : ℤˣ) ^ edgeCount M = 1
    rw [edgeCount_eq, (even_two_mul _).neg_one_pow]
  intro d e
  refine ⟨fun h => ?_, invariant _ _ (edgeOf_edge M)⟩
  have he : e ∈ edgeOf M d := by rw [h]; simp [edgeOf]
  simp only [edgeOf, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl
  · exact .refl _ _
  · exact .apply_right (.refl _ _)

private theorem sign_rotate (n : ℕ) : sign (rotatePerm n) = (-1 : ℤˣ) ^ n := by
  rw [sign_darts (rotatePerm n) Prod.fst ?_]
  · have h : (univ : Finset (Dart n)).image Prod.fst = univ :=
      image_univ_of_surjective (fun v => ⟨(v, 0), rfl⟩)
    rw [h, card_univ, Fintype.card_fin]
  intro d e
  refine ⟨fun h => ?_, invariant _ _ (fun _ => rfl)⟩
  obtain ⟨v, i⟩ := d
  obtain ⟨w, j⟩ := e
  change v = w at h
  subst w
  have hall : ∀ a b : ZMod 4, b = a ∨ b = a+1 ∨ b = a+1+1 ∨ b = a+1+1+1 := by decide
  rcases hall i j with rfl | rfl | rfl | rfl
  · exact .refl _ _
  · exact SameCycle.apply_right (SameCycle.refl (rotatePerm n) (v, i))
  · exact ((SameCycle.refl (rotatePerm n) (v, i)).apply_right).apply_right
  · exact (((SameCycle.refl (rotatePerm n) (v, i)).apply_right).apply_right).apply_right

theorem eulerChar_even (M : Map4 n) : Even (eulerChar M) := by
  have h : sign (facePerm M) = (-1 : ℤˣ) ^ faceCount M := by
    apply sign_darts _ (faceOf M)
    intro d e
    constructor
    · intro he
      have hm : e ∈ faceOf M d := by rw [he]; simp [faceOf, SameCycle.refl]
      exact (mem_filter.mp hm).2
    · intro he
      ext x
      simp only [faceOf, mem_filter, mem_univ, true_and]
      exact ⟨he.symm.trans, he.trans⟩
  change sign (rotatePerm n * M.edge) = _ at h
  rw [map_mul, sign_rotate, sign_edge, mul_one] at h
  have he : Even (faceCount M + n) := by
    rw [← neg_one_pow_eq_one_iff_even (show (-1 : ℤˣ) ≠ 1 by decide), pow_add, ← h,
      ← pow_add, (show Even (n+n) from ⟨n, rfl⟩).neg_one_pow]
  obtain ⟨k, hk⟩ := he
  rw [eulerChar_eq]
  exact ⟨(k : ℤ) - n, by omega⟩

end Neuna.CombinatorialMaps
