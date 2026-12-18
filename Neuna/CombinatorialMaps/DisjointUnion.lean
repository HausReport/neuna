module

public import Neuna.CombinatorialMaps.Genus

/-!
# Disjoint unions of maps

A decomposition records a dart bijection preserving edge and rotation.
This avoids imposing a specific numbering of the vertices in the union.
-/

@[expose] public section

namespace Neuna.CombinatorialMaps

variable {ι : Type} {n : ℕ} {m : ι → ℕ}

/-- A presentation of M as the disjoint union of a family of maps. -/
structure Decomposition (M : Map4 n) (P : ∀ i, Map4 (m i)) where
  darts : (Σ i, Dart (m i)) ≃ Dart n
  edge : ∀ i d, M.edge (darts ⟨i, d⟩) = darts ⟨i, (P i).edge d⟩
  rotation : ∀ i d, rotate (darts ⟨i, d⟩) = darts ⟨i, rotate d⟩

namespace Decomposition

variable {M : Map4 n} {P : ∀ i, Map4 (m i)} (D : Decomposition M P)

private theorem quotient_card [Fintype ι] (r : Dart n → Dart n → Prop)
    (s : ∀ i, Dart (m i) → Dart (m i) → Prop)
    (forward : ∀ i x y, s i x y → r (D.darts ⟨i, x⟩) (D.darts ⟨i, y⟩))
    (back : ∀ i x y, r (D.darts ⟨i, x⟩) y →
      ∃ z, y = D.darts ⟨i, z⟩ ∧ s i x z) :
    Nat.card (Quot r) = ∑ i, Nat.card (Quot (s i)) := by
  let tag : (Σ i, Dart (m i)) → Σ i, Quot (s i) := fun a => ⟨a.1, Quot.mk _ a.2⟩
  let split : Quot r → Σ i, Quot (s i) :=
    Quot.lift (fun d => tag (D.darts.symm d)) (by
      intro x y h
      obtain ⟨⟨i, d⟩, rfl⟩ := D.darts.surjective x
      obtain ⟨z, rfl, hz⟩ := back i d y h
      rw [D.darts.symm_apply_apply, D.darts.symm_apply_apply]
      exact congrArg (Sigma.mk i) (Quot.sound hz))
  let join : (Σ i, Quot (s i)) → Quot r :=
    fun a => Quot.map (fun x => D.darts ⟨a.1, x⟩) (fun _ _ => forward a.1 _ _) a.2
  have hs (i d) : split (Quot.mk r (D.darts ⟨i, d⟩)) = tag ⟨i, d⟩ :=
    congrArg tag (D.darts.symm_apply_apply _)
  suffices h : Quot r ≃ Σ i, Quot (s i) by rw [Nat.card_congr h, Nat.card_sigma]
  refine ⟨split, join, ?_, ?_⟩
  · intro q
    induction q using Quot.inductionOn with
    | _ d =>
      obtain ⟨⟨i, x⟩, rfl⟩ := D.darts.surjective d
      rw [hs]
      rfl
  · rintro ⟨i, q⟩
    exact Quot.inductionOn q (fun d => hs i d)

private def step (A : Map4 n) (x y : Dart n) := y = facePerm A x

private theorem face_card (A : Map4 n) : Nat.card (Quot (step A)) = faceCount A := by
  let f : Quot (step A) → Face A := Quot.lift (faceIndex A) (by
    intro x y h
    rw [show y = facePerm A x from h, faceIndex_facePerm])
  have hinj : Function.Injective f := by
    intro a b
    induction a using Quot.inductionOn with
    | _ x =>
      induction b using Quot.inductionOn with
      | _ y =>
        intro h
        have he : faceOf A x = faceOf A y := congrArg Subtype.val h
        have hm : y ∈ faceOf A x := by rw [he]; simp [faceOf, Equiv.Perm.SameCycle.refl]
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hm).2.exists_nat_pow_eq
        clear h he hm
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ih.trans (Quot.sound rfl)
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨d, rfl⟩ := faceIndex_surjective A b
    exact ⟨Quot.mk _ d, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card, card_Face]

variable [Fintype ι]

include D

theorem graphComponentCount_eq :
    graphComponentCount M = ∑ i, graphComponentCount (P i) := by
  apply D.quotient_card (graphStep M) (fun i => graphStep (P i))
  · rintro i x y (rfl | rfl)
    · exact Or.inl (D.edge i x).symm
    · exact Or.inr (D.rotation i x).symm
  · rintro i x y (rfl | rfl)
    · exact ⟨_, D.edge i x, Or.inl rfl⟩
    · exact ⟨_, D.rotation i x, Or.inr rfl⟩

theorem faceCount_eq : faceCount M = ∑ i, faceCount (P i) := by
  have h (i d) : facePerm M (D.darts ⟨i, d⟩) = D.darts ⟨i, facePerm (P i) d⟩ := by
    simp only [facePerm_apply, faceNext, D.edge, D.rotation]
  simp only [← face_card]
  apply D.quotient_card (step M) (fun i => step (P i))
  · intro i x y hy
    exact (congrArg (fun z => D.darts ⟨i, z⟩) hy).trans (h i x).symm
  · intro i x y hy
    exact ⟨_, Eq.trans hy (h i x), rfl⟩

theorem vertexCount_eq : n = ∑ i, m i := by
  have h := Fintype.card_congr D.darts
  simp only [Fintype.card_sigma, dart_card, ← Finset.mul_sum] at h
  omega

theorem eulerChar_eq_sum : eulerChar M = ∑ i, eulerChar (P i) := by
  simp only [eulerChar_eq, D.faceCount_eq, Finset.sum_sub_distrib, Nat.cast_sum]
  rw [D.vertexCount_eq, Nat.cast_sum]

theorem totalGenus_eq_sum : totalGenus M = ∑ i, totalGenus (P i) := by
  have h := eulerChar_add_twice_genus M
  rw [D.eulerChar_eq_sum, D.graphComponentCount_eq, Nat.cast_sum, Finset.mul_sum] at h
  simp only [← eulerChar_add_twice_genus, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  exact_mod_cast (show (totalGenus M : ℤ) = ∑ i, (totalGenus (P i) : ℤ) by omega)

omit [Fintype ι] in
theorem isPlanar_iff [Finite ι] : IsPlanar M ↔ ∀ i, IsPlanar (P i) := by
  let := Fintype.ofFinite ι
  simp [isPlanar_iff_totalGenus_eq_zero, D.totalGenus_eq_sum, Finset.sum_eq_zero_iff]

end Decomposition
end Neuna.CombinatorialMaps
