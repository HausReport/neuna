/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Genus
public import Neuna.CombinatorialMaps.Checkerboard
public import Neuna.CombinatorialMaps.Orientation
public import Neuna.CombinatorialMaps.GroupTheory.Traversal

/-!
# Bicycle universes

The doubled cycle with clockwise ports. Ports 0 and 1 lead to the next
vertex. The formulas include the two loops at n = 1 and four parallel
edges at n = 2. No crossing assignment is part of the map.

`faceEquiv` and `edgeEquiv` identify the dual with the complete bipartite
graph K₂,ₙ. `path_iterate` gives the strand traversal in closed form.
`dihedralEquiv` classifies the rotation-preserving map symmetries for n ≥ 3.
-/

@[expose] public section

namespace Neuna.KnotUniverses
open Neuna.CombinatorialMaps Neuna.CombinatorialMaps.Homology
open scoped Fin.CommRing
open Function
variable {n : ℕ} [NeZero n]

namespace BicycleUniverse

private theorem ports (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

/-- The positive direction in the standard orientation. -/
def forward (i : ZMod 4) : Bool := decide (i = 0 ∨ i = 1)

/-- Pair successive vertices, reversing the order of their two ports. -/
def wire (d : Dart n) : Dart n :=
  (if forward d.2 then d.1 + 1 else d.1 - 1, 3 - d.2)

theorem wire_involutive : Involutive (wire (n := n)) := by
  rintro ⟨v, i⟩
  have h : ∀ j : ZMod 4, forward (3 - j) = !forward j := by decide
  simp only [wire, h]
  cases forward i <;> simp

theorem wire_no_fixed (d : Dart n) : wire d ≠ d := by
  have h : ∀ j : ZMod 4, 3 - j ≠ j := by decide
  exact fun e => h d.2 (congrArg Prod.snd e)

end BicycleUniverse

open BicycleUniverse in
/-- The bicycle universe on a positive number of vertices. -/
def bicycleUniverse (n : ℕ) [NeZero n] : Map4 n where
  edge := ⟨wire, wire, wire_involutive, wire_involutive⟩
  edge_involutive := wire_involutive
  edge_no_fixed := wire_no_fixed

namespace BicycleUniverse

local notation "B" => bicycleUniverse n

/-- Positive darts point out of their base vertex. -/
def incoming (d : Dart n) : Bool := !forward d.2

theorem standard_orientation : IsOrientation B incoming := by
  constructor
  · have h : ∀ j : ZMod 4, (!forward (3 - j)) = !(!forward j) := by decide
    exact fun d => h d.2
  · have h : ∀ j : ZMod 4, (!forward (j + 2)) = !(!forward j) := by decide
    exact fun d => h d.2

theorem edge_apply (v : Fin n) (i : ZMod 4) :
    (B).edge (v, i) = (if forward i then v + 1 else v - 1, 3 - i) := rfl

theorem face_apply (v : Fin n) (i : ZMod 4) :
    facePerm B (v, i) = (if forward i then v + 1 else v - 1, -i) := by
  change (_, 3 - i + 1) = _
  have h : ∀ j : ZMod 4, 3 - j + 1 = -j := by decide
  rw [h]
  rfl

theorem path_apply (v : Fin n) (i : ZMod 4) :
    pathPerm B (v, i) = (if forward i then v + 1 else v - 1, 1 - i) := by
  change (_, 3 - i + 2) = _
  have h : ∀ j : ZMod 4, 3 - j + 2 = 1 - j := by decide
  rw [h]
  rfl

private theorem propagate {P : Fin n → Prop} (v : Fin n) (hv : P v)
    (step : ∀ w, P w → P (w + 1)) (w : Fin n) : P w := by
  have aux (k : ℕ) : P (v + k) := by
    induction k with
    | zero => simpa
    | succ k ih => simpa [← add_assoc] using step _ ih
  simpa using aux (w - v).val

theorem connected : Connected B := by
  intro d e
  have turn (v : Fin n) (i : ZMod 4) : sameGraphComponent B (v, 0) (v, i) := by
    have next (a : Dart n) : sameGraphComponent B a (rotate a) := .rel _ _ (.inr rfl)
    have h := next (v, 0)
    have j := Relation.EqvGen.trans _ _ _ h (next _)
    have k := Relation.EqvGen.trans _ _ _ j (next _)
    rcases ports i with rfl | rfl | rfl | rfl
    · exact .refl _
    · exact h
    · exact j
    · exact k
  have base : sameGraphComponent B d (d.1, 0) := .symm _ _ (turn _ _)
  have step (v : Fin n) (h : sameGraphComponent B d (v, 0)) :
      sameGraphComponent B d (v + 1, 0) :=
    .trans _ _ _ h (.trans _ (v + 1, 3) _ (.rel _ _ (.inl rfl)) (.symm _ _ (turn _ _)))
  exact .trans _ _ _ (propagate (P := fun v => sameGraphComponent B d (v, 0))
    d.1 base step e.1) (turn _ _)

theorem graph_count : graphComponentCount B = 1 :=
  graphComponentCount_eq_one _ (NeZero.pos n) connected

/-- Strand traversal advances one vertex and swaps ports within the same half. -/
theorem path_iterate (v : Fin n) (i : ZMod 4) (k : ℕ) :
    (pathPerm B)^[k] (v, i) =
      (if forward i then v + k else v - k, if 2 ∣ k then i else 1 - i) := by
  have h : ∀ j : ZMod 4, forward (1 - j) = forward j := by decide
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, path_apply, Nat.cast_succ]
    by_cases hk : 2 ∣ k
    · have hh : ¬2 ∣ k + 1 := by omega
      simp only [ite_eq_left hk, ite_eq_right hh]
      cases forward i <;> simp [add_assoc, sub_sub]
    · have hh : 2 ∣ k + 1 := by omega
      simp only [ite_eq_right hk, ite_eq_left hh, h, sub_sub_cancel]
      cases forward i <;> simp [add_assoc, sub_sub]

theorem path_periodic_iff (d : Dart n) (k : ℕ) :
    IsPeriodicPt (pathPerm B) k d ↔ n ∣ k ∧ 2 ∣ k := by
  obtain ⟨v, i⟩ := d
  have h : ∀ j : ZMod 4, 1 - j ≠ j := by decide
  unfold IsPeriodicPt IsFixedPt
  rw [path_iterate, Prod.mk.injEq]
  cases forward i <;> by_cases hk : 2 ∣ k <;>
    simp [hk, h, CharP.cast_eq_zero_iff (Fin n) n]

theorem path_period (d : Dart n) :
    minimalPeriod (pathPerm B) d = Nat.lcm n 2 := by
  apply Nat.dvd_antisymm
  · apply IsPeriodicPt.minimalPeriod_dvd
    exact (path_periodic_iff d _).mpr ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
  · exact Nat.lcm_dvd_iff.mpr ((path_periodic_iff d _).mp (isPeriodicPt_minimalPeriod _ _))

theorem path_length (d : Dart n) : (pathOf B d).card = Nat.lcm n 2 := by
  have he : pathOf B d = (Traversal.cycle (pathPerm B) d).toFinset := by
    ext x
    simp [Traversal.mem_cycle]
  rw [he, List.toFinset_card_of_nodup (Traversal.nodup_cycle _ _),
    Traversal.length_cycle, path_period]

theorem path_count : pathCount B = 2 * Nat.gcd n 2 := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos (NeZero.pos n) (by decide : 0 < 2))
  calc
    _ = ∑ _p ∈ paths B, Nat.lcm n 2 := by simp [pathCount]
    _ = ∑ p ∈ paths B, p.card := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hp
      exact (path_length d).symm
    _ = _ := by rw [sum_path_lengths, mul_assoc, Nat.gcd_mul_lcm]; ring

theorem component_count : componentCount B = Nat.gcd n 2 := by
  rw [componentCount, path_count]
  omega

/-- The two long faces are distinguished even when they have degree two.
The right summand indexes the bigons by their forward dart. -/
abbrev FaceLabel (n : ℕ) := Bool ⊕ Fin n

def label (d : Dart n) : FaceLabel n :=
  if d.2 = 0 then .inl false else if d.2 = 2 then .inl true
  else .inr (if d.2 = 1 then d.1 else d.1 - 1)

def representative : FaceLabel n → Dart n
  | .inl b => (0, if b then 2 else 0)
  | .inr v => (v, 1)

@[simp] theorem label_rep (l : FaceLabel n) : label (representative l) = l := by
  rcases l with (_ | _) | v <;> rfl

@[simp] theorem label_next (d : Dart n) : label (facePerm B d) = label d := by
  obtain ⟨v, i⟩ := d
  rw [face_apply]
  rcases ports i with rfl | rfl | rfl | rfl
  · rfl
  · exact congrArg Sum.inr (add_sub_cancel_right v 1)
  · rfl
  · rfl

private theorem reaches (d : Dart n) :
    (facePerm B).SameCycle (representative (label d)) d := by
  obtain ⟨v, i⟩ := d
  rcases ports i with rfl | rfl | rfl | rfl
  · change (facePerm B).SameCycle (0, 0) (v, 0)
    apply propagate (P := fun w => (facePerm B).SameCycle (0, 0) (w, 0)) 0 (.refl _ _)
    intro w h
    have hh := h.apply_right
    rw [face_apply, neg_zero] at hh
    exact hh
  · exact .refl _ _
  · change (facePerm B).SameCycle (0, 2) (v, 2)
    apply propagate (P := fun w => (facePerm B).SameCycle (0, 2) (w, 2)) 0 (.refl _ _)
    intro w h
    rw [← Equiv.Perm.sameCycle_apply_right]
    change (facePerm B).SameCycle (0, 2) (w + 1 - 1, 2)
    simpa
  · change (facePerm B).SameCycle (v - 1, 1) (v, 3)
    rw [← Equiv.Perm.sameCycle_apply_left]
    change (facePerm B).SameCycle (v - 1 + 1, 3) (v, 3)
    rw [sub_add_cancel]

theorem same_face_iff (d e : Dart n) : sameFace B d e ↔ label d = label e := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, label_next, ← ih]
  · intro h
    have hd := reaches d
    rw [h] at hd
    exact hd.symm.trans (reaches e)

theorem mem_face (d e : Dart n) : e ∈ faceOf B d ↔ label d = label e := by
  simp [faceOf, ← same_face_iff, sameFace]

theorem face_eq_iff (d e : Dart n) : faceIndex B d = faceIndex B e ↔ label d = label e := by
  rw [Subtype.ext_iff]
  change faceOf B d = faceOf B e ↔ _
  constructor
  · intro h
    apply (mem_face _ _).mp
    rw [h, mem_face]
  · intro h
    ext x
    rw [mem_face, mem_face, h]

/-- All faces, with no restriction on the length of the doubled cycle. -/
noncomputable def faceEquiv : FaceLabel n ≃ Face B :=
  Equiv.ofBijective (fun l => faceIndex B (representative l)) (by
    constructor
    · intro a b h
      simpa using (face_eq_iff _ _).mp h
    · intro f
      obtain ⟨d, rfl⟩ := faceIndex_surjective B f
      exact ⟨label d, (face_eq_iff _ _).mpr (label_rep _)⟩)

theorem face_count : faceCount B = n + 2 := by
  rw [← card_Face, ← Fintype.card_congr faceEquiv]
  simp [FaceLabel, add_comm]

theorem euler : eulerChar B = 2 := by
  rw [eulerChar_eq, face_count]
  omega

theorem planar : IsPlanar B := by
  rw [IsPlanar, euler, graph_count]
  decide

theorem genus : totalGenus B = 0 := (isPlanar_iff_totalGenus_eq_zero _).mp planar

theorem bigon (v : Fin n) :
    faceOf B (v, 1) = {(v, 1), (v + 1, 3)} := by
  ext ⟨w, i⟩
  rw [mem_face]
  rcases ports i with rfl | rfl | rfl | rfl <;>
    simp +decide [label, eq_sub_iff_add_eq, eq_comm]

theorem long_face (b : Bool) :
    faceOf B (representative (.inl b)) =
      Finset.univ.image (fun v : Fin n => (v, if b then (2 : ZMod 4) else 0)) := by
  ext ⟨w, i⟩
  rw [mem_face, label_rep]
  cases b <;> rcases ports i with rfl | rfl | rfl | rfl <;> simp +decide [label]

theorem face_degree (l : FaceLabel n) :
    (faceEquiv l).val.card = Sum.elim (fun _ => n) (fun _ => 2) l := by
  change (faceOf B (representative l)).card = _
  cases l with
  | inl b =>
    rw [long_face, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  | inr v =>
    change (faceOf B (v, 1)).card = 2
    rw [bigon, Finset.card_pair]
    simp +decide

/-- Forward dart for the edge with dual coordinates (b, v). -/
def source (p : Bool × Fin n) : Dart n := (p.2, if p.1 then 1 else 0)

theorem source_inj : Injective (fun p : Bool × Fin n => edgeIndex B (source p)) := by
  intro a b h
  dsimp only at h
  have hm : source a ∈ (edgeIndex B (source b)).val := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  change source a ∈ edgeOf B (source b) at hm
  obtain ⟨i, v⟩ := a
  obtain ⟨j, w⟩ := b
  cases i <;> cases j
  · simpa +decide [edgeOf, source, edge_apply] using hm
  · simp +decide [edgeOf, source, edge_apply] at hm
  · simp +decide [edgeOf, source, edge_apply] at hm
  · simpa +decide [edgeOf, source, edge_apply] using hm

/-- One dual edge for each pair of vertices in opposite parts of K₂,ₙ. -/
noncomputable def edgeEquiv : Bool × Fin n ≃ Edge B :=
  Equiv.ofBijective (fun p => edgeIndex B (source p))
    ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨source_inj, by
      change Fintype.card (Bool × Fin n) = Fintype.card ↥(edges B)
      rw [Fintype.card_coe]
      simpa [edgeCount] using (edgeCount_eq B).symm⟩)

/-- The two equivalences identify the unoriented dual with K₂,ₙ. The
orientation chosen internally by dualGraph does not affect this pair. -/
theorem dual_endpoints (b : Bool) (v : Fin n) :
    let e := edgeEquiv (b, v)
    ({(dualGraph B).tail e, (dualGraph B).head e} : Finset (Face B)) =
      {faceEquiv (.inl b), faceEquiv (.inr v)} := by
  let d : Dart n := source (b, v)
  change ({faceIndex B (edgeRep B (edgeIndex B d)),
    faceIndex B ((B).edge (edgeRep B (edgeIndex B d)))} : Finset _) = _
  have h : ({faceIndex B d, faceIndex B ((B).edge d)} : Finset _) =
      {faceEquiv (.inl b), faceEquiv (.inr v)} := by
    change _ = {faceIndex B (representative (.inl b)), faceIndex B (representative (.inr v))}
    dsimp only [d]
    cases b
    · congr 1
      · exact (face_eq_iff _ _).mpr rfl
      · have he : faceIndex B ((B).edge (source (false, v))) =
            faceIndex B (representative (.inr v)) :=
          (face_eq_iff _ _).mpr (congrArg Sum.inr (add_sub_cancel_right v 1))
        rw [he]
    · rw [Finset.pair_comm]
      have he : faceIndex B ((B).edge (source (true, v))) =
          faceIndex B (representative (.inl true)) := (face_eq_iff _ _).mpr rfl
      rw [he]
      rfl
  rcases edgeRep_cases B d with he | he
  · rwa [he]
  · rwa [he, (B).edge_involutive, Finset.pair_comm]

/-- Color the distinguished bigons black and both remaining faces white. -/
noncomputable def coloring (f : Face B) : ZMod 2 :=
  Sum.elim (fun _ => 0) (fun _ => 1) (faceEquiv.symm f)

theorem checkerboard : IsCheckerboard B coloring := by
  have h (d : Dart n) : faceEquiv.symm (faceIndex B d) = label d :=
    faceEquiv.symm_apply_eq.mpr ((face_eq_iff _ _).mpr (label_rep _).symm)
  rintro ⟨v,i⟩
  rw [coloring, coloring, h, h, edge_apply]
  rcases ports i with rfl | rfl | rfl | rfl <;> rfl

theorem vertices (C : Finset (Dart n)) (hc : C ∈ components B) :
    componentVertices C = Finset.univ := by
  obtain ⟨⟨v,i⟩, _, rfl⟩ := Finset.mem_image.mp hc
  apply Finset.eq_univ_of_forall
  intro w
  let k := if forward i then (w - v).val else (v - w).val
  apply mem_componentVertices.mpr
  refine ⟨(pathPerm B ^ k) (v,i), Finset.mem_union_left _ ((mem_pathOf _).mpr
    (Equiv.Perm.SameCycle.refl _ _).pow_right), ?_⟩
  rw [Equiv.Perm.coe_pow, path_iterate]
  dsimp [k]
  cases forward i <;> simp

theorem intersection (C D : Finset (Dart n)) (hc : C ∈ components B)
    (hd : D ∈ components B) : componentIntersection C D = Finset.univ := by
  rw [componentIntersection, vertices C hc, vertices D hd, Finset.inter_self]

end BicycleUniverse

section OrientationCount
variable {m : ℕ} (M : Map4 m)

/-- Relative to a reference orientation, choose independently which
components to reverse. This works on arbitrary four-valent maps. -/
noncomputable def orientationFlips {f : Dart m → Bool} (hf : IsOrientation M f) :
    (↥(components M) → Bool) ≃ {g : Dart m → Bool // IsOrientation M g} := by
  let c (d : Dart m) : ↥(components M) :=
    ⟨componentOf M d, Finset.mem_image_of_mem _ (Finset.mem_univ d)⟩
  have sur : Surjective c := by
    rintro ⟨C,hC⟩
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hC
    exact ⟨d,rfl⟩
  have self (d : Dart m) : d ∈ componentOf M d :=
    Finset.mem_union_left _ ((mem_pathOf M).mpr (.refl _ _))
  have flip (a b : Bool) : ((!a) ^^ b) = !(a ^^ b) := by revert a b; decide
  refine Equiv.ofBijective (fun s => ⟨fun d => f d ^^ s (c d), ?_⟩) ?_
  · constructor
    · intro d
      have he : c (M.edge d) = c d :=
        Subtype.ext (componentOf_eq_of_mem M (componentOf_edge_closed M (self d)))
      dsimp only
      rw [he, hf.1, flip]
    · intro d
      have he : c (opposite d) = c d :=
        Subtype.ext (componentOf_eq_of_mem M (componentOf_opposite_closed M (self d)))
      dsimp only
      rw [he, hf.2, flip]
  constructor
  · intro s t h
    funext C
    obtain ⟨d,rfl⟩ := sur C
    have he : (f d ^^ s (c d)) = (f d ^^ t (c d)) := congrFun (congrArg Subtype.val h) d
    cases hfd : f d <;> simpa [hfd] using he
  · rintro ⟨g,hg⟩
    choose rep hr using sur
    refine ⟨fun C => f (rep C) ^^ g (rep C), Subtype.ext (funext fun d => ?_)⟩
    have hmem : rep (c d) ∈ componentOf M d := by
      have he : componentOf M (rep (c d)) = componentOf M d := congrArg Subtype.val (hr (c d))
      rw [← he]
      exact self _
    have aux {a b : Dart m} (h : b ∈ pathOf M a) :
        (f b ^^ g b) = (f a ^^ g a) := by
      have e : directedPathOf M a = directedPathOf M b :=
        Subtype.ext ((pathOf_eq_iff M).mpr ((mem_pathOf M).mp h))
      rw [orientation_constant M hf e, orientation_constant M hg e]
    change (f d ^^ (f (rep (c d)) ^^ g (rep (c d)))) = g d
    rcases Finset.mem_union.mp hmem with h | h
    · rw [aux h]; simp
    · rw [aux h, hf.1, hg.1]; simp

theorem orientation_count_eq :
    Nat.card {f : Dart m → Bool // IsOrientation M f} = 2 ^ componentCount M := by
  obtain ⟨_, hf⟩ := orientation_exists M
  rw [← Nat.card_congr (orientationFlips M hf), Nat.card_fun]
  simp [Nat.card_eq_fintype_card, card_components]

end OrientationCount

namespace BicycleUniverse
local notation "B" => bicycleUniverse n

theorem orientation_count :
    Nat.card {f : Dart n → Bool // IsOrientation B f} = 2 ^ Nat.gcd n 2 := by
  rw [orientation_count_eq, component_count]

theorem odd_components (h : Odd n) : componentCount B = 1 :=
  component_count.trans (Nat.coprime_two_right.mpr h).gcd_eq_one

theorem even_components (h : Even n) : componentCount B = 2 :=
  component_count.trans (Nat.gcd_eq_right_iff_dvd.mpr (even_iff_two_dvd.mp h))

end BicycleUniverse

/-- Symmetries of a rotation system, with no choice of strand orientation. -/
def mapAut {m : ℕ} (M : Map4 m) : Subgroup (Equiv.Perm (Dart m)) where
  carrier := {f | (∀ d, f (rotate d) = rotate (f d)) ∧ ∀ d, f (M.edge d) = M.edge (f d)}
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    intro f g hf hg
    constructor
    · intro d; rw [Equiv.Perm.mul_apply, hg.1, hf.1]; rfl
    · intro d; rw [Equiv.Perm.mul_apply, hg.2, hf.2]; rfl
  inv_mem' := by
    intro f hf
    constructor
    · intro d
      apply f.injective
      simp [hf.1]
    · intro d
      apply f.injective
      simp [hf.2]

/-- On a connected map, fixing one dart forces the entire symmetry. -/
theorem mapAut_ext {m : ℕ} {M : Map4 m} (hc : Connected M)
    {f g : mapAut M} (d : Dart m) (hd : f.val d = g.val d) : f = g := by
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro e
  suffices h : f.val d = g.val d ↔ f.val e = g.val e from h.mp hd
  have he := hc d e
  clear hd
  induction he with
  | rel a b h =>
    rcases h with rfl | rfl
    · rw [f.property.2, g.property.2, M.edge.injective.eq_iff]
    · rw [f.property.1, g.property.1]
      exact (rotatePerm m).injective.eq_iff.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

namespace BicycleUniverse
local notation "B" => bicycleUniverse n

open DihedralGroup

/-- The reflection is the half turn of ports combined with vertex negation.
Mathlib writes reflections as s rᵢ, so translation acts first. -/
def act : DihedralGroup n → Dart n → Dart n
  | .r a, (v,i) => (v + (ZMod.finEquiv n).symm a, i)
  | .sr a, (v,i) => (-(v + (ZMod.finEquiv n).symm a), i + 2)

theorem act_one (d : Dart n) : act 1 d = d := by
  change act (.r 0) d = d
  simp [act]

theorem act_mul (g h : DihedralGroup n) (d : Dart n) :
    act (g * h) d = act g (act h d) := by
  have h4 : ∀ j : ZMod 4, j + 2 + 2 = j := by decide
  cases g <;> cases h <;> simp [act, h4] <;> abel

/-- Translation and reversal as bona fide map automorphisms. -/
def symmetry (g : DihedralGroup n) : mapAut B where
  val := {
    toFun := act g
    invFun := act g⁻¹
    left_inv := fun d => by rw [← act_mul, inv_mul_cancel, act_one]
    right_inv := fun d => by rw [← act_mul, mul_inv_cancel, act_one] }
  property := by
    constructor
    · intro d
      change act g (rotate d) = rotate (act g d)
      cases g <;> simp [act, rotate]; abel
    · rintro ⟨v,i⟩
      change act g ((B).edge (v,i)) = (B).edge (act g (v,i))
      have hf : ∀ j : ZMod 4, forward (j + 2) = !forward j := by decide
      have hp : ∀ j : ZMod 4, 3 - j + 2 = 3 - (j + 2) := by decide
      cases g <;> simp only [edge_apply, act, hf, hp, Prod.mk.injEq, and_true] <;>
        cases forward i <;> simp <;> abel

theorem symmetry_injective : Injective (symmetry (n := n)) := by
  intro g h he
  have h0 : act g (0,0) = act h (0,0) :=
    congrArg (fun f : mapAut B => f.val (0,0)) he
  cases g <;> cases h
  · simpa +decide [act] using h0
  · simp +decide [act] at h0
  · simp +decide [act] at h0
  · simpa +decide [act] using h0

private theorem even_image (hn : 3 ≤ n) (f : mapAut B) :
    (f.val (0,0)).2 = 0 ∨ (f.val (0,0)).2 = 2 := by
  have comm (d : Dart n) : f.val (facePerm B d) = facePerm B (f.val d) := by
    change f.val (rotate ((B).edge d)) = rotate ((B).edge (f.val d))
    rw [f.property.1, f.property.2]
  have moved : facePerm B (facePerm B (f.val (0,0))) ≠ f.val (0,0) := by
    rw [← comm, ← comm, f.val.injective.ne_iff, face_apply (0 : Fin n) 0, neg_zero, face_apply]
    have h : (↑(2 : ℕ) : Fin n) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (Fin n) n]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hn
    intro he
    apply h
    simpa [forward, one_add_one_eq_two] using congrArg Prod.fst he
  obtain ⟨v,i,h⟩ : ∃ v i, f.val (0,0) = (v,i) := ⟨_,_,rfl⟩
  rw [h] at moved ⊢
  rcases ports i with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact (moved (show (v + 1 - 1, (1 : ZMod 4)) = (v, 1) by rw [add_sub_cancel_right])).elim
  · exact Or.inr rfl
  · exact (moved (show (v - 1 + 1, (3 : ZMod 4)) = (v, 3) by rw [sub_add_cancel])).elim

theorem symmetry_surjective (hn : 3 ≤ n) : Surjective (symmetry (n := n)) := by
  intro f
  let v := (f.val (0,0)).1
  rcases even_image hn f with h | h
  · refine ⟨.r (ZMod.finEquiv n v), mapAut_ext connected (0,0) ?_⟩
    apply Prod.ext
    · simp [symmetry, act, v]
    · exact h.symm
  · refine ⟨.sr (ZMod.finEquiv n (-v)), mapAut_ext connected (0,0) ?_⟩
    apply Prod.ext
    · simp [symmetry, act, v]
    · exact h.symm

/-- For n ≥ 3 the entire symmetry group is dihedral. -/
noncomputable def dihedralEquiv (hn : 3 ≤ n) : DihedralGroup n ≃* mapAut B where
  toEquiv := Equiv.ofBijective symmetry ⟨symmetry_injective, symmetry_surjective hn⟩
  map_mul' g h := Subtype.ext (Equiv.Perm.ext (act_mul g h))

theorem aut_count (hn : 3 ≤ n) : Nat.card (mapAut B) = 2 * n :=
  (Nat.card_congr (dihedralEquiv hn).toEquiv.symm).trans DihedralGroup.nat_card

theorem translation_preserves (a : ZMod n) (d : Dart n) :
    incoming (act (.r a) d) = incoming d := rfl

theorem reflection_reverses (a : ZMod n) (d : Dart n) :
    incoming (act (.sr a) d) = !incoming d := by
  have h : ∀ i : ZMod 4, (!forward (i + 2)) = !(!forward i) := by decide
  exact h d.2

/-- At the closing bigon, insert the new vertex between the previous
last vertex and zero. The displayed darts determine the reverse pairings
by involutivity. The new ports c₀,c₁,c₂,c₃ have labels 1,2,3,0. -/
theorem insert_last (k : ℕ) :
    let v := Fin.last k
    let w := Fin.last (k + 1)
    let old := bicycleUniverse (k + 1)
    let next := bicycleUniverse (k + 2)
    sameFace old (v, 1) (0, 3) ∧
    old.edge (v, 0) = (0, 3) ∧ old.edge (v, 1) = (0, 2) ∧
    next.edge (v.castSucc, 0) = (w, 3) ∧ next.edge (v.castSucc, 1) = (w, 2) ∧
    next.edge (w, 0) = (0, 3) ∧ next.edge (w, 1) = (0, 2) := by
  have hv : (Fin.last k).castSucc + 1 = Fin.last (k + 1) := by
    apply Fin.ext
    rw [Fin.val_add_one_of_lt' (by simp)]
    simp
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same_face_iff]
    change Sum.inr (Fin.last k) = (Sum.inr (0 - 1) : FaceLabel (k + 1))
    exact congrArg Sum.inr (eq_sub_iff_add_eq.mpr (Fin.last_add_one k))
  all_goals simp +decide [edge_apply, hv, Fin.last_add_one]

/-- Away from the closing bigon, both forward edges retain their partners.
Every edge has a unique forward representative by edgeEquiv. -/
theorem insert_unchanged (v : Fin n) (hv : v.val + 1 < n) (i : ZMod 4)
    (hi : forward i = true) :
    (bicycleUniverse (n+1)).edge (v.castSucc, i) =
      Prod.map Fin.castSucc id ((B).edge (v, i)) := by
  simp only [edge_apply, hi, ↓reduceIte, Prod.map_apply, id_eq, Prod.mk.injEq, and_true]
  apply Fin.ext
  rw [Fin.val_add_one_of_lt' (by simp), Fin.val_castSucc, Fin.val_castSucc,
    Fin.val_add_one_of_lt' hv]

/-- The standard forward traversal gives two consecutive copies of the
vertex list when n is odd. Labels start at zero. -/
theorem odd_vertex_sequence (h : Odd n) :
    (Traversal.cycle (pathPerm B) (0,0)).map Prod.fst =
      List.finRange n ++ List.finRange n := by
  have hl : Nat.lcm n 2 = n * 2 := by
    have hm := Nat.gcd_mul_lcm n 2
    rw [(Nat.coprime_two_right.mpr h).gcd_eq_one, one_mul] at hm
    exact hm
  rw [Traversal.cycle, path_period, hl]
  apply List.ext_getElem
  · simp; omega
  · intro k hk hk'
    rw [List.getElem_map, Traversal.getElem_walk, path_iterate]
    change (0 : Fin n) + k = _
    rw [zero_add]
    by_cases hkn : k < n
    · rw [List.getElem_append_left (by simpa)]
      apply Fin.ext
      simp [Fin.val_natCast, Nat.mod_eq_of_lt hkn]
    · rw [List.getElem_append_right (by simp; omega)]
      apply Fin.ext
      simp only [List.length_append, List.length_finRange] at hk'
      simp [Fin.val_natCast, Nat.mod_eq_sub_mod (show n ≤ k by omega),
        Nat.mod_eq_of_lt (show k - n < n by omega)]

/-- Among all map automorphisms only the translations preserve the orientation. -/
theorem preserves_iff_translation (hn : 3 ≤ n) (f : mapAut B) :
    (∀ d, incoming (f.val d) = incoming d) ↔ ∃ a, f = symmetry (.r a) := by
  constructor
  · obtain ⟨g,rfl⟩ := symmetry_surjective hn f
    cases g with
    | r a => exact fun _ => ⟨a,rfl⟩
    | sr a =>
      intro h
      have h0 : incoming (act (.sr a) (0,0)) = incoming (0,0) := h (0,0)
      rw [reflection_reverses] at h0
      simp at h0
  · rintro ⟨a,rfl⟩
    exact translation_preserves a

end BicycleUniverse
end Neuna.KnotUniverses

