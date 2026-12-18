/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Mathlib

/-!
# Height lifts, fiber separation and ambient isotopy

This file isolates the part of crossing-assignment realization that does not
depend on any particular combinatorial graph representation.

For a continuous projection from a compact space to a Hausdorff base, a
continuous height gives a closed embedding exactly when it separates each
fiber. The condition `CrossingFibers` reduces separation to comparing the two
branches of a crossing. It implies neither transversality nor linearity.
Urysohn separation provides normalized heights on disjoint closed sets in
a normal domain. The original finite-set theorem is a corollary.

Interpolation preserves strict inequalities, giving an isotopy of embeddings.
For normalized heights over a normal Hausdorff base we prove more. The
difference descends to the projection image, extends by Tietze, and generates
an ambient isotopy by vertical translation. No choice of graph representation
or orientation is involved.

## Further geometric results and dependencies

### Piecewise-linear realization

Suppose a finite graph has a geometric realization with a regular PL projection
to the plane, finitely many ordinary double points and no other coincidences.
Subdivide every edge at the projection's breakpoints and crossing preimages.
Set the prescribed vertex heights to one and zero and choose any compatible
heights in the unit interval elsewhere, with a single value at each shared
vertex. Affine interpolation on each subedge gives a continuous PL height.
The projection and height are affine on a common subdivision, so their product
is PL. Apply `lift_isClosedEmbedding`. Formalization needs the realization,
finite subdivisions, gluing at vertices and the corresponding PL predicates.

### Tameness

Given such a PL lift and any continuous normalized lift of the same projection
and assignment, `normalized_lifts_ambient_isotopic` carries one to the other in
the plane times the real line. For a finite union of circles this gives tameness
in the sense of ambient equivalence to a polygonal link, once the PL construction
and identification with three-space are supplied. Continuity and injectivity
alone do not imply tameness.

### Arbitrary strict crossing heights

For a finite set of double values and a normal Hausdorff base, a prospective
extension of the ambient result uses a positive affine change on each vertical
line. At a double value prescribe the scale A as the new over-minus-under gap
divided by the old one. Both gaps are positive. Extend log A from this finite
closed discrete set by Tietze and exponentiate. The residual
`h₁ x - A (p x) * h₀ x` now agrees on both branches, so
`exists_continuous_factor` gives a continuous offset B. On the unit interval
use scale `1 - t + t * A y` and offset `t * B y`. The inverse subtracts the
offset and divides by the positive scale. The finite prescription, its
well-definedness and this affine homeomorphism family remain to be formalized.
For infinitely many crossings continuity of the prescribed ratios requires
additional hypotheses.

### Flattening and planar classification

For an injective projection every displacement is fiber-constant.
`exists_ambient_flattening` proves the resulting ambient flattening, even
without PL hypotheses. To conclude that a tame knot with a crossing-free
regular planar projection is the unknot, one still needs planar
Jordan–Schoenflies theory or its polygonal analogue and an ambient extension.
For a finite link, planar circles may be nested. After flattening, separate
components into distinct parallel planes using constant heights on the
individual circles and the same shear argument. Their planar spanning disks
are then disjoint. The disjoint-disk characterization of the unlink or a
direct simultaneous straightening argument remains necessary.

### Combinatorial universes

A separate realization theorem must construct a regular PL planar projection
from a genus-zero four-valent combinatorial map with prescribed cyclic orders.
This requires a planar drawing of each graph component, local crossing models
respecting the rotation system, and a proof that resolving opposite ports
produces a finite disjoint union of circles. Include crossing-free circles
separately. The present results start with the projection already given.

### Two-plane realizations

For a finite regular PL projection, choose disjoint crossing neighborhoods and
place each overpassing arc in the upper plane and each underpassing arc in the
lower plane. Between neighborhoods choose transition sites away from crossings.
A construction with vertical connectors needs disjointness checks and a
subdivision or reparametrization that allows a connector to project to one
point. Such a segment cannot be a graph of height over a nonconstant projected
arc with the original parametrization. The slab-valued PL construction avoids
this extra requirement.
-/

@[expose] public section

open Set

namespace Neuna.Topology

variable {X Y Z : Type*}

/-! ## Projection fibers and separation -/

/-- Only a condition on coincidences of the projection. It says nothing about
transversality, and allows marked points with singleton fibers. -/
def CrossingFibers (p : X → Y) (O U : Set X) : Prop :=
  ∀ a b, p a = p b → a ≠ b → (a ∈ O ∧ b ∈ U) ∨ (a ∈ U ∧ b ∈ O)

/-- No comparison is required between different fibers. -/
def StrictHeights (p : X → Y) (O U : Set X) (h : X → ℝ) : Prop :=
  ∀ o ∈ O, ∀ u ∈ U, p o = p u → h u < h o

/-- The value constraints alone, independent of continuity. -/
def NormalizedHeight (O U : Set X) (h : X → ℝ) : Prop :=
  (∀ x, h x ∈ Icc (0 : ℝ) 1) ∧ EqOn h 1 O ∧ EqOn h 0 U

theorem lift_injective_iff (p : X → Y) (h : X → Z) :
    Function.Injective (fun x => (p x, h x)) ↔
      ∀ a b, p a = p b → a ≠ b → h a ≠ h b := by
  constructor
  · exact fun hinj a b hp hab hh => hab (hinj (Prod.ext hp hh))
  · intro sep a b he
    by_contra hab
    exact sep a b (congrArg Prod.fst he) hab (congrArg Prod.snd he)

namespace CrossingFibers

variable {p : X → Y} {O U : Set X} (hr : CrossingFibers p O U)

include hr

theorem injOn_over (hd : Disjoint O U) : InjOn p O := by
  intro a ha b hb he
  by_contra h
  rcases hr a b he h with h' | h'
  · exact disjoint_left.mp hd hb h'.2
  · exact disjoint_left.mp hd ha h'.1

theorem injOn_under (hd : Disjoint O U) : InjOn p U := by
  intro a ha b hb he
  by_contra h
  rcases hr a b he h with h' | h'
  · exact disjoint_left.mp hd h'.1 ha
  · exact disjoint_left.mp hd h'.2 hb

/-- A nontrivial fiber is exactly the pair of its unique marked points. -/
theorem fiber_pair (hd : Disjoint O U) {y : Y} (hy : (p ⁻¹' {y}).Nontrivial) :
    ∃ o ∈ O, ∃ u ∈ U, o ≠ u ∧ p ⁻¹' {y} = {o, u} := by
  obtain ⟨a, ha, b, hb, hab⟩ := hy
  change p a = y at ha
  change p b = y at hb
  obtain ⟨o, ho, u, hu, h₁, h₂⟩ :
      ∃ o ∈ O, ∃ u ∈ U, p o = y ∧ p u = y := by
    rcases hr a b (ha.trans hb.symm) hab with h | h
    · exact ⟨a, h.1, b, h.2, ha, hb⟩
    · exact ⟨b, h.2, a, h.1, hb, ha⟩
  refine ⟨o, ho, u, hu, fun he => disjoint_left.mp hd (he ▸ ho) hu, ?_⟩
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  constructor
  · intro hx
    by_cases he : x = o
    · exact Or.inl he
    rcases hr x o (hx.trans h₁.symm) he with h | h
    · exact Or.inl (hr.injOn_over hd h.1 ho (hx.trans h₁.symm))
    · exact Or.inr (hr.injOn_under hd h.1 hu (hx.trans h₂.symm))
  · rintro (rfl | rfl) <;> assumption

theorem fiber_encard_le_two (hd : Disjoint O U) (y : Y) :
    (p ⁻¹' {y}).encard ≤ 2 := by
  by_cases hy : (p ⁻¹' {y}).Nontrivial
  · obtain ⟨o, _, u, _, hne, he⟩ := hr.fiber_pair hd hy
    rw [he, encard_pair hne]
  · exact (encard_le_one_iff.mpr (fun _ _ ha hb => not_nontrivial_iff.mp hy ha hb)).trans
      (by norm_num)

/-- Finiteness on the overpassing side alone suffices. -/
theorem finite_double_values (hO : O.Finite) :
    {y | (p ⁻¹' {y}).Nontrivial}.Finite := by
  apply (hO.image p).subset
  rintro y ⟨a, ha, b, hb, hab⟩
  change p a = y at ha
  change p b = y at hb
  rcases hr a b (ha.trans hb.symm) hab with h | h
  · exact ⟨a, h.1, ha⟩
  · exact ⟨b, h.2, hb⟩

theorem lift_injective {h : X → ℝ} (hs : StrictHeights p O U h) :
    Function.Injective (fun x => (p x, h x)) := by
  apply (lift_injective_iff p h).mpr
  intro a b he hn
  rcases hr a b he hn with h' | h'
  · exact (hs a h'.1 b h'.2 he).ne'
  · exact (hs b h'.2 a h'.1 he.symm).ne

end CrossingFibers

/-! ## Continuous heights and closed embeddings -/

section Realization

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_normalized_height [NormalSpace X] {O U : Set X}
    (hO : IsClosed O) (hU : IsClosed U) (hd : Disjoint O U) :
    ∃ h : C(X, ℝ), NormalizedHeight O U h := by
  obtain ⟨h, hzero, hone, hb⟩ := exists_continuous_zero_one_of_isClosed hU hO hd.symm
  exact ⟨h, hb, hone, hzero⟩

section Compact

variable [CompactSpace X] [T2Space Y] {p : X → Y} {O U : Set X}

theorem lift_isClosedEmbedding_of_separates [TopologicalSpace Z] [T2Space Z]
    (hp : Continuous p) {h : X → Z} (hh : Continuous h)
    (hs : ∀ a b, p a = p b → a ≠ b → h a ≠ h b) :
    Topology.IsClosedEmbedding (fun x => (p x, h x)) :=
  (hp.prodMk hh).isClosedEmbedding ((lift_injective_iff p h).mpr hs)

theorem lift_isClosedEmbedding_of_strict (hp : Continuous p) {h : X → ℝ}
    (hh : Continuous h) (hr : CrossingFibers p O U) (hs : StrictHeights p O U h) :
    Topology.IsClosedEmbedding (fun x => (p x, h x)) :=
  (hp.prodMk hh).isClosedEmbedding (hr.lift_injective hs)

theorem lift_isClosedEmbedding (hp : Continuous p) {h : X → ℝ}
    (hh : Continuous h) (hr : CrossingFibers p O U) (ho : EqOn h 1 O) (hu : EqOn h 0 U) :
    Topology.IsClosedEmbedding (fun x => (p x, h x)) := by
  apply lift_isClosedEmbedding_of_strict hp hh hr
  intro o h₁ u h₂ _
  rw [ho h₁, hu h₂]
  exact zero_lt_one

theorem exists_lift_embedding_of_isClosed [NormalSpace X] (hp : Continuous p)
    (hO : IsClosed O) (hU : IsClosed U) (hd : Disjoint O U) (hr : CrossingFibers p O U) :
    ∃ h : C(X, ℝ), NormalizedHeight O U h ∧
      Topology.IsClosedEmbedding (fun x => (p x, h x)) := by
  obtain ⟨h, hh⟩ := exists_normalized_height hO hU hd
  exact ⟨h, hh, lift_isClosedEmbedding hp h.continuous hr hh.2.1 hh.2.2⟩

end Compact
end Realization

section Original

variable [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y]

/-- A compact Hausdorff domain admits a continuous height separating two
finite, disjoint sets of prescribed over- and under-crossing preimages.

The condition `hreg` expresses the only property of a regular projection
needed for injectivity: every fiber containing two distinct points is an
over/under pair. The projection itself is retained as the first coordinate,
so the embedding realizes `p` exactly. -/
theorem exists_lift_embedding
    (p : X → Y) (hp : Continuous p)
    (O U : Set X) (hO : O.Finite) (hU : U.Finite) (hOU : Disjoint O U)
    (hreg : ∀ a b, p a = p b → a ≠ b →
      (a ∈ O ∧ b ∈ U) ∨ (a ∈ U ∧ b ∈ O)) :
    ∃ h : C(X, ℝ),
      (∀ x, h x ∈ Icc (0 : ℝ) 1) ∧
      EqOn h 1 O ∧ EqOn h 0 U ∧
      Topology.IsClosedEmbedding (fun x => (p x, h x)) := by
  obtain ⟨h, hh, he⟩ :=
    exists_lift_embedding_of_isClosed hp hO.isClosed hU.isClosed hOU hreg
  exact ⟨h, hh.1, hh.2.1, hh.2.2, he⟩

end Original

/-! ## Linear interpolation and isotopies of embeddings

Continuity is joint on the entire real parameter line. The embedding conclusions
for crossing assignments are restricted to the closed unit interval.
-/

/-- Linear interpolation of two real-valued functions. -/
def interpolateHeight (h₀ h₁ : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  (1 - t) * h₀ x + t * h₁ x

@[simp] theorem interpolateHeight_zero (h₀ h₁ : X → ℝ) :
    interpolateHeight h₀ h₁ 0 = h₀ := by
  funext x
  simp [interpolateHeight]

@[simp] theorem interpolateHeight_one (h₀ h₁ : X → ℝ) :
    interpolateHeight h₀ h₁ 1 = h₁ := by
  funext x
  simp [interpolateHeight]

theorem NormalizedHeight.interpolate {O U : Set X} {h₀ h₁ : X → ℝ}
    (ha : NormalizedHeight O U h₀) (hb : NormalizedHeight O U h₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    NormalizedHeight O U (interpolateHeight h₀ h₁ t) := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · exact convex_Icc (𝕜 := ℝ) 0 1 (ha.1 x) (hb.1 x)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  · intro x hx
    simp [interpolateHeight, ha.2.1 hx, hb.2.1 hx]
  · intro x hx
    simp [interpolateHeight, ha.2.2 hx, hb.2.2 hx]

theorem StrictHeights.interpolate {p : X → Y} {O U : Set X} {h₀ h₁ : X → ℝ}
    (ha : StrictHeights p O U h₀) (hb : StrictHeights p O U h₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictHeights p O U (interpolateHeight h₀ h₁ t) := by
  intro o ho u hu he
  have hg : 0 < (1 - t) * (h₀ o - h₀ u) + t * (h₁ o - h₁ u) :=
    convex_Ioi (𝕜 := ℝ) 0 (sub_pos.mpr (ha o ho u hu he))
      (sub_pos.mpr (hb o ho u hu he)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  unfold interpolateHeight
  linarith

section Interpolation

variable [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y} {h₀ h₁ : X → ℝ}

theorem continuous_interpolated_lift (hp : Continuous p) (ha : Continuous h₀)
    (hb : Continuous h₁) :
    Continuous (fun tx : ℝ × X => (p tx.2, interpolateHeight h₀ h₁ tx.1 tx.2)) := by
  unfold interpolateHeight
  fun_prop

theorem continuous_interpolateHeight (ha : Continuous h₀) (hb : Continuous h₁) (t : ℝ) :
    Continuous (interpolateHeight h₀ h₁ t) := by
  unfold interpolateHeight
  fun_prop

variable [CompactSpace X] [T2Space Y] {O U : Set X}

theorem interpolated_lift_isClosedEmbedding (hp : Continuous p)
    (hr : CrossingFibers p O U) (ha : Continuous h₀) (hb : Continuous h₁)
    (hna : NormalizedHeight O U h₀) (hnb : NormalizedHeight O U h₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Topology.IsClosedEmbedding (fun x => (p x, interpolateHeight h₀ h₁ t x)) := by
  have hn := hna.interpolate hnb ht
  exact lift_isClosedEmbedding hp (continuous_interpolateHeight ha hb t) hr hn.2.1 hn.2.2

theorem interpolated_lift_isClosedEmbedding_of_strict (hp : Continuous p)
    (hr : CrossingFibers p O U) (ha : Continuous h₀) (hb : Continuous h₁)
    (hsa : StrictHeights p O U h₀) (hsb : StrictHeights p O U h₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Topology.IsClosedEmbedding (fun x => (p x, interpolateHeight h₀ h₁ t x)) :=
  lift_isClosedEmbedding_of_strict hp (continuous_interpolateHeight ha hb t) hr
    (hsa.interpolate hsb ht)

theorem lift_isClosedEmbedding_of_injective [TopologicalSpace Z] [T2Space Z]
    (hp : Continuous p) (hi : Function.Injective p) {h : X → Z} (hh : Continuous h) :
    Topology.IsClosedEmbedding (fun x => (p x, h x)) :=
  lift_isClosedEmbedding_of_separates hp hh fun _ _ he hn => (hn (hi he)).elim

theorem planar_lift_isClosedEmbedding (hp : Continuous p) (hi : Function.Injective p) :
    Topology.IsClosedEmbedding (fun x => (p x, (0 : ℝ))) :=
  lift_isClosedEmbedding_of_injective hp hi continuous_const

theorem flattening_isClosedEmbedding (hp : Continuous p) (hi : Function.Injective p)
    (hh : Continuous h₀) (t : ℝ) :
    Topology.IsClosedEmbedding (fun x => (p x, interpolateHeight h₀ 0 t x)) :=
  lift_isClosedEmbedding_of_injective hp hi (continuous_interpolateHeight hh continuous_const t)

end Interpolation

/-! ## Descent to the projection image and extension to the base -/

/-- Agreement at the marked points suffices, regardless of the values elsewhere. -/
theorem height_difference_factors {p : X → Y} {O U : Set X} {h₀ h₁ : X → ℝ}
    (hr : CrossingFibers p O U) (ho : EqOn h₁ h₀ O) (hu : EqOn h₁ h₀ U) :
    Function.FactorsThrough (fun x => h₁ x - h₀ x) p := by
  intro a b he
  dsimp only
  by_cases hab : a = b
  · rw [hab]
  rcases hr a b he hab with h | h
  · rw [ho h.1, hu h.2, sub_self, sub_self]
  · rw [hu h.1, ho h.2, sub_self, sub_self]

section Descent

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
  {p : X → Y}

/-- Descend a continuous map through the quotient onto the image. -/
theorem exists_continuous_on_range [TopologicalSpace Z] (hp : Continuous p)
    {g : X → Z} (hg : Continuous g) (hf : Function.FactorsThrough g p) :
    ∃ f : C(range p, Z), ∀ x, f (rangeFactorization p x) = g x := by
  let q : C(X, range p) := ⟨rangeFactorization p, hp.rangeFactorization⟩
  have hq : Topology.IsQuotientMap q :=
    .of_surjective_continuous rangeFactorization_surjective q.continuous
  let F : C(X, Z) := ⟨g, hg⟩
  have hF : Function.FactorsThrough F q := fun _ _ he => hf (congrArg Subtype.val he)
  exact ⟨hq.lift F hF, fun x => DFunLike.congr_fun (hq.lift_comp F hF) x⟩

/-- Tietze extends the descended function from the compact image. -/
theorem exists_continuous_factor [NormalSpace Y] (hp : Continuous p)
    {g : X → ℝ} (hg : Continuous g) (hf : Function.FactorsThrough g p) :
    ∃ G : C(Y, ℝ), ∀ x, G (p x) = g x := by
  obtain ⟨f, he⟩ := exists_continuous_on_range hp hg hf
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (isCompact_range hp).isClosed f
  refine ⟨G, fun x => ?_⟩
  exact (DFunLike.congr_fun hG (rangeFactorization p x)).trans (he x)

end Descent

/-! ## Ambient isotopy by vertical translation

These homeomorphisms act on the entire product with the real line. They need
neither preserve the unit slab nor have compact support. Both families are
jointly continuous for all real times, so in particular on the unit interval.
-/

section Shear

variable [TopologicalSpace Y]

/-- Translation along the vertical fibers, with inverse given by subtraction. -/
def verticalShear (G : C(Y, ℝ)) (t : ℝ) : (Y × ℝ) ≃ₜ (Y × ℝ) where
  toFun w := (w.1, w.2 + t * G w.1)
  invFun w := (w.1, w.2 - t * G w.1)
  left_inv w := by simp
  right_inv w := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem continuous_verticalShear (G : C(Y, ℝ)) :
    Continuous (fun w : ℝ × (Y × ℝ) => verticalShear G w.1 w.2) := by
  change Continuous (fun w : ℝ × (Y × ℝ) => (w.2.1, w.2.2 + w.1 * G w.2.1))
  fun_prop

theorem continuous_verticalShear_symm (G : C(Y, ℝ)) :
    Continuous (fun w : ℝ × (Y × ℝ) => (verticalShear G w.1).symm w.2) := by
  change Continuous (fun w : ℝ × (Y × ℝ) => (w.2.1, w.2.2 - w.1 * G w.2.1))
  fun_prop

@[simp] theorem verticalShear_fst (G : C(Y, ℝ)) (t : ℝ) (w : Y × ℝ) :
    (verticalShear G t w).1 = w.1 := rfl

@[simp] theorem verticalShear_zero (G : C(Y, ℝ)) :
    verticalShear G 0 = Homeomorph.refl (Y × ℝ) := by
  ext w <;> simp [verticalShear]

theorem verticalShear_lift {p : X → Y} {h₀ h₁ : X → ℝ} {G : C(Y, ℝ)}
    (hG : ∀ x, G (p x) = h₁ x - h₀ x) (t : ℝ) (x : X) :
    verticalShear G t (p x, h₀ x) = (p x, interpolateHeight h₀ h₁ t x) := by
  refine Prod.ext rfl ?_
  change h₀ x + t * G (p x) = _
  rw [hG, interpolateHeight]
  ring

end Shear

section Ambient

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
  [NormalSpace Y] {p : X → Y} {h₀ h₁ : X → ℝ}

/-- A fiber-constant displacement extends to a single ambient vertical velocity.
The resulting motion realizes the prescribed interpolation at every time. -/
theorem exists_ambient_shear (hp : Continuous p) (ha : Continuous h₀)
    (hb : Continuous h₁) (hf : Function.FactorsThrough (fun x => h₁ x - h₀ x) p) :
    ∃ G : C(Y, ℝ), ∀ t x,
      verticalShear G t (p x, h₀ x) = (p x, interpolateHeight h₀ h₁ t x) := by
  obtain ⟨G, hG⟩ := exists_continuous_factor hp (hb.sub ha) hf
  exact ⟨G, verticalShear_lift hG⟩

/-- Ambient isotopy of normalized lifts. All times preserve the projection.
The range bounds play no role in the displacement argument. -/
theorem normalized_lifts_ambient_isotopic (hp : Continuous p)
    {O U : Set X} (hr : CrossingFibers p O U) (ha : Continuous h₀) (hb : Continuous h₁)
    (hna : NormalizedHeight O U h₀) (hnb : NormalizedHeight O U h₁) :
    ∃ H : ℝ → (Y × ℝ) ≃ₜ (Y × ℝ),
      Continuous (fun w : ℝ × (Y × ℝ) => H w.1 w.2) ∧
      Continuous (fun w : ℝ × (Y × ℝ) => (H w.1).symm w.2) ∧
      H 0 = Homeomorph.refl (Y × ℝ) ∧
      (∀ t w, (H t w).1 = w.1) ∧
      (∀ t x, H t (p x, h₀ x) = (p x, interpolateHeight h₀ h₁ t x)) ∧
      (∀ x, H 1 (p x, h₀ x) = (p x, h₁ x)) := by
  have hf := height_difference_factors hr
    (hnb.2.1.trans hna.2.1.symm) (hnb.2.2.trans hna.2.2.symm)
  obtain ⟨G, he⟩ := exists_ambient_shear hp ha hb hf
  exact ⟨verticalShear G, continuous_verticalShear G, continuous_verticalShear_symm G,
    verticalShear_zero G, verticalShear_fst G, he, fun x => by simpa using he 1 x⟩

/-- With no crossings, a vertical shear takes the lift to the zero section.
The continuity, inverse and identity laws are those of the same shear family. -/
theorem exists_ambient_flattening (hp : Continuous p) (hi : Function.Injective p)
    (ha : Continuous h₀) :
    ∃ G : C(Y, ℝ), (∀ t x, verticalShear G t (p x, h₀ x) =
      (p x, interpolateHeight h₀ 0 t x)) ∧
      ∀ x, verticalShear G 1 (p x, h₀ x) = (p x, 0) := by
  obtain ⟨G, he⟩ := exists_ambient_shear (h₁ := 0) hp ha continuous_const
    (fun _ _ h => congrArg (fun x => (0 : ℝ) - h₀ x) (hi h))
  exact ⟨G, he, fun x => by simpa using he 1 x⟩

end Ambient

end Neuna.Topology
