/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussDart.Basic
public import Neuna.CombinatorialMaps.Homology.Components



/-!
# Signed intersections of strand components
-/

open Neuna.Clean

@[expose] public section

namespace Neuna.Metrics

open Neuna.CombinatorialMaps

open Neuna.Representations.GaussDart
open Neuna.Representations

/-- Convert the local oriented crossing sign to its integer value. -/
def crossingSignInt (D : OrientedDiagram n) (v : Fin n) : ℤ := crossingSignWeight D.incoming v

/-- A crossing's integer sign is `1` or `-1`, so a signed sum is congruent to its crossing count. -/
theorem crossingSignInt_eq_or (D : OrientedDiagram n) (v : Fin n) :
    crossingSignInt D v = 1 ∨ crossingSignInt D v = -1 := by
  unfold crossingSignInt crossingSignWeight crossingSignFrom
  simp only [Sign.toInt]
  split <;> simp

/-- The signed crossing sum over the common vertices of two strand components. -/
def signedCrossingSum (D : OrientedDiagram n)
    (C₁ C₂ : Finset (Dart n)) : ℤ :=
  ∑ v ∈ componentIntersection C₁ C₂, crossingSignInt D v

theorem signedCrossingSum_comm (D : OrientedDiagram n)
    (C₁ C₂ : Finset (Dart n)) :
    signedCrossingSum D C₁ C₂ = signedCrossingSum D C₂ C₁ := by
  simp [signedCrossingSum, componentIntersection_comm]

/-- The signed sum has the same parity as the number of common crossings. -/
private theorem sum_mod_two_eq_card {α : Type*}
    (S : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ S, f x % 2 = 1) :
    (∑ x ∈ S, f x) % 2 = (S.card : ℤ) % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hfa : f a % 2 = 1 := hf a (Finset.mem_insert_self a S)
    have ih' : (∑ x ∈ S, f x) % 2 = (S.card : ℤ) % 2 :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Int.add_emod,
      hfa, ih', Nat.cast_add, Nat.cast_one]
    simp [Int.add_emod]
    ring_nf

/-- The signed crossing sum of distinct planar strand components is even. -/
theorem signedCrossingSum_even (D : OrientedDiagram n)
    (s t : Dart n) (hp : IsPlanar D.toMap4)
    (hdisj : Disjoint (componentOf D.toMap4 s)
      (componentOf D.toMap4 t)) :
    Even (signedCrossingSum D
      (componentOf D.toMap4 s) (componentOf D.toMap4 t)) := by
  let S := componentIntersection
    (componentOf D.toMap4 s) (componentOf D.toMap4 t)
  have hEvenCard : Even S.card :=
    Neuna.CombinatorialMaps.Homology.componentIntersection_even D.toMap4 s t hp hdisj
  have hdivNat : 2 ∣ S.card := even_iff_two_dvd.mp hEvenCard
  have hdivInt : (2 : ℤ) ∣ (S.card : ℤ) := by
    exact_mod_cast hdivNat
  have hcardmod : (S.card : ℤ) % 2 = 0 :=
    Int.emod_eq_zero_of_dvd hdivInt
  have hsumMod :
      (signedCrossingSum D
        (componentOf D.toMap4 s) (componentOf D.toMap4 t)) % 2 =
        (S.card : ℤ) % 2 := by
    unfold signedCrossingSum
    exact sum_mod_two_eq_card S (crossingSignInt D)
      (by
        intro v hv
        rcases crossingSignInt_eq_or D v with h | h <;> rw [h] <;> norm_num)
  rw [Int.even_iff, hsumMod, hcardmod]

/-- Two darts in different components have different components. A component is never disjoint from
itself, because it contains its own darts. -/
theorem componentOf_ne_of_disjoint (D : OrientedDiagram n) {s t : Dart n}
    (hdisj : Disjoint (componentOf D.toMap4 s) (componentOf D.toMap4 t)) :
    componentOf D.toMap4 s ≠ componentOf D.toMap4 t := by
  intro h
  have hs : s ∈ componentOf D.toMap4 s :=
    Finset.mem_union_left _ ((mem_pathOf D.toMap4).mpr ⟨0, by simp⟩)
  exact (Finset.disjoint_left.mp hdisj) hs (h ▸ hs)

/-- Integer-valued linking number of the two components carrying `s` and `t`.

Zero when both darts lie in the same component: a component has no linking number with itself, and
the signed sum over one component is its writhe, a different quantity. For distinct components the
halving is exact, by `signedCrossingSum_even`. -/
def linkingNumber (D : OrientedDiagram n) (s t : Dart n) : ℤ :=
  if componentOf D.toMap4 s = componentOf D.toMap4 t then 0
  else signedCrossingSum D
    (componentOf D.toMap4 s) (componentOf D.toMap4 t) / 2

/-- The total linking number of a link: the sum of the pairwise linking numbers over all unordered
pairs of distinct strand components.

No component is ever paired with itself, so half a writhe cannot appear; a knot has one component,
so it has no pairs and the answer is `0`. The nested sums run over *ordered* pairs, which visits
each unordered pair twice, so the outer division by two undoes that double count. -/
def totalLinkingNumber (D : OrientedDiagram n) : ℤ :=
  ((components D.toMap4).sum fun C =>
    (components D.toMap4).sum fun C' =>
      if C = C' then 0 else signedCrossingSum D C C' / 2) / 2

/-- A component's linking number with itself is zero, not half its writhe. -/
@[simp] theorem linkingNumber_self (D : OrientedDiagram n) (s : Dart n) :
    linkingNumber D s s = 0 := by
  unfold linkingNumber
  split
  · rfl
  · rename_i h
    exact absurd rfl h

theorem twice_linkingNumber (D : OrientedDiagram n)
    (s t : Dart n) (hp : IsPlanar D.toMap4)
    (hdisj : Disjoint (componentOf D.toMap4 s)
      (componentOf D.toMap4 t)) :
    2 * linkingNumber D s t =
      signedCrossingSum D
        (componentOf D.toMap4 s) (componentOf D.toMap4 t) := by
  have hne := componentOf_ne_of_disjoint D hdisj
  have hEven := signedCrossingSum_even D s t hp hdisj
  have hdiv : (2 : ℤ) ∣ signedCrossingSum D
      (componentOf D.toMap4 s) (componentOf D.toMap4 t) :=
    even_iff_two_dvd.mp hEven
  unfold linkingNumber
  split
  · rename_i h
    exact absurd h hne
  · calc
    2 * (signedCrossingSum D
      (componentOf D.toMap4 s) (componentOf D.toMap4 t) / 2) =
        (signedCrossingSum D
          (componentOf D.toMap4 s) (componentOf D.toMap4 t) / 2) * 2 := by ring
    _ = signedCrossingSum D
      (componentOf D.toMap4 s) (componentOf D.toMap4 t) :=
        Int.ediv_mul_cancel hdiv

end Neuna.Metrics
