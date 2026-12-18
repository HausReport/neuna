module

public import QuadDart.Representations.Handedness
public import QuadDart.Homology.Components

/-!
# Signed intersections of strand components
-/

@[expose] public section

namespace QuadDart.Representations

open Neuna
open Neuna.Representations

/-- Convert the local oriented crossing sign to its integer value. -/
def crossingSignInt (D : OrientedDiagram n) (v : Fin n) : ℤ :=
  if crossingSign D v = .positive then 1 else -1

/-- The signed crossing sum over the common vertices of two strand components. -/
def signedCrossingSum (D : OrientedDiagram n)
    (C₁ C₂ : Finset (Dart n)) : ℤ :=
  ∑ v ∈ QuadDart.componentIntersection C₁ C₂, crossingSignInt D v

theorem signedCrossingSum_comm (D : OrientedDiagram n)
    (C₁ C₂ : Finset (Dart n)) :
    signedCrossingSum D C₁ C₂ = signedCrossingSum D C₂ C₁ := by
  simp [signedCrossingSum, QuadDart.componentIntersection_comm]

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
    (hdisj : Disjoint (QuadDart.componentOf D.toMap4 s)
      (QuadDart.componentOf D.toMap4 t)) :
    Even (signedCrossingSum D
      (QuadDart.componentOf D.toMap4 s) (QuadDart.componentOf D.toMap4 t)) := by
  let S := QuadDart.componentIntersection
    (QuadDart.componentOf D.toMap4 s) (QuadDart.componentOf D.toMap4 t)
  have hEvenCard : Even S.card :=
    QuadDart.Homology.componentIntersection_even D.toMap4 s t hp hdisj
  have hdivNat : 2 ∣ S.card := even_iff_two_dvd.mp hEvenCard
  have hdivInt : (2 : ℤ) ∣ (S.card : ℤ) := by
    exact_mod_cast hdivNat
  have hcardmod : (S.card : ℤ) % 2 = 0 :=
    Int.emod_eq_zero_of_dvd hdivInt
  have hsumMod :
      (signedCrossingSum D
        (QuadDart.componentOf D.toMap4 s) (QuadDart.componentOf D.toMap4 t)) % 2 =
        (S.card : ℤ) % 2 := by
    unfold signedCrossingSum
    exact sum_mod_two_eq_card S (crossingSignInt D)
      (by
        intro v hv
        unfold crossingSignInt
        split <;> norm_num)
  rw [Int.even_iff, hsumMod, hcardmod]

/-- Integer-valued linking number, normalized as half the signed crossing
sum between two distinct planar strand components. -/
def linkingNumber (D : OrientedDiagram n) (s t : Dart n) : ℤ :=
  signedCrossingSum D
    (QuadDart.componentOf D.toMap4 s) (QuadDart.componentOf D.toMap4 t) / 2

theorem twice_linkingNumber (D : OrientedDiagram n)
    (s t : Dart n) (hp : IsPlanar D.toMap4)
    (hdisj : Disjoint (QuadDart.componentOf D.toMap4 s)
      (QuadDart.componentOf D.toMap4 t)) :
    2 * linkingNumber D s t =
      signedCrossingSum D
        (QuadDart.componentOf D.toMap4 s) (QuadDart.componentOf D.toMap4 t) := by
  have hEven := signedCrossingSum_even D s t hp hdisj
  have hdiv : (2 : ℤ) ∣ signedCrossingSum D
      (QuadDart.componentOf D.toMap4 s) (QuadDart.componentOf D.toMap4 t) :=
    even_iff_two_dvd.mp hEven
  unfold linkingNumber
  calc
    2 * (signedCrossingSum D
      (QuadDart.componentOf D.toMap4 s) (QuadDart.componentOf D.toMap4 t) / 2) =
        (signedCrossingSum D
          (QuadDart.componentOf D.toMap4 s) (QuadDart.componentOf D.toMap4 t) / 2) * 2 := by ring
    _ = signedCrossingSum D
      (QuadDart.componentOf D.toMap4 s) (QuadDart.componentOf D.toMap4 t) :=
        Int.ediv_mul_cancel hdiv

end QuadDart.Representations
