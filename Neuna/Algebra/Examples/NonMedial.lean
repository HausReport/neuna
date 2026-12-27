module

public import Neuna.Algebra.Smoothing

/-!
# A nonmedial smoothing algebra

A finite counterexample showing that restricted
mediality is strictly weaker than universal mediality.
-/

@[expose] public section

namespace Neuna.Algebra.Examples.NonMedial

open Neuna.Representations

/-- Boolean NAND as a smoothing operation. -/
local instance : SmoothingAlgebra Bool where
  star a b := !(a && b)

/-- Boolean NAND fails the medial identity. -/
theorem nand_not_medial : ¬ Medial Bool := by
  intro h
  have he := h false false true true
  change true = false at he
  contradiction

/-- Encode a smoothing choice as a Boolean.
Unresolved crossings receive the default false. -/
def bit : Option TraceSmoothing → Bool
  | some .adjacentB => true
  | _ => false

/-- The exclusive-or of the two smoothing bits. -/
def xorEval (s : Choice 2) : Bool :=
  bit (s 0) ^^ bit (s 1)

/-- The primitive evaluation is nonconstant. -/
theorem xorEval_nonconstant :
    ∃ s t : Choice 2, xorEval s ≠ xorEval t := by
  refine ⟨fun _ => some .adjacentA,
    fun i => if i = 0 then some .adjacentB
             else some .adjacentA, ?_⟩
  decide

/-- The two geometric smoothing alternatives
at each of the two crossings. -/
def R (i : Fin 2) : (Choice 2 → Bool) → Choice 2 → Bool :=
  resolve
    (smoothAt .adjacentA i)
    (smoothAt .adjacentB i)

/-- Resolving either crossing of the XOR evaluation
produces the constant true function. -/
theorem resolve_xorEval (i : Fin 2) :
    R i xorEval = fun _ => true := by
  funext s
  fin_cases i
  · change ((false ^^ bit (s 1)) ⋆
            (true ^^ bit (s 1))) = true
    cases bit (s 1) <;> rfl
  · change ((bit (s 0) ^^ false) ⋆
            (bit (s 0) ^^ true)) = true
    cases bit (s 0) <;> rfl

/-- Resolving a constant evaluation negates it. -/
theorem resolve_const (i : Fin 2) (b : Bool) :
    R i (fun _ => b) = fun _ => !b := by
  funext s
  cases b <;> rfl

/-- Every evaluation in the orbit is either the
original XOR evaluation or a constant function. -/
theorem xorEval_orbit (xs : List (Fin 2)) :
    applyOrder R xs xorEval = xorEval ∨
    ∃ b : Bool, applyOrder R xs xorEval = fun _ => b := by
  induction xs with
  | nil =>
    exact Or.inl rfl
  | cons i xs ih =>
    right
    change ∃ b : Bool,
      R i (applyOrder R xs xorEval) = fun _ => b
    rcases ih with h | ⟨b, h⟩
    · exact ⟨true, by rw [h, resolve_xorEval]⟩
    · exact ⟨!b, by rw [h, resolve_const]⟩

/-- The resolution operators commute on the
orbit of the XOR primitive evaluation. -/
theorem xorEval_commuteOnOrbit :
    CommuteOnOrbit R xorEval := by
  intro i j xs
  rcases xorEval_orbit xs with h | ⟨b, h⟩
  · rw [h, resolve_xorEval, resolve_xorEval,
        resolve_const, resolve_const]
  · rw [h, resolve_const, resolve_const,
        resolve_const, resolve_const]

/-- XOR is order-independent under NAND resolution. -/
theorem xorEval_orderIndependent :
    OrderIndependent R xorEval :=
  (orderIndependent_iff_commuteOnOrbit R xorEval).mpr
    xorEval_commuteOnOrbit

/-- NAND satisfies restricted mediality for the
XOR primitive evaluation despite being nonmedial. -/
theorem nand_restrictedMedial :
    SmoothRestrictedMedial
      (fun _ => .adjacentA)
      (fun _ => .adjacentB)
      xorEval := by
  apply (smoothRestrictedMedial_iff_orderIndependent
    _ _ xorEval).mpr
  exact xorEval_orderIndependent


end Neuna.Algebra.Examples.NonMedial
