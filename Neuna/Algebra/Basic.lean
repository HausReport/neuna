/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Mathlib.Data.List.Defs
public import Mathlib

/-!
# Executable sparse Laurent arithmetic

Canonical storage uses strictly descending integer exponents with nonzero integer
coefficients. Proof fields enforce these invariants. Arithmetic and formatting
are executable and use exact integers; this module does not import Mathlib's
Laurent-polynomial theory or ring tactic.

The structural preservation lemmas here justify the runtime representation.
Import `Neuna.Algebra.LaurentPolynomial.Mathlib` for the noncomputable interpretation and
arithmetic-refinement theorems, or `Neuna.Algebra.LaurentPolynomial` for both layers.
-/

set_option linter.missingDocs true
set_option linter.missingDocs false

@[expose] public section

namespace Neuna.Algebra

/--
A smoothing algebra is a type equipped with a binary operation `star`.
The operation is intended to represent a form of combination or smoothing
between elements of the type.
-/
class SmoothingAlgebra (X : Type*) where
  star : X → X → X

infixl:70 " ⋆ " => SmoothingAlgebra.star

variable {X : Type*} [SmoothingAlgebra X]

/-- The medial identity at a particular quadruple
of elements of a smoothing algebra. -/
def MedialAt (a b c d : X) : Prop :=
  (a ⋆ b) ⋆ (c ⋆ d) =
  (a ⋆ c) ⋆ (b ⋆ d)

/-- A smoothing algebra is medial if the medial
identity holds at every quadruple. -/
def Medial (X : Type*) [SmoothingAlgebra X] : Prop :=
  ∀ a b c d : X, MedialAt a b c d

def Quasigroup (X : Type*) [SmoothingAlgebra X] : Prop :=
  (∀ a b : X, ∃!  x : X, a ⋆ x = b) ∧
  (∀ a b : X, ∃! x : X, x ⋆ a = b)

end Neuna.Algebra
