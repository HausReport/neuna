/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Algebra.LaurentPolynomial.Basic
public import Neuna.Algebra.LaurentPolynomial.Mathlib

/-!
# Sparse Laurent polynomials: complete public interface

Re-export executable canonical arithmetic from `.Basic` and its noncomputable
Mathlib interpretation/proofs from `.Mathlib`. Existing `SparseLaurent` and
`LaurentInternal` declarations now live under `Neuna.Algebra`; the old import
paths remain as facades. Runtime-only consumers can import
`Neuna.Algebra.LaurentPolynomial.Basic` without the Laurent-ring theory or ring tactic.
-/
