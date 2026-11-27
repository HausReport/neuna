/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.LaurentPolynomial.Basic
public import Neuna.LaurentPolynomial.Mathlib

/-!
# Sparse Laurent polynomials: complete public interface

Re-export executable canonical arithmetic from `.Basic` and its noncomputable
Mathlib interpretation/proofs from `.Mathlib`. Existing `SparseLaurent` and
`Neuna.LaurentInternal` names are unchanged. Runtime-only consumers can import
`Neuna.LaurentPolynomial.Basic` without the Laurent-ring theory or ring tactic.
-/
