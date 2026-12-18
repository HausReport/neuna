/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Algebra.LaurentPolynomial.Basic

/-!
# Exact Laurent-arithmetic regression tests

These concrete kernel reductions exercise canonicalization, cancellation,
negative/large exponents, convolution, powers, and checked exponent conversion.
General interpretation-preservation theorems live in the owning library module.
-/

public section

namespace Tests.LaurentPolynomial
open Neuna
open Neuna.Algebra

theorem normalize_duplicates :
    (SparseLaurent.ofTerms [(0, 3), (4, 2), (0, -3), (-7, 0), (4, -1)]).terms =
      [(4, 1)] := by decide +kernel

theorem cancel_product :
    (SparseLaurent.mul (SparseLaurent.ofTerms [(1, 1), (0, 1)])
      (SparseLaurent.ofTerms [(1, 1), (0, -1)])).terms = [(2, 1), (0, -1)] := by
  decide +kernel

theorem add_and_subtract :
    (SparseLaurent.sub (SparseLaurent.ofTerms [(2, 4), (-3, -2)])
      (SparseLaurent.ofTerms [(2, 4), (0, 7)])).terms = [(0, -7), (-3, -2)] := by
  decide +kernel

theorem large_signed_shift :
    (SparseLaurent.shift (-1000000) (SparseLaurent.monomial 9 (-5))).terms =
      [(-999991, -5)] := by decide +kernel

theorem zero_scale :
    (SparseLaurent.scale 0 (SparseLaurent.ofTerms [(5, 3), (-2, -9)])).terms = [] := by
  decide +kernel

theorem circle_factor_square :
    (SparseLaurent.pow (SparseLaurent.ofTerms [(2, -1), (-2, -1)]) 2).terms =
      [(4, 1), (0, 2), (-4, 1)] := by decide +kernel

theorem zero_power_zero : (SparseLaurent.pow SparseLaurent.zero 0).terms = [(0, 1)] := by
  decide +kernel

theorem reindex_collisions :
    ((SparseLaurent.ofTerms [(3, 2), (-3, -2)]).reindex? (fun _ => some 0)).map
      SparseLaurent.terms = some [] := by decide +kernel

theorem reindex_failure :
    (SparseLaurent.monomial (-1) 2).reindex? (fun _ => none) = none := by decide +kernel

theorem standard_operator_notation :
    ((SparseLaurent.monomial 2 3 + SparseLaurent.monomial 2 (-3)) ^ (2 : Nat)).terms =
      [] := by decide +kernel

end Tests.LaurentPolynomial
