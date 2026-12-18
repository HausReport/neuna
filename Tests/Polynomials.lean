/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Metrics.JonesPolynomial
public import Neuna.Knots
public meta import Neuna.Metrics.JonesPolynomial
public meta import Neuna.Knots

/-!
# Writhe, bracket, and Jones regressions

Known curl, unlink, Hopf, and mirror-trefoil values fix the sign/variable convention.
The Jones result uses integer powers of `sqrt(t)`, so a two-component unlink has
terms at exponents +1 and -1, not a rounded polynomial in integral powers of `t`.
These concrete checks do not prove geometric invariance in general.
-/

@[expose] public section

namespace Tests.Polynomials
open Neuna
open Neuna.Representations Neuna.Bracket Neuna.Metrics Neuna.Algebra

/-- Positive one-crossing fixture for normalization calibration. -/
def positiveCurl : Diagram := [[⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩]]
/-- Negative one-crossing fixture for normalization calibration. -/
def negativeCurl : Diagram := [[⟨1, .over, .negative⟩, ⟨1, .under, .negative⟩]]

/-- Inspect canonical bracket terms without including proof fields in comparisons. -/
def bracketTerms (d : Diagram) : Option (List (Int × Int)) :=
  (kauffmanBracket? d).toOption.map SparseLaurent.terms

/-- Inspect the exact integer exponents of sqrt(t) in Jones results. -/
def jonesTerms (d : Diagram) : Option (List (Int × Int)) :=
  (jonesPolynomial? d).toOption.map (fun p => p.inSqrtT.terms)

-- Full trefoil state sums need a larger kernel-reduction budget than tiny fixtures.
set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 5000000 in
-- Evaluate all eight trefoil states, with canonical arithmetic, in the trusted kernel.
section

theorem writhe_counts_crossings_once :
    (writhe trefoilRight, writhe trefoilLeft, writhe hopf) = (3, -3, 2) := by decide +kernel

theorem crossing_free_writhe : writhe (unlink 5) = 0 := by decide +kernel

theorem malformed_writhe_refused : writhe? [[⟨1, .over, .positive⟩]] = none := by
  decide +kernel

theorem unknot_bracket : bracketTerms unknot = some [(0, 1)] := by decide +kernel

theorem unlink_two_bracket : bracketTerms (unlink 2) = some [(2, -1), (-2, -1)] := by
  decide +kernel

theorem unlink_three_bracket :
    bracketTerms (unlink 3) = some [(4, 1), (0, 2), (-4, 1)] := by decide +kernel

theorem positive_curl_bracket : bracketTerms positiveCurl = some [(3, -1)] := by
  decide +kernel

theorem negative_curl_bracket : bracketTerms negativeCurl = some [(-3, -1)] := by
  decide +kernel

theorem hopf_bracket : bracketTerms hopf = some [(4, -1), (-4, -1)] := by decide +kernel

theorem trefoil_bracket :
    bracketTerms trefoilRight = some [(5, -1), (-3, -1), (-7, 1)] := by decide +kernel

theorem mirror_trefoil_bracket :
    bracketTerms trefoilLeft = some [(7, 1), (3, -1), (-5, -1)] := by decide +kernel

theorem both_curls_have_unit_jones :
    (jonesTerms positiveCurl, jonesTerms negativeCurl) = (some [(0, 1)], some [(0, 1)]) := by
  decide +kernel

theorem unknot_jones : jonesTerms unknot = some [(0, 1)] := by decide +kernel

theorem trefoil_jones :
    jonesTerms trefoilRight = some [(8, -1), (6, 1), (2, 1)] := by decide +kernel

theorem mirror_trefoil_jones :
    jonesTerms trefoilLeft = some [(-2, 1), (-6, 1), (-8, -1)] := by decide +kernel

theorem hopf_jones : jonesTerms hopf = some [(5, -1), (1, -1)] := by decide +kernel

theorem unlink_half_integral_jones :
    jonesTerms (unlink 2) = some [(1, -1), (-1, -1)] := by decide +kernel

theorem invalid_diagram_refused :
    (kauffmanBracket? []).isOk = false ∧ (jonesPolynomial? []).isOk = false := by
  decide +kernel

theorem partial_expansion_refused :
    (match computeExpansion? ⟨trefoilRight, 3⟩ [1] with
      | none => true
      | some e => (bracketOfExpansion? e).isOk) = false := by decide +kernel

theorem empty_leaf_refused :
    (bracketBranch? ⟨[], ⟨[], 0⟩⟩).isOk = false := by decide +kernel

theorem unresolved_leaf_refused :
    (bracketBranch? ⟨[], ⟨positiveCurl, 1⟩⟩).isOk = false := by decide +kernel

theorem odd_exponent_refused :
    (jonesFromNormalized? (SparseLaurent.monomial 1 1)).isOk = false := by decide +kernel

theorem negative_exponent_conversion :
    ((jonesFromNormalized? (SparseLaurent.monomial (-6) 2)).toOption.map
      (fun p => p.inSqrtT.terms)) = some [(3, 2)] := by decide +kernel

/--
Supplied complete schedules used to exercise the evaluator independently of its default order.
-/
def scheduledTerms (d : Diagram) (schedule : List Nat) : Option (List (Int × Int)) :=
  match computeExpansion? ⟨d, (labels d).foldl max 0⟩ schedule with
  | none => none
  | some e => (bracketOfExpansion? e).toOption.map SparseLaurent.terms

-- This finite permutation test is not a general schedule-independence theorem.
theorem trefoil_schedule_permutations :
    ([[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]].map
      (scheduledTerms trefoilRight)) =
        List.replicate 6 (some [(5, -1), (-3, -1), (-7, 1)]) := by decide +kernel

theorem hopf_schedule_reversal :
    scheduledTerms hopf [2, 1] = some [(4, -1), (-4, -1)] := by decide +kernel

theorem sparse_labels_same_bracket :
    bracketTerms (relabel (fun k => 10 * k + 7) trefoilRight) =
      some [(5, -1), (-3, -1), (-7, 1)] := by decide +kernel

theorem cyclic_input_same_jones :
    jonesTerms (trefoilRight.map fun c => c.rotate 1) =
      some [(8, -1), (6, 1), (2, 1)] := by decide +kernel

theorem cancelled_odd_exponents_allowed :
    ((jonesFromNormalized? (SparseLaurent.ofTerms [(1, 2), (1, -2), (0, 3)])).toOption.map
      (fun p => p.inSqrtT.terms)) = some [(0, 3)] := by decide +kernel

-- Formatting is runtime-tested because dependency string conversions have opaque bodies.
set_option linter.hashCommand false

#guard (match jonesPolynomial? (unlink 2) with
  | .error _ => false
  | .ok p => p.format == "-t^(1/2) - t^(-1/2)")

#guard (match jonesPolynomial? trefoilRight with
  | .error _ => false
  | .ok p => p.format == "-t^(4) + t^(3) + t")

#guard SparseLaurent.zero.format == "0"
#guard (SparseLaurent.ofTerms [(2, -1), (0, 3), (-2, 4)]).format ==
  "-A^(2) + 3 + 4*A^(-2)"

end
end
end Tests.Polynomials
