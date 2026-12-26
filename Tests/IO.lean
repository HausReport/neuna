/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

-- Concrete proofs unfold dependency implementations for equality and string conversion.
import all Batteries.Data.Except
import all Init.Data.String.Defs
import all Init.Data.ToString.Basic
import all Init.Data.Repr

public import Neuna.Bracket.SmoothingExpansionIO
public import Examples.SmoothingExpansionExamples
public meta import Neuna.Bracket.SmoothingExpansionIO
public meta import Examples.SmoothingExpansionExamples

/-! Concrete text and JSON interchange regressions. -/

@[expose] public section

-- Runtime regression commands are intentional in this test/fixture module.
set_option linter.hashCommand false

namespace Tests.IO
open Neuna
open Neuna.Representations Neuna.Bracket
open Lean

-- Kernel reduction also unfolds the dependency-provided opaque Except equality instance.
theorem parse_empty : parseCode "[]" = .ok [[]] := by decide +kernel
theorem parse_outer_empty : parseCode "[[]]" = .ok [[]] := by decide +kernel
theorem parse_unlink : parseCode "[[],[]]" = .ok [[],[]] := by decide +kernel
theorem parse_sparse : parseCode "[[U50-O50-]]" =
    .ok [[⟨50,.over,.negative⟩,⟨50,.under,.negative⟩]] := by decide +kernel
-- The outer brackets are the code, the inner ones its components: a one-component diagram keeps
-- both pairs, so a knot and a link are printed by the same rule.
theorem print_rotation : printCode [[⟨3,.under,.positive⟩,⟨3,.over,.positive⟩]] =
    .ok "[[O3+U3+]]" := by decide +kernel

theorem print_unknot : printCode [[]] = .ok "[[]]" := by decide +kernel

-- Printing then parsing returns the normalized diagram, for one component and for two.
theorem print_parse_round_trip :
    (printCode [[⟨3,.under,.positive⟩,⟨3,.over,.positive⟩]]).map parseCode =
      .ok (.ok [[⟨3,.over,.positive⟩,⟨3,.under,.positive⟩]]) := by decide +kernel
theorem invalid_print : (printCode []).isOk = false := by decide +kernel
theorem missing_mate : (parseCode "[O1+]").isOk = false := by decide +kernel
theorem leading_zero : (parseCode "[O01+U01+]").isOk = false := by decide +kernel
theorem bare_code : (parseCode "O1+U1+").isOk = false := by decide +kernel
theorem reserved_ceiling : parseCodeState "[U3+O3+]" (some 50) =
    .ok ⟨[[⟨3,.over,.positive⟩,⟨3,.under,.positive⟩]],50⟩ := by decide +kernel
theorem invalid_ceiling : (parseCodeState "[O3+U3+]" (some 2)).isOk = false := by decide +kernel
theorem empty_ceiling : parseCodeState "[]" = .ok ⟨[[]],0⟩ := by decide +kernel
theorem quoted_numbers : validateIntegerTokens "\"1.0e+2\"" = .ok () := by decide +kernel
theorem quoted_escape : validateIntegerTokens "\"a\\\"1e0\\\\tail\"" = .ok () := by
  decide +kernel
theorem outside_exponent : (validateIntegerTokens "[\"1e0\",1E+0]").isOk = false := by
  decide +kernel
theorem outside_decimal : (validateIntegerTokens "{\"x\":-0.0}").isOk = false := by
  decide +kernel
theorem negative_zero : validateIntegerTokens "[-0]" = .ok () := by decide +kernel

-- Native JSON parsing uses partial library functions: runtime guards supplement
-- the kernel-checked pure-parser and scanner examples above.
#guard (expansionToJson Examples.SmoothingExpansionExamples.linkedExpected).isOk
#guard match expansionToJsonString Examples.SmoothingExpansionExamples.linkedExpected with
  | .error _ => false
  | .ok s => match expansionFromJsonString s with
    | .error _ => false
    | .ok E => decide (E = Examples.SmoothingExpansionExamples.linkedExpected)

def incorrect : SmoothingExpansion := ⟨⟨[[]],9⟩,[],[⟨[],⟨[[],[]],9⟩⟩]⟩
#guard match expansionToJsonString incorrect with
  | .error _ => false
  | .ok s => match expansionFromJsonString s with
    | .error _ => false
    | .ok E => decide (E = incorrect)
#guard !(expansionToJson { incorrect with branches := [⟨[],⟨[[],[]],10⟩⟩] }).isOk
#guard !(expansionToJson { incorrect with branches := [] }).isOk
#guard !(expansionToJson { incorrect with original := ⟨[],9⟩ }).isOk
#guard !(stateToJson ⟨[[⟨3,.over,.positive⟩,⟨3,.under,.positive⟩]],2⟩).isOk
end Tests.IO
