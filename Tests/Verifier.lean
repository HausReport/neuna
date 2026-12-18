/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

-- Concrete verifier proofs unfold the dependency-provided sorting implementation.
import all Mathlib.Data.List.Sort

public import Neuna.Verifier
public import Examples.SmoothingExpansionExamples
public meta import Neuna.Verifier

/-! Concrete verifier regressions and runtime JSON guards. -/

@[expose] public section

-- Runtime regression commands are intentional in this test/fixture module.
set_option linter.hashCommand false

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 5000000 in
-- The full eight-branch comparison requires more than the default reduction budget.
section
namespace Tests.Verifier
open Neuna
open Neuna.Representations Neuna.Bracket
open Examples.SmoothingExpansionExamples

def problem : SmoothingProblem := ⟨linked, [8,7,6]⟩
def rootProblem : SmoothingProblem := ⟨⟨[[]],9⟩,[]⟩
def rootAnswer : SmoothingExpansion := ⟨rootProblem.original,[],[⟨[],rootProblem.original⟩]⟩
def wrongRoot : SmoothingExpansion := { rootAnswer with branches := [⟨[],⟨[[],[]],9⟩⟩] }

theorem native_accept : (verifyExpansion rootProblem rootAnswer).accepted = true := by
  decide +kernel
theorem wrong_root_reject : (verifyExpansion rootProblem wrongRoot).status = .rejected := by
    decide +kernel
theorem linked_accept : (verifyExpansion problem linkedExpected).accepted = true := by
  decide +kernel
theorem reordered_accept :
    (verifyExpansion problem { linkedExpected with branches := linkedExpected.branches.reverse
        }).accepted = true := by decide +kernel
theorem invalid_native :
    (verifyExpansion rootProblem { rootAnswer with branches := [] }).status = .rejected := by
        decide +kernel
theorem invalid_history : (verifyExpansion rootProblem
    { rootAnswer with branches := [⟨[],⟨[[]],10⟩⟩] }).status = .rejected := by decide +kernel
theorem invalid_problem_first :
    (verifyExpansion ⟨⟨[],0⟩,[]⟩ { rootAnswer with branches := [] }).status = .verifierError :=
        by decide +kernel
theorem invalid_schedule_first :
    (verifyExpansion { rootProblem with schedule := [1] } wrongRoot).status = .verifierError :=
        by decide +kernel
theorem invalid_reference_first :
    (compareExpansions { rootAnswer with branches := [] }
      { rootAnswer with branches := [] }).status = .verifierError := by decide +kernel
theorem different_problem : (verifyExpansion rootProblem
    { rootAnswer with original := ⟨[[]],10⟩, branches := [⟨[],⟨[[]],10⟩⟩] }).status = .rejected
        := by decide +kernel
theorem computation_failure : (compareComputedExpansion none rootAnswer).status =
    .verifierError := by decide +kernel
theorem diagnostic_path : (verifyExpansion rootProblem wrongRoot).mismatches =
    [⟨[],⟨[[]],9⟩,⟨[[],[]],9⟩⟩] := by decide +kernel
theorem reference_comparison_only : (compareExpansions wrongRoot wrongRoot).accepted = true :=
    by decide +kernel
theorem exit_codes :
    (VerificationResult.mk .accepted "" []).exitCode = 0 ∧
    (VerificationResult.mk .rejected "" []).exitCode = 1 ∧
    (VerificationResult.mk .verifierError "" []).exitCode = 2 := by decide +kernel

-- Raw cyclic variants exercise normalization before matching native states.
def curl : DiagramState := ⟨[[⟨3,.over,.positive⟩,⟨3,.under,.positive⟩]],20⟩
def rotated : DiagramState := ⟨[[⟨3,.under,.positive⟩,⟨3,.over,.positive⟩]],20⟩
theorem cyclic_native : (verifyExpansion ⟨curl,[]⟩ ⟨rotated,[],[⟨[],rotated⟩]⟩).accepted = true
    := by decide +kernel

-- Pure scanner/parser wrappers are exercised at runtime; native assertions above
-- use ordinary kernel-checked proofs with no JSON or filesystem computation.
#guard (verifyJson ⟨⟨[],0⟩,[]⟩ "not JSON").status == .verifierError
#guard (verifyJson rootProblem "not JSON").status == .rejected
#guard match expansionToJsonString rootAnswer with
  | .error _ => false | .ok s => decide (verifyJson rootProblem s = verifyExpansion rootProblem
      rootAnswer)
#guard match expansionToJsonString wrongRoot with
  | .error _ => false | .ok s => decide (verifyJson rootProblem s = verifyExpansion rootProblem
      wrongRoot)
end Tests.Verifier

end
end
