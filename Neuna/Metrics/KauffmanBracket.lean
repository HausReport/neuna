/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Algebra.LaurentPolynomial.Mathlib
public import Neuna.Bracket.SmoothingExpansionValidation

/-!
# Executable reduced Kauffman bracket

Use `delta = -A^2 - A^(-2)` and give one crossing-free circle value one.
A complete state contributes `A^(number of A choices - number of B choices)`
times `delta^(number of circles - 1)`. Empty components count as circles.

The checked expansion evaluator rejects partial schedules and nonterminal states.
It evaluates the supplied states; it does not verify that a submitted expansion
matches smoothing. `kauffmanBracket?` computes its own complete expansion instead.
The arithmetic/state-sum bridge below is general; correctness of the existing
smoothing algorithm, schedule independence, and geometric invariance are separate
mathematical questions, not established by this evaluator.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Metrics
open Neuna.Representations Neuna.Bracket Neuna.Algebra

/-- The reduced bracket's additional-circle factor `-A^2 - A^(-2)`. -/
def bracketDelta : SparseLaurent := SparseLaurent.ofTerms [(2, -1), (-2, -1)]

/-- Mathematical interpretation of the executable circle factor, independent of smoothing. -/
theorem bracketDelta_toMathlib : bracketDelta.toMathlib =
    -LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) := by
  simp [bracketDelta, SparseLaurent.toMathlib_ofTerms, LaurentInternal.interpretTerms,
    sub_eq_add_neg]

/-- Distinct crossing labels in first-encounter order; a complete schedule for valid data. -/
def bracketSchedule (D : Diagram) : List Nat := (labels D).eraseDups

/--
Evaluate one terminal branch. Reject missing components or any surviving
encounter, so `length - 1` cannot silently truncate an invalid empty state.
This checks terminal shape only, not correctness of its smoothing history.
-/
def bracketBranch? (b : SmoothingBranch) : Except String SparseLaurent :=
  if !b.state.diagram.isEmpty && b.state.diagram.all List.isEmpty then
    .ok (SparseLaurent.shift b.exponent
      (SparseLaurent.pow bracketDelta (b.state.diagram.length - 1)))
  else .error "bracket evaluation requires a nonempty collection of crossing-free circles"

/-- Evaluate a terminal frontier atomically; any defective leaf rejects the entire sum. -/
def bracketBranches? : List SmoothingBranch → Except String SparseLaurent
  | [] => .ok SparseLaurent.zero
  | b :: rest =>
    match bracketBranch? b with
    | .error e => .error e
    | .ok p => match bracketBranches? rest with
      | .error e => .error e
      | .ok q => .ok (SparseLaurent.add p q)

/--
Evaluate a structurally checked complete expansion. Reject partial schedules,
invalid histories/paths/label sets, or nonterminal leaves. Structural acceptance
alone does not make supplied branches trustworthy; use `kauffmanBracket?` to
compute them, or verify the expansion against its trusted problem first.
-/
def bracketOfExpansion? (E : SmoothingExpansion) : Except String SparseLaurent :=
  match validateExpansion E with
  | .error e => .error e
  | .ok _ =>
    if (labels E.original.diagram).all E.schedule.contains then bracketBranches? E.branches
    else .error "bracket evaluation requires a complete crossing schedule"

/--
Compute a complete expansion in first-encounter label order, then its reduced
bracket. Reject invalid diagrams or unexpected smoothing failure. The allocation
ceiling is initialized from present labels and has no polynomial meaning.
Runtime is exponential in crossing count; no R1 simplification is performed.
-/
def kauffmanBracket? (D : Diagram) : Except String SparseLaurent := do
  unless wellFormedCheck D do throw "cannot compute bracket of an invalid diagram"
  let original : DiagramState := ⟨D, (labels D).foldl max 0⟩
  let some E := computeExpansion? original (bracketSchedule D) |
    throw "unexpected failure to compute complete smoothing expansion"
  bracketOfExpansion? E

/--
Mathlib-valued state-sum specification on raw expansion records. Its use as a
bracket requires complete, terminal, valid data. Natural subtraction here is
just a total specification; the checked evaluator enforces nonempty leaves.
-/
noncomputable def bracketStateSum (branches : List SmoothingBranch) :
    _root_.LaurentPolynomial Int :=
  (branches.map fun b => LaurentPolynomial.T b.exponent *
    (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) ^
      (b.state.diagram.length - 1)).sum

/--
A successful terminal-branch evaluation equals its mathematical state weight.
This verifies the executable algebra and circle normalization, not that this
branch was obtained by geometrically correct smoothing.
-/
theorem bracketBranch_spec {b : SmoothingBranch} {p : SparseLaurent}
    (h : bracketBranch? b = .ok p) : p.toMathlib =
    LaurentPolynomial.T b.exponent *
      (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) ^
        (b.state.diagram.length - 1) := by
  unfold bracketBranch? at h
  split at h
  · cases h
    rw [SparseLaurent.toMathlib_shift, SparseLaurent.toMathlib_pow, bracketDelta_toMathlib]
  · cases h

/--
Every successful frontier evaluation denotes the full specified finite state
sum, including repeated diagrams at distinct paths. This is an arithmetic
refinement theorem, not schedule independence or geometric bracket invariance.
-/
theorem bracketBranches_spec {branches : List SmoothingBranch} {p : SparseLaurent}
    (h : bracketBranches? branches = .ok p) : p.toMathlib = bracketStateSum branches := by
  induction branches generalizing p with
  | nil =>
    simp only [bracketBranches?, Except.ok.injEq] at h
    subst p
    simp [bracketStateSum]
  | cons b rest ih =>
    cases hb : bracketBranch? b with
    | error e => simp [bracketBranches?, hb] at h
    | ok q =>
      cases hr : bracketBranches? rest with
      | error e => simp [bracketBranches?, hb, hr] at h
      | ok s =>
        simp only [bracketBranches?, hb, hr, Except.ok.injEq] at h
        subst p
        rw [SparseLaurent.toMathlib_add, bracketBranch_spec hb, ih hr]
        rfl

/--
A successful checked expansion evaluation refines the mathematical state sum.
The theorem establishes the evaluation stage only; it does not establish that
an externally supplied expansion is the correct one for its original diagram.
-/
theorem bracketOfExpansion_spec {E : SmoothingExpansion} {p : SparseLaurent}
    (h : bracketOfExpansion? E = .ok p) : p.toMathlib = bracketStateSum E.branches := by
  unfold bracketOfExpansion? at h
  cases hv : validateExpansion E with
  | error e => simp [hv] at h
  | ok u =>
    simp only [hv] at h
    split at h
    · exact bracketBranches_spec h
    · cases h

end Neuna.Metrics
