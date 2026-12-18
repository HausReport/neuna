/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Bracket.SmoothingExpansionIO
public import Mathlib.Data.List.Sort

/-!
# Verification against a trusted smoothing problem

A trusted `SmoothingProblem` binds the original diagram, allocation ceiling, and
ordered schedule. Trusted validation takes precedence over submission parsing or
file access. Invalid trusted data and unexpected computation/IO failures are
verifier errors; invalid or incorrect submissions are rejections. Exit codes are
0 for acceptance, 1 for rejection, and 2 for verifier/configuration errors.

`verifyExpansion` computes the reference with `computeExpansion?`. In contrast,
`compareExpansions` trusts its supplied reference and only checks agreement.
Comparison ignores cyclic starting points and branch-row order, matches by typed
A/B path, and retains label identities, signs, component order/orientation, empty
circles, allocation ceilings, and schedule order. Polynomial equality alone is
insufficient. Branch diagnostics use canonical path order.

Acceptance means agreement with the executable convention in this library.
Concrete regressions exercise native, JSON, and file paths; this module contains
no universal verifier-soundness/completeness theorem, independent proof of the
reference smoothing algorithm, or geometric equivalence theorem. Pure verification
does not invoke Python, serialize data, spawn subprocesses, or access files; only
`verifyFile` adds a read effect, and explicit encoders produce diagnostics.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna
open Neuna.Representations Neuna.Bracket
open Lean

/--
Trusted input defining the reference computation: an original state and an
ordered schedule. The raw constructor accepts invalid data; `validateProblem`
is applied before submission processing to distinguish configuration errors.
-/
structure SmoothingProblem where
  /-- Trusted starting diagram and allocation ceiling. -/
  original : DiagramState
  /-- Trusted sequence of distinct positive labels present in the original diagram. -/
  schedule : List Nat
  deriving Repr, DecidableEq

/--
Mutually exclusive verification outcomes: acceptance, submission rejection,
or verifier/trusted-input/infrastructure error. Acceptance means agreement
with the project's executable convention, not a geometric correctness proof.
-/
inductive VerificationStatus where
  /-- Submission agrees with the reference under the permitted normalization. -/
  | accepted
  /-- Submission is malformed, incorrectly bound, or differs from the reference. -/
  | rejected
  /-- Trusted configuration, reference computation, or infrastructure failed. -/
  | verifierError
  deriving Repr, DecidableEq

/--
One path-specific difference after cyclic-start normalization.
The states retain allocation ceilings and full ordered component data; the
record is diagnostic data rather than a proof of geometric inequivalence.
-/
structure BranchMismatch where
  /-- The A/B path identifying the differing branch. -/
  path : SmoothingPath
  /-- Reference state after rotation-only normalization. -/
  expected : DiagramState
  /-- Submitted state after rotation-only normalization. -/
  submitted : DiagramState
  deriving Repr, DecidableEq

/--
A status with explanatory text and canonical-path-order branch mismatches.
Validation/binding failures can reject without per-branch mismatches. The
constructor does not enforce consistency among these raw fields; use the
verification entry points to obtain their documented classifications.
-/
structure VerificationResult where
  /-- Exclusive acceptance, submission rejection, or verifier-error classification. -/
  status : VerificationStatus
  /-- Human-readable reason; successful comparisons use an empty message. -/
  message : String := ""
  /--
  Per-branch differences in canonical path order; early validation failures may leave this
  empty.
  -/
  mismatches : List BranchMismatch := []
  deriving Repr, DecidableEq

/--
Return `true` exactly when the status is `accepted`.
This does not independently revalidate the diagnostic record or a submission.
-/
def VerificationResult.accepted (r : VerificationResult) : Bool :=
  decide (r.status = .accepted)

/--
Validate the trusted original state and schedule before considering submissions.
Invalid structural data, an undersized ceiling, or repeated/missing/nonpositive
schedule labels returns an error. It does not authenticate the problem's
provenance or establish geometric realizability.
-/
def validateProblem (p : SmoothingProblem) : Except String Unit := do
  unless stateWellFormedCheck p.original do throw "invalid trusted diagram state"
  unless scheduleCheck p.original.diagram p.schedule do throw "invalid trusted schedule"

/--
Rotate component starting points while preserving the saved ceiling.
No validity check, relabeling, component permutation, or traversal reversal occurs.
-/
def Internal.normalizedState (s : DiagramState) : DiagramState :=
  { s with diagram := normalize s.diagram }

/--
Compare normalized originals, including ceilings, and the schedules verbatim.
This binds a submission to the trusted problem without comparing branches.
Only cyclic starts are ignored; component order, orientation, labels, signs,
empty circles, allocation ceilings, and schedule order remain significant.
-/
def Internal.bindingMatches (p : SmoothingProblem) (e : SmoothingExpansion) : Bool :=
  decide (Internal.normalizedState p.original = Internal.normalizedState e.original) && decide
      (p.schedule = e.schedule)

/--
Compare a submitted expansion with a supplied reference, without recomputing it.
An invalid reference yields `verifierError` before any submission defect;
invalid submissions or binding mismatches yield `rejected`. Match branches
by typed path, permitting row permutation, and compare states after cyclic
normalization. Branch differences are reported in canonical path order.
Acceptance is agreement with this structurally admissible reference only;
it does not establish that the caller supplied the correct reference.
-/
def compareExpansions (expected submitted : SmoothingExpansion) : VerificationResult := Id.run do
  if let .error e := validateExpansion expected then
    return ⟨.verifierError, "invalid reference: " ++ e, []⟩
  if let .error e := validateExpansion submitted then
    return ⟨.rejected, "invalid submission: " ++ e, []⟩
  unless Internal.bindingMatches ⟨expected.original,expected.schedule⟩ submitted do
    return ⟨.rejected, "original state, allocation ceiling or schedule differs from reference", []⟩
  let mut mismatches := []
  for b in expected.branches.insertionSort (fun a b => a.index ≤ b.index) do
    match submitted.branches.find? (fun s => decide (s.path = b.path)) with
    | none => return ⟨.rejected, "missing branch path", []⟩
    | some s =>
      let actual := Internal.normalizedState s.state
      let wanted := Internal.normalizedState b.state
      if wanted != actual then
        mismatches := mismatches ++ [⟨b.path,wanted,actual⟩]
  return if mismatches.isEmpty then ⟨.accepted,"",[]⟩
    else ⟨.rejected,"branch diagrams differ",mismatches⟩

/--
Classify `none` as an unexpected reference-computation `verifierError`, or
compare the supplied computed expansion with the submission. This exposes
the failure path for concrete tests without replacing the smoothing algorithm.
The helper itself does not validate or recompute the purported reference.
-/
def compareComputedExpansion (expected : Option SmoothingExpansion)
    (submitted : SmoothingExpansion) : VerificationResult :=
  match expected with
  | none => ⟨.verifierError,"unexpected failure to compute expected expansion",[]⟩
  | some e => compareExpansions e submitted

/--
Validate trusted input first, reject structurally invalid or incorrectly bound
submissions, then compute the trusted frontier and compare by path. Unexpected
reference-computation failure yields `verifierError`; valid agreement yields
`accepted`, and disagreement yields `rejected`. Row permutation and cyclic
starts are tolerated; relabeling, orientation/component changes, circle moves,
changed ceilings, or merely equal polynomials are not. This executable procedure
has concrete regressions, not general soundness, completeness, or geometric proofs.
-/
def verifyExpansion (problem : SmoothingProblem) (submitted : SmoothingExpansion) :
    VerificationResult :=
  match validateProblem problem with
  | .error e => ⟨.verifierError,e,[]⟩
  | .ok _ =>
    match validateExpansion submitted with
    | .error e => ⟨.rejected,"invalid submission: " ++ e,[]⟩
    | .ok _ =>
      if !Internal.bindingMatches problem submitted then
        ⟨.rejected,
          "submitted original state, allocation ceiling or schedule differs from \
           trusted problem", []⟩
      else compareComputedExpansion (computeExpansion? problem.original problem.schedule) submitted

/--
Verify external submission JSON only after validating the trusted problem.
Invalid trusted data yields `verifierError` even if text is malformed. Strict
JSON/schema/structural failures are submission rejection; successful decoding
continues through `verifyExpansion`. No filesystem or subprocess is used.
-/
def verifyJson (problem : SmoothingProblem) (submitted : String) : VerificationResult :=
  match validateProblem problem with
  | .error e => ⟨.verifierError,e,[]⟩
  | .ok _ => match expansionFromJsonString submitted with
    | .error e => ⟨.rejected,"invalid submission JSON: " ++ e,[]⟩
    | .ok e => verifyExpansion problem e

/--
Validate trusted input before attempting to read the submission file, then
apply `verifyJson`. Invalid trusted data or unreadable files yield
`verifierError`; readable but malformed/incorrect submissions yield `rejected`.
Read-time IO exceptions are captured into diagnostics. Acceptance retains
the same computational, non-geometric meaning as `verifyExpansion`.
-/
def verifyFile (problem : SmoothingProblem) (path : System.FilePath) : IO VerificationResult := do
  match validateProblem problem with
  | .error e => return ⟨.verifierError,e,[]⟩
  | .ok _ =>
    try return verifyJson problem (← IO.FS.readFile path)
    catch e => return ⟨.verifierError,s!"cannot read submission {path}: {e}",[]⟩

/--
Strictly decode a trusted problem with exactly `original` and `schedule`.
The original uses the state schema; schedule entries are natural-number
nodes whose spelling passed `strictJson`. Validate state and schedule,
returning errors for any lexical/schema/semantic defect. This unversioned
trusted envelope is separate from the versioned expansion submission format.
-/
def problemFromJsonString (text : String) : Except String SmoothingProblem := do
  let j ← strictJson text
  requireFields j ["original","schedule"]
  let original ← stateFromJson (← j.getObjVal? "original")
  let schedule ← ((← (← j.getObjVal? "schedule").getArr?).toList).mapM jsonNat
  let p : SmoothingProblem := ⟨original,schedule⟩
  validateProblem p
  return p

/--
Map accepted/rejected/verifier-error status to process exit code 0/1/2.
The mapping reflects status only and performs no verification itself.
-/
def VerificationResult.exitCode (r : VerificationResult) : UInt32 :=
  match r.status with | .accepted => 0 | .rejected => 1 | .verifierError => 2

/--
Encode a diagnostic state using the checked state encoder.
On failure, return an object containing the error text rather than raising
an exception or dropping the diagnostic entry.
-/
def Internal.diagnosticState (s : DiagramState) : Json :=
  match stateToJson s with | .ok j => j | .error e => Json.mkObj [("error",.str e)]

/--
Encode status (`accepted`, `rejected`, or `verifier_error`), the derived
Boolean `accepted`, message, and path/expected/submitted mismatch objects.
Diagnostic states use checked serialization with an error-object fallback.
This pure encoder neither reruns verification nor writes a file.
-/
def VerificationResult.toJson (r : VerificationResult) : Json :=
  Json.mkObj [("status", .str (match r.status with
    | .accepted => "accepted" | .rejected => "rejected" | .verifierError => "verifier_error")),
    ("accepted",.bool r.accepted),("message",.str r.message),
    ("mismatches",.arr (r.mismatches.map (fun m => Json.mkObj [
      ("path",.str (printPath m.path)),("expected",Internal.diagnosticState m.expected),
      ("submitted",Internal.diagnosticState m.submitted)])).toArray)]
end Neuna
