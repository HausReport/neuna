/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.ReidemeisterOne

/-!
# Stable labels and allocation ceilings

`DiagramState` separates the current Gauss code from its saved allocation ceiling.
Deleted or reserved labels can make the ceiling strictly larger than the maximum
surviving label. The next candidate is always ceiling plus one; deletion never
lowers the saved ceiling or renumbers survivors.

`StateWellFormed` combines structural validity with a bound on current labels.
The general results connect its executable check to that predicate, establish
freshness relative to the bound, and preserve the bound through R1 deletion.
They do not authenticate past allocations, implement R1 insertion, or establish
any geometric correctness claim.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Representations

/--
A raw diagram together with a lineage-wide allocation high-water mark.
The ceiling may exceed all surviving labels after deletion. Construction
does not enforce validity; `StateWellFormed` supplies the bound invariant.
-/
structure DiagramState where
  /-- Current ordered diagram; deleted crossings need not remain present. -/
  diagram : Diagram
  /-- Saved allocation ceiling, retained after deletion and allowed to exceed present labels. -/
  maxLabelUsed : ℕ
  deriving Repr, DecidableEq

/--
Structural validity together with a ceiling bounding every present label.
An oversized ceiling is valid and records reserved or deleted labels. This
predicate cannot reconstruct or authenticate the actual allocation history.
-/
def StateWellFormed (S : DiagramState) : Prop :=
  WellFormed S.diagram ∧
    ∀ e ∈ encounters S.diagram, e.crossing ≤ S.maxLabelUsed

/--
Executable check for `StateWellFormed`, rejecting malformed diagrams or a
ceiling below a surviving label. It does not require the ceiling to occur
in the diagram or validate a historical sequence of allocations.
-/
def stateWellFormedCheck (S : DiagramState) : Bool :=
  wellFormedCheck S.diagram &&
    (encounters S.diagram).all (fun e => decide (e.crossing ≤ S.maxLabelUsed))

/--
Justify the runtime state validator against exactly the structural-and-bound
predicate. The equivalence is general, but neither side certifies a genuine
historical allocation trace or geometric validity.
-/
theorem stateWellFormedCheck_eq_true_iff (S : DiagramState) :
    stateWellFormedCheck S = true ↔ StateWellFormed S := by
  simp [stateWellFormedCheck, StateWellFormed, wellFormedCheck_eq_true_iff,
    List.all_eq_true]

/--
The next reserved label, one greater than the saved allocation ceiling.
It is always positive; absence from the current diagram requires the
`StateWellFormed` hypothesis used by `freshLabel_not_present`.
-/
def freshLabel (S : DiagramState) : ℕ := S.maxLabelUsed + 1

/--
Derive absence of the next label from the state's bound invariant, for every
current encounter. This proves freshness relative to the stored state, not
a correctness theorem for a future insertion operation or an external history.
-/
theorem freshLabel_not_present {S : DiagramState} (h : StateWellFormed S) :
    ∀ e ∈ encounters S.diagram, e.crossing ≠ freshLabel S := by
  intro e he
  have hb := h.2 e he
  simp only [freshLabel]
  omega

/--
Lift adjacency-based R1 deletion to a state, retaining its ceiling unchanged.
Returns `none` exactly when `removeR1?` does. The raw wrapper does not validate
state well-formedness; the preservation theorem supplies a conditional guarantee.
-/
def removeR1State? (S : DiagramState) (k : ℕ) : Option DiagramState :=
  (removeR1? S.diagram k).map (fun D => ⟨D, S.maxLabelUsed⟩)

/--
Show that a successful state deletion leaves the allocation ceiling exactly
unchanged, even on raw input. This prevents this operation from lowering the
ceiling; it does not establish that the supplied ceiling was historically correct.
-/
theorem removeR1State_history {S T : DiagramState} {k : ℕ}
    (h : removeR1State? S k = some T) : T.maxLabelUsed = S.maxLabelUsed := by
  obtain ⟨D, _, hD⟩ := Option.map_eq_some_iff.mp h
  cases hD
  rfl

/--
Preserve both structural validity and the present-label bound after successful
state deletion, assuming both held beforehand. This is not a general theorem
about label allocation, geometric equivalence, or insertion correctness.
-/
theorem removeR1State_wellFormed {S T : DiagramState} (hS : StateWellFormed S)
    {k : ℕ} (h : removeR1State? S k = some T) : StateWellFormed T := by
  obtain ⟨D, hD, hT⟩ := Option.map_eq_some_iff.mp h
  cases hT
  refine ⟨removeR1_wellFormed hS.1 hD, ?_⟩
  intro e he
  obtain ⟨_, rfl⟩ := (removeR1_success_iff S.diagram D k).mp hD
  have hf := (normalize_encounters_perm (eraseCrossing S.diagram k)).mem_iff.mp he
  exact hS.2 e ((mem_encounters_eraseCrossing S.diagram k e).mp hf).1

end Neuna.Representations
