/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussCode

/-!
# Reductive Reidemeister-one operations on code data

The operation tests for exactly two cyclically adjacent visits to a label on one
component, deletes them, and normalizes surviving cyclic starts. The wraparound
first/last pair is allowed. Component slots and surviving crossing labels remain,
so removing the last curl can leave an explicitly represented empty circle.

`removeR1?` tests adjacency only, not global validity. The proof-carrying wrapper
`removeR1Valid?` and preservation theorems require a well-formed input. Raw crossing
deletion also preserves structural validity without adjacency; this demonstrates
why structural admissibility alone cannot justify a geometric move.

Theorems specify success/refusal, survivor membership, structural preservation,
and exact component/encounter/crossing counts. There is no geometric isotopy
formalization or bracket-polynomial invariance theorem in this module.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Representations

/--
List zero-based `(component index, encounter index)` positions of label `k`,
in lexicographic traversal order. Missing labels yield `[]`; malformed
multiplicities are retained and are not checked here.
-/
def visits (D : Diagram) (k : ℕ) : List (ℕ × ℕ) :=
  D.zipIdx.flatMap fun (c, ci) =>
    c.zipIdx.filterMap fun (e, i) =>
      if e.crossing = k then some (ci, i) else none

/--
Delete all visits carrying label `k` while preserving remaining visit order
and every component slot, including components that become empty. Missing
labels leave the diagram unchanged; this operation alone does not check R1 adjacency.
-/
def eraseCrossing (D : Diagram) (k : ℕ) : Diagram :=
  D.map (List.filter (fun e => decide (e.crossing ≠ k)))

/--
Length of the component at zero-based index `ci`, or zero if the index is absent.
An absent component and an empty component intentionally have the same size here.
-/
def componentSize (D : Diagram) (ci : ℕ) : ℕ := (D[ci]?.getD []).length

/--
Check for exactly two visits to `k` on one component, adjacent in cyclic order.
Ordered visits permit either consecutive indices or the first/last wraparound pair.
Returns `false` for missing, over-repeated, separated, or intercomponent visits.
It does not validate the rest of the diagram or crossing signs.
-/
def r1Check (D : Diagram) (k : ℕ) : Bool :=
  match visits D k with
  | [(ci, i), (cj, j)] =>
    decide (ci = cj ∧ (j = i + 1 ∨ (i = 0 ∧ j + 1 = componentSize D ci)))
  | _ => false

/--
Propositional specification of the two ordered same-component visits accepted
by `r1Check`, including wraparound adjacency. This is a finite combinatorial
criterion rather than a geometric Reidemeister-equivalence relation.
-/
def R1Applicable (D : Diagram) (k : ℕ) : Prop :=
  ∃ ci i j, visits D k = [(ci, i), (ci, j)] ∧
    (j = i + 1 ∨ (i = 0 ∧ j + 1 = componentSize D ci))

/--
Return the normalized deletion of `k` if its visits pass `r1Check`; otherwise
return `none`. Labels refer to the supplied code, and no renumbering or component
removal occurs. Unlike smoothing entry points, this function does not validate
`WellFormed` at runtime; preservation theorems require that hypothesis.
-/
def removeR1? (D : Diagram) (k : ℕ) : Option Diagram :=
  if r1Check D k then some (normalize (eraseCrossing D k)) else none

/--
Prove that the executable adjacency test exactly matches `R1Applicable` on
all raw diagrams. This establishes fidelity to the stated combinatorial
criterion, not equivalence to a geometric Reidemeister move.
-/
theorem r1Check_iff (D : Diagram) (k : ℕ) :
    r1Check D k = true ↔ R1Applicable D k := by
  unfold r1Check R1Applicable
  split <;> simp_all; grind

/--
Characterize every successful result by adjacency and the exact normalized
deletion output, in both directions. No validity hypothesis is needed for
this execution specification; structural preservation is a separate theorem.
-/
theorem removeR1_success_iff (D E : Diagram) (k : ℕ) :
    removeR1? D k = some E ↔
      R1Applicable D k ∧ E = normalize (eraseCrossing D k) := by
  simp only [removeR1?]
  split
  next hc =>
    constructor
    · intro h
      exact ⟨(r1Check_iff D k).mp hc, (Option.some.inj h).symm⟩
    · rintro ⟨_, rfl⟩
      rfl
  next hc =>
    constructor
    · intro h
      cases h
    · rintro ⟨ha, _⟩
      exact False.elim (hc ((r1Check_iff D k).mpr ha))

/--
Characterize refusal precisely as failure of the combinatorial adjacency
criterion, even for malformed data. Refusal does not decide geometric
reducibility, and success does not itself certify structural validity.
-/
theorem removeR1_none_iff (D : Diagram) (k : ℕ) :
    removeR1? D k = none ↔ ¬ R1Applicable D k := by
  simp [removeR1?, ← r1Check_iff]

/--
Turn an enumerated visit into an actual encounter with the requested label.
This bridges index-based checks to flattened-data arguments; it proves
neither uniqueness of the visit nor validity of that crossing.
-/
theorem encounter_of_visit {D : Diagram} {k ci i : ℕ}
    (h : (ci, i) ∈ visits D k) : ∃ e ∈ encounters D, e.crossing = k := by
  obtain ⟨⟨c, cj⟩, hc, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨e, j⟩, he, hout⟩ := List.mem_filterMap.mp h
  have hlabel : e.crossing = k := by
    by_contra hn
    simp [hn] at hout
  exact ⟨e, List.mem_flatten.mpr
    ⟨c, List.fst_mem_of_mem_zipIdx hc, List.fst_mem_of_mem_zipIdx he⟩, hlabel⟩

/--
Show that the adjacency criterion cannot succeed for an absent label.
This supplies existence for counting arguments; full crossing multiplicity
and mate properties still come from `WellFormed`.
-/
theorem applicable_has_crossing {D : Diagram} {k : ℕ} (h : R1Applicable D k) :
    ∃ e ∈ encounters D, e.crossing = k := by
  obtain ⟨ci, i, j, hv, _⟩ := h
  apply encounter_of_visit (ci := ci) (i := i)
  simp [hv]

/--
Identify flattened deletion with filtering all occurrences of the label.
This raw-data identity preserves survivor order but does not assert that
exactly two visits were removed or that R1 was applicable.
-/
theorem encounters_eraseCrossing (D : Diagram) (k : ℕ) :
    encounters (eraseCrossing D k) =
      (encounters D).filter (fun e => decide (e.crossing ≠ k)) := by
  simp [encounters, eraseCrossing, List.filter_flatten]

/--
Preserve the structural crossing contract when deleting all visits of any
label from an already well-formed diagram, with empty component slots retained.
Adjacency is unnecessary for this structural fact, so it must not be read
as permission to perform a geometric R1 move at an arbitrary crossing.
-/
theorem eraseCrossing_wellFormed {D : Diagram} (hD : WellFormed D) (k : ℕ) :
    WellFormed (eraseCrossing D k) := by
  refine ⟨?_, ?_⟩
  · simpa [eraseCrossing] using hD.1
  intro e he
  rw [encounters_eraseCrossing] at he
  obtain ⟨he, hne⟩ := List.mem_filter.mp he
  have hne' : e.crossing ≠ k := of_decide_eq_true hne
  obtain ⟨hp, hc, hm⟩ := hD.2 e he
  refine ⟨hp, ?_, ?_⟩
  · rw [encounters_eraseCrossing, List.countP_filter]
    calc
      _ = (encounters D).countP (fun f => decide (f.crossing = e.crossing)) := by
        apply List.countP_congr
        intro f _
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact fun h => h.1
        · intro h
          exact ⟨h, by simpa [h] using hne'⟩
      _ = 2 := hc
  · rw [encounters_eraseCrossing]
    exact List.mem_filter.mpr ⟨hm, hne⟩

/--
Prove that raw deletion retains the full number of component slots, including
newly empty ones. It does not preserve their encounter counts or establish
geometric equivalence.
-/
theorem eraseCrossing_component_count (D : Diagram) (k : ℕ) :
    (eraseCrossing D k).length = D.length := by
  simp [eraseCrossing]

/--
Characterize surviving encounters exactly by original membership and a label
different from `k`. This is an occurrence-membership fact, not a statement
about multiplicities, cyclic starts, or geometric moves.
-/
theorem mem_encounters_eraseCrossing (D : Diagram) (k : ℕ) (e : Encounter) :
    e ∈ encounters (eraseCrossing D k) ↔ e ∈ encounters D ∧ e.crossing ≠ k := by
  simp [encounters_eraseCrossing]

/--
Guarantee structural validity of a successful normalized R1 deletion when
the input is well formed. It does not prove a geometric isotopy or supply
a runtime validity check inside `removeR1?`.
-/
theorem removeR1_wellFormed {D E : Diagram} (hD : WellFormed D) {k : ℕ}
    (h : removeR1? D k = some E) : WellFormed E := by
  unfold removeR1? at h
  split at h
  · cases h
    exact normalize_wellFormed (eraseCrossing_wellFormed hD k)
  · contradiction

/--
Guarantee that any successful R1 deletion retains every component slot.
This holds for raw inputs too; it does not assert input/output validity
or geometric invariance from component count alone.
-/
theorem removeR1_component_count {D E : Diagram} {k : ℕ}
    (h : removeR1? D k = some E) : E.length = D.length := by
  unfold removeR1? at h
  split at h
  · cases h
    rw [normalize_component_count, eraseCrossing_component_count]
  · contradiction

/--
Use well-formedness and presence of `k` to prove that raw deletion removes
exactly two visits. Adjacency is not assumed, so this counting result alone
does not justify a Reidemeister move.
-/
theorem eraseCrossing_encounter_count {D : Diagram} (hD : WellFormed D) {k : ℕ}
    (hk : ∃ e ∈ encounters D, e.crossing = k) :
    (encounters D).length = (encounters (eraseCrossing D k)).length + 2 := by
  obtain ⟨e, he, rfl⟩ := hk
  have hc := (hD.2 e he).2.1
  have hsplit := (encounters D).length_eq_length_filter_add
    (fun f => decide (f.crossing ≠ e.crossing))
  simpa [encounters_eraseCrossing, ← List.countP_eq_length_filter, hc] using hsplit

/--
Combine successful adjacency deletion with well-formedness to count exactly
two removed visits after normalization. This quantifies the operation; it
does not prove geometric equivalence or polynomial invariance.
-/
theorem removeR1_encounter_count {D E : Diagram} (hD : WellFormed D) {k : ℕ}
    (h : removeR1? D k = some E) :
    (encounters D).length = (encounters E).length + 2 := by
  obtain ⟨ha, rfl⟩ := (removeR1_success_iff D E k).mp h
  rw [normalize_encounter_count]
  exact eraseCrossing_encounter_count hD (applicable_has_crossing ha)

/--
Half the total encounter count, using natural-number division.
For well-formed data this counts crossings; on arbitrary raw data an odd
visit count is truncated, and the definition performs no validation.
-/
def crossingCount (D : Diagram) : ℕ := (encounters D).length / 2

/--
Establish a one-crossing decrease for successful R1 deletion on well-formed
data. This follows from the exact two-visit decrease, not from a geometric
or polynomial-invariance theorem.
-/
theorem removeR1_crossing_count {D E : Diagram} (hD : WellFormed D) {k : ℕ}
    (h : removeR1? D k = some E) : crossingCount D = crossingCount E + 1 := by
  have hc := removeR1_encounter_count hD h
  simp only [crossingCount]
  omega

/--
Apply R1 deletion to a proof-carrying valid diagram. Success returns the
normalized diagram with its structural-validity proof; failed adjacency
returns `none`. The proof carries no geometric-equivalence assertion.
-/
def removeR1Valid? (D : ValidDiagram) (k : ℕ) : Option ValidDiagram :=
  match h : removeR1? D.val k with
  | none => none
  | some E => some ⟨E, removeR1_wellFormed D.property h⟩

end Neuna.Representations
