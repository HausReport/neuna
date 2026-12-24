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

/-- Largest crossing label occurring in `D`, or zero when there is none. -/
def maxLabel (D : Diagram) : ℕ :=
  (encounters D).foldr (fun e m => max e.crossing m) 0

/-- A crossing label occurring nowhere in `D`. -/
def nextLabel (D : Diagram) : ℕ := maxLabel D + 1

/-- Every label occurring in a list is at most its folded maximum. -/
theorem maxLabel_ge_aux (l : List Encounter) :
    ∀ e ∈ l, e.crossing ≤ l.foldr (fun e m => max e.crossing m) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    intro e he
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp he with rfl | he
    · exact le_max_left _ _
    · exact le_trans (ih e he) (le_max_right _ _)

/-- Every occurring label is below the fresh one. -/
theorem lt_nextLabel {D : Diagram} {e : Encounter} (h : e ∈ encounters D) :
    e.crossing < nextLabel D := by
  have := maxLabel_ge_aux (encounters D) e h
  simp only [nextLabel, maxLabel]
  omega

/-- The fresh label occurs nowhere. -/
theorem nextLabel_fresh {D : Diagram} {e : Encounter} (h : e ∈ encounters D) :
    e.crossing ≠ nextLabel D :=
  Nat.ne_of_lt (lt_nextLabel h)

/-- The two visits of a monogon on a fresh label, with the requested crossing sign. -/
def curl (k : ℕ) (s : Sign) : Component :=
  [⟨k, .over, s⟩, ⟨k, .under, s⟩]

/--
Insert a monogon into component `ci` at position `i`, using a label absent from `D`.

The two inserted visits are adjacent in the traversal, carry opposite strands and a
common sign, so the inserted crossing meets the crossing contract of `WellFormed`
(`curl_contract`).  Preservation of `WellFormed` for the whole diagram is not proved
here: it needs an ordering lemma relating `encounters (D.set ci x)` to
`encounters D ++ x`, which this module does not yet supply.  Positions past the end of
the component and absent component slots are refused.  No renumbering occurs, and no
geometric Reidemeister equivalence is asserted.
-/
def addR1? (D : Diagram) (ci i : ℕ) (s : Sign) : Option Diagram :=
  match D[ci]? with
  | none => none
  | some c =>
    if i ≤ c.length then
      some (D.set ci (c.take i ++ curl (nextLabel D) s ++ c.drop i))
    else none

/-- A freshly inserted monogon meets the crossing contract of `WellFormed`. -/
theorem curl_contract {k : ℕ} (hk : 0 < k) (s : Sign) :
    ∀ e ∈ curl k s,
      0 < e.crossing ∧
      (curl k s).countP (fun f => decide (f.crossing = e.crossing)) = 2 ∧
      e.mate ∈ curl k s := by
  intro e he
  simp only [curl, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨hk, ?_, ?_⟩ <;> simp [curl, Encounter.mate, Strand.other]
  · refine ⟨hk, ?_, ?_⟩ <;> simp [curl, Encounter.mate, Strand.other]

/-- Ω1a: add a positively signed curl. -/
def addR1Positive? (D : Diagram) (ci i : ℕ) : Option Diagram :=
  addR1? D ci i .positive

/-- Ω1b: add a negatively signed curl. -/
def addR1Negative? (D : Diagram) (ci i : ℕ) : Option Diagram :=
  addR1? D ci i .negative

/-- Characterize success of curl insertion exactly, in both directions. -/
theorem addR1_success_iff (D E : Diagram) (ci i : ℕ) (s : Sign) :
    addR1? D ci i s = some E ↔
      ∃ c, D[ci]? = some c ∧ i ≤ c.length ∧
        E = D.set ci (c.take i ++ curl (nextLabel D) s ++ c.drop i) := by
  rw [addR1?]
  split
  · rename_i hnone
    simp [hnone]
  · rename_i c hc
    by_cases hi : i ≤ c.length
    · simp only [hi, ↓reduceIte]
      constructor
      · intro h
        exact ⟨c, hc, hi, (Option.some.inj h).symm⟩
      · rintro ⟨c', hc', hi', rfl⟩
        rw [hc] at hc'
        obtain rfl := Option.some.inj hc'
        simp
    · simp only [hi, ↓reduceIte]
      constructor
      · intro h
        exact absurd h (by simp)
      · rintro ⟨c', hc', hi', _⟩
        rw [hc] at hc'
        obtain rfl := Option.some.inj hc'
        omega

/-- Curl insertion is refused exactly at an absent component or an out-of-range position. -/
theorem addR1_none_iff (D : Diagram) (ci i : ℕ) (s : Sign) :
    addR1? D ci i s = none ↔ ∀ c, D[ci]? = some c → c.length < i := by
  rw [addR1?]
  split
  · rename_i hnone
    constructor
    · intro _ c hc
      rw [hnone] at hc
      exact absurd hc.symm (by simp)
    · intro _; trivial
  · rename_i c hc
    by_cases hi : i ≤ c.length
    · simp only [hi, ↓reduceIte]
      constructor
      · intro h; exact absurd h (by simp)
      · intro hall
        have := hall c hc
        omega
    · simp only [hi, ↓reduceIte]
      constructor
      · intro _ c' hc'
        rw [hc] at hc'
        obtain rfl := Option.some.inj hc'
        omega
      · intro _; trivial

end Neuna.Representations
