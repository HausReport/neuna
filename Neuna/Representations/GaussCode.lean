/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Rotate

/-!
# Finite signed Gauss-code foundations

A diagram is an ordered collection of oriented cyclic traversals. Each traversal
is stored as a linear list of signed overpass/underpass encounters; changing its
starting point is representational, whereas reversing it or permuting components
changes the data. An empty component records a crossing-free circle. The empty
collection of components is raw data but is not structurally well formed.

`WellFormed` requires positive labels and exactly two opposite-strand visits with
a shared sign per crossing. It does not require consecutive labels or a planar
realization. `normalize` rotates each component to its minimum-label overpass,
falling back to its minimum-label underpass, without changing labels or component
order. Relabeling is a separate operation and is not part of normalization.

## Sign convention

The sign stored at a visit is the sign of its crossing, not a traversal flag:
face along the oriented overpassing strand, and the crossing is positive when the
oriented underpassing strand points to the left, negative when it points to the
right. Equivalently `det(over tangent, under tangent) > 0` for tangents taken in
the direction of travel. `GaussDart.crossingSign_det` proves that this agrees
with the port-level `crossingSign` on every oriented diagram, so the convention
is checked rather than assumed. Both visits to a crossing carry the same sign;
`WellFormed` enforces that through `Encounter.mate`. The prose statement is
`docs/gauss-code.md`.

The general theorems establish structural validity and encounter/count invariants.
Named knot codes and their code-specific results live in `Neuna.Knots`; concrete
regressions live in `Tests.GaussCode`. This module does not supply
general cyclic-invariance or idempotence theorems, a geometric isotopy model, or
a classification of knots.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Representations

/--
The local overpass/underpass role of a visit to a crossing.
This records which arc is above the other, independently of the crossing sign.
-/
inductive Strand where
  /-- The arc passes above the other arc at this visit. -/
  | over
  /-- The arc passes below the other arc at this visit. -/
  | under
  deriving Repr, DecidableEq

/--
The oriented crossing sign, shared by both visits to a well-formed crossing.
It is independent of whether a particular visit is an overpass or an underpass,
and independent of where a component's traversal starts.

The convention: face along the oriented overpassing strand; the crossing is
positive when the oriented underpassing strand points to the left and negative
when it points to the right. Equivalently `det(over tangent, under tangent) > 0`
for tangents in the direction of travel. `GaussDart.crossingSign_det` proves the
port-level `crossingSign` agrees with that determinant, so this is a checked
convention and not an arbitrary label. See `docs/gauss-code.md`.
-/
inductive Sign where
  /-- The oriented underpassing strand points to the left of the overpassing one. -/
  | positive
  /-- The oriented underpassing strand points to the right of the overpassing one. -/
  | negative
  deriving Repr, DecidableEq

/--
One visit along an oriented component to a labeled, signed crossing.
The raw record permits zero labels and inconsistent mates; `WellFormed` supplies
the global constraints rather than enforcing them in the constructor.
-/
structure Encounter where
  /-- Crossing identity; well-formed diagrams require a positive label. -/
  crossing : ℕ
  /-- Whether this visit passes over or under its mate. -/
  strand : Strand
  /-- Oriented crossing sign, equal at both visits in a well-formed diagram. -/
  sign : Sign
  deriving Repr, DecidableEq

/--
An oriented cyclic traversal represented by a linear list of encounters.
The starting point is representational; reversing traversal changes the data.
An empty list records a crossing-free circle, not a missing component.
-/
abbrev Component := List Encounter

/--
An ordered list of oriented components, including any crossing-free circles.
Raw diagrams may be empty or malformed. Component order is significant, and
`WellFormed` is structural: the type does not assert classical realizability.
-/
abbrev Diagram := List Component

/-- Exchange overpass and underpass without changing any crossing label or sign. -/
def Strand.other : Strand → Strand
  | .over => .under
  | .under => .over

/--
The required opposite-strand visit to the same signed crossing.
This only constructs a record; it does not search a diagram or prove existence.
-/
def Encounter.mate (e : Encounter) : Encounter :=
  { e with strand := e.strand.other }

/--
Flatten the component list in component/traversal order.
Multiplicity is retained; crossing-free circles contribute no encounters.
-/
def encounters (D : Diagram) : List Encounter := D.flatten

/--
Structural admissibility of finite signed Gauss data. The diagram must have
at least one component. Every present label is positive, occurs exactly twice,
and has opposite-strand visits carrying the same sign. Empty components and
gaps in labeling are allowed. This predicate asserts neither planar realization
nor geometric knot/link equivalence.
-/
def WellFormed (D : Diagram) : Prop :=
  D ≠ [] ∧ ∀ e ∈ encounters D,
    0 < e.crossing ∧
    (encounters D).countP (fun f => decide (f.crossing = e.crossing)) = 2 ∧
    e.mate ∈ encounters D

/--
Decide all conditions of `WellFormed` by finite traversal.
Returns `false` for an empty component collection or any defective crossing;
individual empty components are allowed. It does not test realizability.
-/
def wellFormedCheck (D : Diagram) : Bool :=
  decide (D ≠ []) && (encounters D).all (fun e =>
    decide (0 < e.crossing) &&
    (decide ((encounters D).countP (fun f => decide (f.crossing = e.crossing)) = 2) &&
      decide (e.mate ∈ encounters D)))

/--
Connect the executable validator to the mathematical structural predicate.
This justifies using `wellFormedCheck` at runtime to enforce `WellFormed`, for
every diagram. It does not extend either notion to a realizability test.
-/
theorem wellFormedCheck_eq_true_iff (D : Diagram) :
    wellFormedCheck D = true ↔ WellFormed D := by
  simp [wellFormedCheck, WellFormed, List.all_eq_true]

/--
Split a count by a strand predicate: every visit is either of strand `s` or of
`Strand.other s`, and the two classes are complementary.
-/
private theorem countP_split_strand (l : List Encounter) (k : ℕ) (s : Strand) :
    l.countP (fun f => decide (f.crossing = k)) =
      l.countP (fun f => decide (f.crossing = k ∧ f.strand = s)) +
      l.countP (fun f => decide (f.crossing = k ∧ f.strand = s.other)) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    cases e.strand <;> cases s <;> simp [Strand.other] <;> omega

/--
The Lean form of the contract sentence "each label occurs once as O and once as
U": in a well-formed diagram the visits to a fixed crossing with a fixed strand
number exactly one.

`WellFormed` states this as "the label occurs twice and the mate occurs"; the
mate has the opposite strand and the same label, so the two formulations agree.
This is the direction that is not immediate from the definition.
-/
theorem wellFormed_visit_strand_count {D : Diagram} (hD : WellFormed D)
    {e : Encounter} (he : e ∈ encounters D) :
    (encounters D).countP
      (fun f => decide (f.crossing = e.crossing ∧ f.strand = e.strand)) = 1 := by
  obtain ⟨-, hcount, hmate⟩ := hD.2 e he
  have hsplit := countP_split_strand (encounters D) e.crossing e.strand
  have ha : 0 < (encounters D).countP
      (fun f => decide (f.crossing = e.crossing ∧ f.strand = e.strand)) := by
    rw [List.countP_eq_length_filter]
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨he, by simp⟩)
  have hb : 0 < (encounters D).countP
      (fun f => decide (f.crossing = e.crossing ∧ f.strand = e.strand.other)) := by
    rw [List.countP_eq_length_filter]
    exact List.length_pos_of_mem
      (List.mem_filter.mpr ⟨hmate, by simp [Encounter.mate]⟩)
  omega

/--
Choose the zero-based index of the minimum-label overpass; if there is no
overpass, use the minimum-label underpass. Empty components return zero.
For malformed data with ties, the first matching visit is chosen; no validation
or relabeling occurs here.
-/
def componentStart (c : Component) : ℕ :=
  let overs := c.filter (fun e => decide (e.strand = .over))
  let candidates := if overs.isEmpty then c else overs
  match candidates with
  | [] => 0
  | e :: es =>
    let k := es.foldl (fun k f => min k f.crossing) e.crossing
    c.findIdx (fun f => decide (f.crossing = k ∧ f.strand = e.strand))

/--
Rotate a component to `componentStart`, preserving cyclic order, orientation,
signs, and labels. Empty components stay empty; raw malformed data is accepted.
-/
def rotateComponent (c : Component) : Component :=
  c.rotate (componentStart c)

/--
Apply `rotateComponent` independently while preserving component order and count.
This is a representational rotation, without validation or component sorting.
-/
def rotateDiagram (D : Diagram) : Diagram := D.map rotateComponent

/--
Crossing labels in flattened encounter order, with repeated visits retained.
This is a list of occurrences rather than a set of crossing identities.
-/
def labels (D : Diagram) : List ℕ := (encounters D).map Encounter.crossing

/--
Apply an arbitrary label map to one visit, preserving strand and sign.
Positivity and injectivity are not checked by this raw transformation.
-/
def relabelEncounter (f : ℕ → ℕ) (e : Encounter) : Encounter :=
  { e with crossing := f e.crossing }

/--
Apply a label map to every encounter while preserving component/traversal order.
It can merge labels or introduce zero; `relabel_wellFormed` states sufficient
hypotheses for preserving structural validity. Normalization does not call it.
-/
def relabel (f : ℕ → ℕ) (D : Diagram) : Diagram :=
  D.map (List.map (relabelEncounter f))

/--
One-based position of `k` in the first-occurrence list of distinct labels.
An absent label returns one plus that list's length. This helper describes a
numbering convention only; it neither validates nor changes a diagram.
-/
def firstLabel (D : Diagram) (k : ℕ) : ℕ := (labels D).eraseDups.idxOf k + 1

/--
Normalize cyclic starting points via `rotateDiagram`, retaining all original
labels, signs, traversal orientations, component order, and empty components.
It accepts raw data. The preservation theorems below are general; the concrete
rotation regressions in `Tests` are not a general proof of cyclic invariance
or idempotence.
-/
def normalize (D : Diagram) : Diagram :=
  rotateDiagram D

/--
Establish that componentwise rotation neither creates nor loses any encounter,
including multiplicities, for arbitrary raw diagrams. This multiset fact supports
validity and counting proofs; it does not preserve linear encounter order or
assert that different starting points normalize identically.
-/
theorem encounters_rotate_perm (D : Diagram) :
    (encounters (rotateDiagram D)).Perm (encounters D) := by
  induction D with
  | nil => simp [encounters, rotateDiagram]
  | cons c D ih =>
    simpa [encounters, rotateDiagram, rotateComponent] using
      (List.rotate_perm c (componentStart c)).append ih

/--
Transfer structural validity across an encounter permutation, provided the
new diagram still has a nonempty component list. The explicit nonemptiness
hypothesis matters because flattening forgets empty circles. The theorem says
nothing about component connectivity, cyclic order, or geometric equivalence.
-/
theorem wellFormed_of_encounters_perm {D E : Diagram}
    (h : (encounters E).Perm (encounters D)) (hne : E ≠ [])
    (hD : WellFormed D) : WellFormed E := by
  refine ⟨hne, ?_⟩
  intro e he
  obtain ⟨hp, hc, hm⟩ := hD.2 e (h.mem_iff.mp he)
  exact ⟨hp, (h.countP_eq _).trans hc, h.mem_iff.mpr hm⟩

/--
Show that changing each component's cyclic start preserves the structural
contract of an already well-formed diagram. This uses encounter multiplicities,
not a geometric isotopy model, and does not prove a canonical representative.
-/
theorem rotateDiagram_wellFormed {D : Diagram} (hD : WellFormed D) :
    WellFormed (rotateDiagram D) := by
  apply wellFormed_of_encounters_perm (encounters_rotate_perm D) _ hD
  simpa [rotateDiagram] using hD.1

/--
Commute flattening with uniform encounter relabeling.
This bookkeeping identity holds even for malformed data; it gives no
injectivity, positivity, or validity guarantee for the chosen label map.
-/
theorem encounters_relabel (f : ℕ → ℕ) (D : Diagram) :
    encounters (relabel f D) = (encounters D).map (relabelEncounter f) := by
  induction D with
  | nil => rfl
  | cons c D ih => simp [encounters, relabel]

/--
Preserve structural validity when a label map is positive and injective on
the labels actually present. The map need not be globally injective. This
allows consistent renaming, but proves neither normalization invariance under
renaming nor any geometric statement.
-/
theorem relabel_wellFormed {D : Diagram} (hD : WellFormed D) (f : ℕ → ℕ)
    (hpos : ∀ k ∈ labels D, 0 < f k)
    (hinj : ∀ x ∈ labels D, ∀ y ∈ labels D, f x = f y → x = y) :
    WellFormed (relabel f D) := by
  refine ⟨?_, ?_⟩
  · simpa [relabel] using hD.1
  intro g hg
  rw [encounters_relabel] at hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  obtain ⟨_, hc, hm⟩ := hD.2 e he
  have hel : e.crossing ∈ labels D := List.mem_map.mpr ⟨e, he, rfl⟩
  refine ⟨hpos e.crossing hel, ?_, ?_⟩
  · rw [encounters_relabel, List.countP_map]
    calc
      _ = (encounters D).countP (fun x => decide (x.crossing = e.crossing)) := by
        apply List.countP_congr
        intro x hx
        change (decide (f x.crossing = f e.crossing) = true ↔
          decide (x.crossing = e.crossing) = true)
        simp only [decide_eq_true_eq]
        exact ⟨hinj x.crossing (List.mem_map.mpr ⟨x, hx, rfl⟩) e.crossing hel,
          congrArg f⟩
      _ = 2 := hc
  · rw [encounters_relabel]
    exact List.mem_map.mpr ⟨e.mate, hm, rfl⟩

/--
Guarantee that normalization preserves structural admissibility when the
input is well formed. This is a preservation result, not a proof of
normalization idempotence, general cyclic invariance, or geometric equivalence.
-/
theorem normalize_wellFormed {D : Diagram} (hD : WellFormed D) :
    WellFormed (normalize D) := by
  exact rotateDiagram_wellFormed hD

/--
Guarantee that normalization preserves every component slot, including
crossing-free circles, even on raw data. Equal component counts alone do not
establish equal diagrams, equal connectivity, or link equivalence.
-/
theorem normalize_component_count (D : Diagram) :
    (normalize D).length = D.length := by
  simp [normalize, rotateDiagram]

/--
Guarantee that normalization preserves the total number of visits on all
raw diagrams. This is a counting consequence of permutation, not a claim
about crossing validity or canonical normalized output.
-/
theorem normalize_encounter_count (D : Diagram) :
    (encounters (normalize D)).length = (encounters D).length := by
  exact (encounters_rotate_perm D).length_eq

/--
Expose the full encounter-multiset invariant of normalization, stronger than
preserving the total visit count. It still forgets component grouping and
linear order, so it does not characterize diagram or geometric equivalence.
-/
theorem normalize_encounters_perm (D : Diagram) :
    (encounters (normalize D)).Perm (encounters D) := encounters_rotate_perm D

/--
A diagram paired with a proof of `WellFormed`.
The proof certifies only the finite structural crossing contract, with no
planarity, consecutive-numbering, or geometric realization requirement.
-/
abbrev ValidDiagram := { D : Diagram // WellFormed D }

/--
Normalize a proof-carrying diagram and transport its structural-validity proof.
The result carries the preservation guarantee of `normalize_wellFormed`, not
a proof that the output is a unique representative of a knot or link.
-/
def normalizeValid (D : ValidDiagram) : ValidDiagram :=
  ⟨normalize D.val, normalize_wellFormed D.property⟩

/--
Exclude the empty collection of components from the structural model.
This distinguishes no components from one crossing-free circle; individual
empty components remain admissible.
-/
theorem empty_not_wellFormed : ¬ WellFormed [] := by
  simp [WellFormed]

end Neuna.Representations
