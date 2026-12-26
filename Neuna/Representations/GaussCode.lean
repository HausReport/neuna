/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Clean.Circle

public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Rotate
public import Neuna.Representations.CodePayload
public import Neuna.Representations.CodeWord
public import Neuna.Representations.Sense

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

`mirror` and `reversed` are code operations on visits, not planar constructions.
Mirroring exchanges over and under and negates the sign -- swapping strands alone
would leave the sign inconsistent with the crossing convention. Reversal reverses
each component's traversal and leaves signs alone, which is whole-link reversal;
reversing a single component of a link instead negates the signs of the crossings it
visits exactly once. Both preserve structural validity. Neither identifies a code with
the mirror image or reversed knot, which needs Reidemeister equivalence; and mirroring
does not commute with `normalize`, because normalization starts a component at its
minimum-label overpass.

`DirectedDiagram.mirror` and `DirectedDiagram.reverse` also reverse each isolated
circle's sense, since reflection and retraversal both do; a circle recorded as collided
(`?`) stays collided, because a collision is not a sense to reverse. `renumber` names
crossings by first appearance and `sameUpToRotation` decides whether two components agree
after some start position and renaming -- a decision about signed words, not about knots,
and no claim about planar realization.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Representations

open Neuna.Clean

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

/--
A component as a word of the shared envelope: closed, marker-free, payload unchanged.

This is the whole difference between a link code and a tangle code at the level of types.
A link component has no boundary ends and no sense marker, so it embeds in `Code Encounter`
as a bare closed word; a tangle code allows arcs, which is the boundary, and markers on words
that carry crossings.
-/
def Component.toWord (c : Component) : CodeWord Encounter := .closed Circle.unoriented c

/-- The embedding does not touch the payload. -/
@[simp] theorem Component.toWord_payload (c : Component) : c.toWord.payload = c := rfl

/-- A diagram as a `Code`: the link code written in the shared envelope. -/
def Diagram.toCode (D : Diagram) : Code Encounter := D.map Component.toWord

/-- Reading the words back gives the diagram. -/
@[simp] theorem Diagram.toCode_payload (D : Diagram) : D.toCode.map CodeWord.payload = D := by
  rw [Diagram.toCode, List.map_map]
  have h : (CodeWord.payload ∘ Component.toWord) = id := by
    funext c
    rfl
  rw [h, List.map_id]

/-- Every word of a link code is closed and carries no marker.  A tangle code is the same
grammar with those two restrictions lifted. -/
theorem Diagram.toCode_words (D : Diagram) :
    ∀ w ∈ D.toCode, w.isClosed = true ∧ w.circle = Circle.unoriented := by
  intro w hw
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hw
  exact ⟨rfl, rfl⟩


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
private theorem countP_split_strand (l : List Encounter) (k : Nat) (s : Strand) :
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
Negate an oriented crossing sign.

A reflection exchanges which strand is above, and the sign is read from the ordered
pair (over-direction, under-direction), so reflection reverses it. Negation is an
involution: applying it twice returns the original sign.
-/
def Sign.neg : Sign → Sign
  | .positive => .negative
  | .negative => .positive

/-- Negating a sign twice recovers it. -/
@[simp] theorem Sign.neg_neg (s : Sign) : s.neg.neg = s := by
  cases s <;> rfl

/-- A sign is never its own negation, so mirroring changes every sign present. -/
theorem Sign.neg_ne (s : Sign) : s.neg ≠ s := by
  cases s <;> decide

/--
The mirrored visit to the same crossing: opposite strand and negated sign.

Swapping the strand alone would leave the sign inconsistent with the crossing
convention, since the sign is antisymmetric in the ordered pair (over, under). The
record operation below changes both together and preserves the label. It neither
searches a diagram nor proves that a mirror diagram realizes the mirrored knot.
-/
def Encounter.mirror (e : Encounter) : Encounter :=
  { e with strand := e.strand.other, sign := e.sign.neg }

/-- Mirroring a visit twice recovers it, since both component maps are involutions. -/
@[simp] theorem Encounter.mirror_mirror (e : Encounter) : e.mirror.mirror = e := by
  cases e with
  | mk c s g => cases s <;> cases g <;> rfl

/-- Mirroring a visit commutes with taking its mate. -/
theorem Encounter.mirror_mate (e : Encounter) : e.mirror.mate = e.mate.mirror := rfl

/--
Mirror every visit in place: swap strand, negate sign, keep label, component order,
and traversal order.

This is the code-level mirror operation. It is not a planar construction, and it does
not by itself identify a diagram with its mirror image: that needs Reidemeister
equivalence of the two codes, which this module does not model. Apply `Sign.neg` to
the crossing signs of a code together with `Strand.other`, not one without the other.
-/
def mirror (D : Diagram) : Diagram := D.map (List.map Encounter.mirror)

/--
Reverse the traversal direction of every component, leaving labels, strands, signs,
component order, and component count untouched.

This is whole-link reversal. Reversing the orientation reverses both strands at every
crossing, and the sign is read from that ordered pair, so no sign changes. Reversing a
single component of a link is a different operation: it negates the sign of every
crossing that component visits exactly once, so it is not expressible this way.
-/
def reversed (D : Diagram) : Diagram := D.map List.reverse

/--
Flattening commutes with the pointwise mirror map, so mirroring preserves encounter
multiplicity exactly. Raw malformed data is accepted.
-/
theorem encounters_mirror (D : Diagram) :
    encounters (mirror D) = (encounters D).map Encounter.mirror := by
  induction D with
  | nil => rfl
  | cons _c _D _ih => simp [encounters, mirror]

/--
Reversal permutes the flattened encounters, forgetting only linear order. Component
grouping and the multiplicity of every encounter are retained.
-/
theorem encounters_reversed_perm (D : Diagram) :
    (encounters (reversed D)).Perm (encounters D) := by
  induction D with
  | nil => simp [encounters, reversed]
  | cons c D ih =>
    simpa [encounters, reversed] using
      (List.reverse_perm c).append ih

/-- Mirroring is an involution on raw diagrams. -/
@[simp] theorem mirror_mirror (D : Diagram) : mirror (mirror D) = D := by
  simp [mirror, List.map_map, Function.comp_def, Encounter.mirror_mirror]

/-- Reversing is an involution on raw diagrams. -/
@[simp] theorem reversed_reversed (D : Diagram) : reversed (reversed D) = D := by
  simp [reversed, List.map_map]

/--
Mirroring preserves structural admissibility. Opposite-strand pairing and sign
agreement are both re-established in the mirrored visits, so a well-formed code stays
well formed. This says nothing about planar realization or knot equivalence.
-/
theorem mirror_wellFormed {D : Diagram} (hD : WellFormed D) : WellFormed (mirror D) := by
  refine ⟨?_, ?_⟩
  · simpa [mirror] using hD.1
  intro g hg
  rw [encounters_mirror] at hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hp, hc, hm⟩ := hD.2 e he
  refine ⟨hp, ?_, ?_⟩
  · rw [encounters_mirror, List.countP_map]
    exact hc
  · rw [encounters_mirror]
    exact List.mem_map.mpr ⟨e.mate, hm, (Encounter.mirror_mate e).symm⟩

/--
Reversing preserves structural admissibility, because it only permutes encounters.
This is a consequence of multiplicity, not of geometric isotopy.
-/
theorem reversed_wellFormed {D : Diagram} (hD : WellFormed D) : WellFormed (reversed D) := by
  apply wellFormed_of_encounters_perm (encounters_reversed_perm D) _ hD
  simpa [reversed] using hD.1

/--
Whether the component meets crossing `k` exactly once, so that `k` is shared with
another component rather than crossing itself inside this one.

Counts are raw: a malformed component meeting `k` three times answers `false`.
-/
def meetsOnce (c : Component) (k : ℕ) : Bool :=
  decide (c.countP (fun e => decide (e.crossing = k)) = 1)

/--
Negate the sign of every visit to a crossing that `p` marks, leaving labels, strands,
and order alone.

This is the sign half of reversing a single component, and it has to be applied to the
whole diagram rather than to that component alone: a shared crossing must keep one sign
across both its visits. The decision depends only on the label, so the two visits of a
crossing always move together.
-/
def flipAt (p : ℕ → Bool) : Encounter → Encounter :=
  fun e => if p e.crossing then { e with sign := e.sign.neg } else e

/--
Apply `flipAt` to every visit of every component. Component order, count, and every
label are preserved; only the marked signs change.
-/
def flipDiagram (p : ℕ → Bool) (D : Diagram) : Diagram := D.map (List.map (flipAt p))

/--
Reverse the traversal of the `i`-th component alone, leaving the other components,
labels, strands, and signs untouched. An index past the end is the identity.
-/
def reverseAt : ℕ → Diagram → Diagram
  | 0, [] => []
  | 0, c :: rest => c.reverse :: rest
  | _ + 1, [] => []
  | i + 1, c :: rest => c :: reverseAt i rest

/--
Reverse the traversal of the `i`-th component of a link, adjusting signs.

Reversing one component reverses one strand at every crossing that component shares with
another component, and both strands at every crossing of its own. The sign reads that
ordered pair, so exactly the shared crossings change sign -- and they change at both of
their visits, which is why the flip is applied across the whole diagram rather than to
the reversed component alone. A reversal that left the signs fixed would
describe no orientation of the link.

An out-of-range index is the identity. Reversing a knot's only component is `reversed`.
Reversing every component in turn flips each shared crossing once per component that
meets it, so twice, which agrees with `reversed`; that agreement is checked on the
fixtures in `Tests.Knots`, not proved in general here.
-/
def reverseComponent (i : ℕ) (D : Diagram) : Diagram :=
  flipDiagram (fun k => meetsOnce (D.getD i []) k) (reverseAt i D)

/-- Flipping preserves the crossing label of a visit. -/
@[simp] theorem flipAt_crossing (p : ℕ → Bool) (e : Encounter) :
    (flipAt p e).crossing = e.crossing := by
  unfold flipAt; split <;> rfl

/--
Flipping commutes with taking the mate, because the decision depends only on the label
and the mate shares it. This is what keeps the two visits of a crossing in agreement.
-/
theorem flipAt_mate (p : ℕ → Bool) (e : Encounter) : (flipAt p e).mate = flipAt p e.mate := by
  have hc : e.mate.crossing = e.crossing := by cases e with | mk c s g => rfl
  unfold flipAt
  rw [hc]
  by_cases hp : p e.crossing = true <;> simp [hp, Encounter.mate, Strand.other]

/--
Flattening commutes with the sign flip, so the encounter multiset is preserved exactly.
-/
theorem encounters_flipDiagram (p : ℕ → Bool) (D : Diagram) :
    encounters (flipDiagram p D) = (encounters D).map (flipAt p) := by
  induction D with
  | nil => rfl
  | cons _ _ _ => simp [encounters, flipDiagram]

/--
A sign flip that treats both visits of a crossing alike preserves structural validity:
labels, strands, and multiplicities are untouched, and mates stay mates.
-/
theorem flipDiagram_wellFormed {D : Diagram} (p : ℕ → Bool) (hD : WellFormed D) :
    WellFormed (flipDiagram p D) := by
  refine ⟨by simpa [flipDiagram] using hD.1, ?_⟩
  intro g hg
  rw [encounters_flipDiagram] at hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hp, hc, hm⟩ := hD.2 e he
  refine ⟨by rw [flipAt_crossing]; exact hp, ?_, ?_⟩
  · rw [encounters_flipDiagram, List.countP_map]
    have hcomp : ((fun f : Encounter => decide (f.crossing = (flipAt p e).crossing)) ∘ flipAt p)
        = fun f => decide (f.crossing = e.crossing) := by
      funext x
      simp only [Function.comp_apply, flipAt_crossing]
    rw [hcomp, hc]
  · rw [encounters_flipDiagram]
    exact List.mem_map.mpr ⟨e.mate, hm, (flipAt_mate p e).symm⟩

/-- Reversing one component permutes the flattened encounters. -/
theorem encounters_reverseAt_perm (i : ℕ) (D : Diagram) :
    (encounters (reverseAt i D)).Perm (encounters D) := by
  induction i generalizing D with
  | zero =>
    match D with
    | [] => simp [reverseAt, encounters]
    | c :: _ => simpa [reverseAt, encounters] using
        (List.reverse_perm c).append (List.Perm.refl _)
  | succ i ih =>
    match D with
    | [] => simp [reverseAt, encounters]
    | c :: rest => simpa [reverseAt, encounters] using (List.Perm.refl c).append (ih rest)

/--
Reversing one component of a structurally valid link preserves structural validity.
The reversal only permutes one component's visits, and the sign flip keeps each
crossing's two visits in agreement.

This is not a claim that the result realizes the reversed link, only that the signed
data stays admissible.
-/
theorem reverseComponent_wellFormed {D : Diagram} (i : ℕ) (hD : WellFormed D) :
    WellFormed (reverseComponent i D) := by
  have hne : reverseAt i D ≠ [] := by
    match D with
    | [] => exact (hD.1 rfl).elim
    | _ :: _ => cases i <;> simp [reverseAt]
  exact flipDiagram_wellFormed _
    (wellFormed_of_encounters_perm (encounters_reverseAt_perm i D) hne hD)

/-! ## Canonical naming for comparing codes -/

/--
Relabel crossings by order of first appearance: the first distinct label met becomes `1`,
the next `2`, and so on. Strands, signs and traversal order are untouched.

First-appearance numbering is what makes two spellings of one component comparable: the
names then carry no information beyond the pattern of coincidences between visits.
-/
def renumber (c : Component) : Component :=
  let seen := (c.map Encounter.crossing).eraseDups
  c.map fun e => { e with crossing := seen.idxOf e.crossing + 1 }

/-- Position of a value in a list of labels is preserved by an injective relabelling. -/
private lemma idxOf_map (g : ℕ → ℕ) (hinj : Function.Injective g) (a : ℕ) (l : List ℕ) :
    (l.map g).idxOf (g a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b rest ih => simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, hinj.eq_iff, ih]

/-- Deduplication commutes with an injective relabelling. -/
private lemma eraseDups_map (g : ℕ → ℕ) (hinj : Function.Injective g) (l : List ℕ) :
    (l.map g).eraseDups = (l.eraseDups).map g := by
  suffices h : ∀ n, ∀ l : List ℕ, l.length = n → (l.map g).eraseDups = (l.eraseDups).map g from
    h l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl
    match l with
    | [] => rfl
    | a :: rest =>
      simp only [List.map_cons, List.eraseDups_cons]
      congr 1
      rw [List.filter_map]
      have hp : ((fun b : ℕ => !b == g a) ∘ g) = fun b : ℕ => !b == a := by
        funext x
        by_cases h : x = a
        · simp [h]
        · have h2 : g x ≠ g a := fun hg => h (hinj hg)
          simp [h, h2]
      rw [hp]
      exact ih _ (by
        have := List.length_filter_le (fun b : ℕ => !b == a) rest
        simp at hl ⊢
        omega) _ rfl

/--
`renumber` ignores what the crossings are called: renaming them injectively first gives
the same result. This is the sense in which a code's labels are bookkeeping.

Injective is the right hypothesis: a collapse of two labels changes the word, and with it
the component it spells.
-/
theorem renumber_relabel (f : ℕ → ℕ) (hinj : Function.Injective f) (c : Component) :
    renumber (c.map (relabelEncounter f)) = renumber c := by
  unfold renumber
  set A := ((c.map (relabelEncounter f)).map Encounter.crossing).eraseDups with hA
  set B := (c.map Encounter.crossing).eraseDups with hB
  have hmaps : (c.map (relabelEncounter f)).map Encounter.crossing
      = (c.map Encounter.crossing).map f := by
    rw [List.map_map, List.map_map]
    congr 1
  have hAB : A = B.map f := by
    rw [hA, hB, hmaps, eraseDups_map f hinj]
  rw [hAB, List.map_map]
  congr 1
  funext e
  simp only [Function.comp_apply, relabelEncounter, idxOf_map f hinj]

/-- The cyclic starts of a component, one per position, plus one for the empty component so
that the list is never empty. -/
def rotations (c : Component) : List Component :=
  (List.range (c.length + 1)).map fun k => c.rotate k

/--
Decide whether two components differ only in where the traversal starts and what the
crossings are called.

`sameUpToRotation_iff` states exactly what is decided: some enumerated rotation of the
first has the same `renumber`ed form as the second. That is sameness of signed Gauss
words. It is not sameness of knots, and it says nothing about planar realization; a `false`
answer means the words differ, not that the links do.
-/
def sameUpToRotation (c d : Component) : Bool :=
  (rotations c).any fun r => renumber r == renumber d

/-- `sameUpToRotation` answers true exactly when some rotation of the first component has
the same renumbered form as the second. -/
theorem sameUpToRotation_iff (c d : Component) :
    sameUpToRotation c d = true ↔ ∃ k, k < c.length + 1 ∧ renumber (c.rotate k) = renumber d := by
  unfold sameUpToRotation rotations
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hbeq⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact ⟨k, List.mem_range.mp hk, by simpa [beq_iff_eq] using hbeq⟩
  · rintro ⟨k, hk, heq⟩
    exact ⟨c.rotate k, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, by
      simpa [beq_iff_eq] using heq⟩

/--
Exclude the empty collection of components from the structural model.
This distinguishes no components from one crossing-free circle; individual
empty components remain admissible.
-/
theorem empty_not_wellFormed : ¬ WellFormed [] := by
  simp [WellFormed]

/--
A component with no encounters is a crossing-free circle: the `Diagram`-level spelling of a
circle that no code word carries. Every other component is a circle that does carry encounters.
-/
def Component.isFreeCircle (c : Component) : Bool := c.isEmpty

/-- Number of crossing-free components, each represented by an empty component. -/
def freeCircleCount (D : Diagram) : ℕ := (D.filter Component.isFreeCircle).length

/--
A diagram together with a direction for each of its crossing-free components.

`Component` is a list of encounters, so an isolated circle is an empty component and has
nowhere to record a direction.  The direction is metadata about the component, as free
circle metadata is in `TraceSource.circles`, and is kept in a list indexed by the
crossing-free components in order of appearance.  Raw `Diagram` data therefore cannot
distinguish a clockwise circle from a counterclockwise one; only this wrapper can.
-/
structure DirectedDiagram where
  /-- The underlying Gauss data. -/
  diagram : Diagram
  /--
  One entry per crossing-free component, in order of appearance.

  Each entry is a full `Circle`, so a direction, an absent direction, and a conflict count are
  all recorded here and none of them is spelled by the crossing data. A bare circle and a
  collided one are different statements and this field keeps them apart.
  -/
  dirs : List Circle := []
  deriving Repr, DecidableEq

/-- Forget all circle directions. -/
def DirectedDiagram.forget (D : DirectedDiagram) : Diagram := D.diagram

/-- The direction list has one entry per crossing-free component. -/
def DirectedDiagram.Consistent (D : DirectedDiagram) : Prop :=
  D.dirs.length = freeCircleCount D.diagram

/-- Every crossing-free component carries a sense. A bare or collided marker does not. -/
def DirectedDiagram.Directed (D : DirectedDiagram) : Prop :=
  ∀ d ∈ D.dirs, d.IsDirected

/--
Mirror the underlying code and reverse the sense of every directed circle.

A reflection reverses a circle's orientation, so the crossing half alone would be wrong
here even though it is right for diagrams without free circles. `Circle.flip` leaves a bare
or collided circle as it was: neither has a sense to reverse.
-/
def DirectedDiagram.mirror (X : DirectedDiagram) : DirectedDiagram :=
  ⟨Neuna.Representations.mirror X.diagram, X.dirs.map Circle.flip⟩

/--
Reverse every component and reverse the sense of every directed circle.

Traversing a crossing-free circle the other way exchanges clockwise and counterclockwise,
so the direction list moves with the code.
-/
def DirectedDiagram.reverse (X : DirectedDiagram) : DirectedDiagram :=
  ⟨Neuna.Representations.reversed X.diagram, X.dirs.map Circle.flip⟩

/-- Forgetting directions commutes with mirroring: the two operations touch disjoint parts
of the wrapper. -/
@[simp] theorem DirectedDiagram.forget_mirror (X : DirectedDiagram) :
    X.mirror.forget = Neuna.Representations.mirror X.forget := rfl

/-- Forgetting directions commutes with reversal. -/
@[simp] theorem DirectedDiagram.forget_reverse (X : DirectedDiagram) :
    X.reverse.forget = Neuna.Representations.reversed X.forget := rfl

/-- Mirroring a directed diagram is an involution. -/
@[simp] theorem DirectedDiagram.mirror_mirror (X : DirectedDiagram) :
    X.mirror.mirror = X := by
  cases X with
  | mk diagram dirs => simp [DirectedDiagram.mirror, List.map_map, Function.comp_def]

/-- Reversing a directed diagram is an involution. -/
@[simp] theorem DirectedDiagram.reverse_reverse (X : DirectedDiagram) :
    X.reverse.reverse = X := by
  cases X with
  | mk diagram dirs => simp [DirectedDiagram.reverse, List.map_map, Function.comp_def]

/-- Mirroring changes no crossing and removes no circle, so it preserves the direction
count that `Consistent` asserts. -/
theorem DirectedDiagram.mirror_consistent {X : DirectedDiagram} (h : X.Consistent) :
    X.mirror.Consistent := by
  have hempty : ∀ c : Component, (c.map Encounter.mirror).isEmpty = c.isEmpty := by
    intro c
    rw [Bool.eq_iff_iff]
    simp [List.isEmpty_iff]
  have key : ∀ D : Diagram,
      freeCircleCount (D.map (List.map Encounter.mirror)) = freeCircleCount D := by
    intro D
    unfold freeCircleCount
    induction D with
    | nil => rfl
    | cons c rest ih =>
      simp only [Component.isFreeCircle, List.map_cons, List.filter_cons, hempty c]
      by_cases h : c.isEmpty <;> simp [h, ih]
  have hfc : freeCircleCount X.mirror.diagram = freeCircleCount X.diagram := key X.diagram
  unfold DirectedDiagram.Consistent at h ⊢
  simp only [DirectedDiagram.mirror, List.length_map]
  exact h.trans hfc.symm

/-- Reversal preserves the direction count that `Consistent` asserts. -/
theorem DirectedDiagram.reverse_consistent {X : DirectedDiagram} (h : X.Consistent) :
    X.reverse.Consistent := by
  have hempty : ∀ c : Component, c.reverse.isEmpty = c.isEmpty := by
    intro c
    rw [Bool.eq_iff_iff]
    simp [List.isEmpty_iff]
  have key : ∀ D : Diagram, freeCircleCount (D.map List.reverse) = freeCircleCount D := by
    intro D
    unfold freeCircleCount
    induction D with
    | nil => rfl
    | cons c rest ih =>
      simp only [Component.isFreeCircle, List.map_cons, List.filter_cons, hempty c]
      by_cases h : c.isEmpty <;> simp [h, ih]
  have hfc : freeCircleCount X.reverse.diagram = freeCircleCount X.diagram := key X.diagram
  unfold DirectedDiagram.Consistent at h ⊢
  simp only [DirectedDiagram.reverse, List.length_map]
  exact h.trans hfc.symm

/-- Mirroring preserves the underlying structural validity. -/
theorem DirectedDiagram.mirror_wellFormed {X : DirectedDiagram} (h : WellFormed X.diagram) :
    WellFormed X.mirror.diagram :=
  Neuna.Representations.mirror_wellFormed h

/-- Reversal preserves the underlying structural validity. -/
theorem DirectedDiagram.reverse_wellFormed {X : DirectedDiagram} (h : WellFormed X.diagram) :
    WellFormed X.reverse.diagram :=
  reversed_wellFormed h

/-- Forgetting directions identifies the two senses of an isolated circle. -/
theorem forget_ignores_circle_dir :
    DirectedDiagram.forget ⟨[], [Circle.positive]⟩ =
      DirectedDiagram.forget ⟨[], [Circle.negative]⟩ :=
  rfl

/-- The directed data does distinguish them. -/
theorem circle_dir_distinguishes :
    (⟨[], [Circle.positive]⟩ : DirectedDiagram) ≠ ⟨[], [Circle.negative]⟩ := by
  simp [Circle.positive, Circle.negative]

/-- A collided circle is not the same as a bare one: `?` writes a conflict, nothing writes no
sense, and the two states stay apart. -/
theorem collided_is_not_bare :
    (⟨[], [Circle.collided []]⟩ : DirectedDiagram) ≠ ⟨[], [Circle.unoriented]⟩ := by
  simp [Circle.collided, Circle.unoriented]

/-- Mirroring a collided circle leaves it collided rather than inventing a sense, and interchanges
the colours of its word: a black hole's two arrows point in, and a mirror reverses both. -/
@[simp] theorem mirror_collided :
    (DirectedDiagram.mirror ⟨[], [Circle.collided [Hole.black]]⟩).dirs =
      [Circle.collided [Hole.white]] := by decide

end Neuna.Representations
