/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.CrossingSign
public import Neuna.Representations.Trace.LinkComponents
public import Neuna.Representations.Tangle.Components

/-!
# Counting a trace: strands, collisions and free circles

A trace is a crossing structure with a pairing at each crossing, so its strands are the components
of the resulting one-manifold: the orbits of "pair the ports, then cross the edge". A strand is
counted once, and a dart-free circle is counted once, because it is a strand with nothing on it.

Both layers compute strand counts including original dart-free circles. Their existing
`collisionCount` and `collisionMultiset` count only smoothing-generated joints: original circles
contribute zero to that distribution even when they carry inherited conflict words.
`inheritedCollisionCount` counts those original word lengths. `totalCollisionCount` adds the two
contributions, and `totalCollisionMultiset` substitutes each original circle's inherited count
for its former zero entry. Neither operation changes the number of strand components.
`Neuna.FRED.Observations.collisions` retains the generated-only meaning.

A collision is the other thing a trace records. At a smoothed crossing the pairing joins two ports;
when the two darts at that joint agree about whether they point into the crossing, the strand's
arrows conflict there, and the joint is recorded as a collision. Every smoothed crossing has two
joints and collides at both or at neither, so `collisionCount` — which counts joints — is twice the
number of colliding crossings. That is why the curl's colliding smoothing reports two.

A diagram is a trace at the root, so `strandCount (LinkTrace.root S)` and
`collisionCount (LinkTrace.root S)` are the diagram's numbers and need no separate functions.

## Free circles

A **free circle** of a trace is a closed component of *that trace* on which every crossing has been
resolved. Its provenance is irrelevant: it may have been present in the source diagram, in which
case it has no darts, or it may have been created by resolving crossings, in which case it is made
of the crossing's darts. A component that still passes through an unresolved crossing is not a free
circle, because it is not yet a circle. A tangle's open strands are not free circles either,
because they meet the disk boundary.

The signed-circle counts and positive-collision-circle count depend on the state. A collided
circle count counts circles with at least one recorded occurrence, not occurrences or joints.
These counts need not cover every free circle: original `unoriented` and `collided []` circles
belong to none of the three categories. The representation and that behavior are unchanged.

## The sense of a created circle is not geometric

`Sense.directed p` on a created circle reports whether the circle's arrows run with the
source's orientation *as reported from a chosen dart*, not whether the circle is clockwise or
counterclockwise in the plane. `senseAt T d` is `directed (!S.incoming d)` when the strand has
no collision joint, so on its own it is a property of the reporting dart. The classification below
fixes the choice by reporting each component from the first of its darts in a fixed order, which
makes the partition well defined and repeatable, but it is a convention and not a geometry. Only
the source's own circles carry a geometric direction, through their `FreeCircleDecoration`.

## What is not claimed

These count the trace as a pairing structure. They are not claims that either number is a link
invariant, and they do not check that the trace's smoothing history is admissible.
The generated collision count
is a property of the state: the root has no generated joints, but may have inherited decorations
and a nonzero total collision count.
-/

@[expose] public section

namespace Neuna.Representations

open Neuna.CombinatorialMaps

/-- Every dart of a link trace, in a fixed order: by crossing, then by port. -/
def allDarts (n : ℕ) : List (Dart n) :=
  (List.finRange n).flatMap fun v =>
    ([0, 1, 2, 3] : List ℕ).map fun p => (v, ((p : ℕ) : ZMod 4))

/-- Every crossing on this component has been resolved, so the component is a circle. -/
def resolvedComponent {n : ℕ} {S : TraceSource n} (T : LinkTrace S)
    (C : Finset (Dart n)) : Bool :=
  (C.filter fun d => (T.choice d.1).isSome = false).card == 0

/-- The free circles of a link trace: the components with no unresolved crossing. A source circle
has no darts, so it is free at every node and is counted separately. -/
def freeCircleComponents {n : ℕ} {S : TraceSource n} (T : LinkTrace S) :
    Finset (Finset (Dart n)) :=
  T.strandDartComponents.filter fun C => resolvedComponent T C = true

/-- Read a generated free circle as ordered entry/exit dart pairs, retaining compatible and
collision joints. The list follows `strandVisits` unchanged and is interpreted cyclically,
with the last entry followed by the first. The starting dart fixes the basepoint and reporting
direction; no rotation, reversal or canonicalization is performed. -/
def LinkTrace.freeCircleJointVisits {n : ℕ} {S : TraceSource n} (T : LinkTrace S)
    (start : Dart n) (_h : T.componentOf start ∈ freeCircleComponents T) :
    List (Dart n × Dart n) :=
  (T.strandVisits start).map fun d => (d, T.localPairing d)

/-- A component's representative dart: the first of its darts in the fixed order. -/
def repDart {n : ℕ} (C : Finset (Dart n)) : Option (Dart n) :=
  (allDarts n).find? fun d => decide (d ∈ C)

/-- The signed contribution of one visit to the circle it belongs to. -/
def visitSign {n : ℕ} {S : TraceSource n} (T : LinkTrace S) (d : Dart n) : Int :=
  TraceCore.visitSignAt S.incoming T.localPairing d

/-- The sense of the strand through `start`, walking from an arrival.

`start` must be a dart the source's arrows point into, so that each visit is entered on its arrival
dart; the arrivals of one strand are exactly one of the walk's two halves, so this fixes the
direction without any dart standing for the whole circle.

* any visit whose two darts point the same way is a collision, so the count is reported instead;
* otherwise every visit runs from its arrival into its departure, and the sense is the net crossing
  sign of its visits, with `directed true` for `1` and `false` for `-1`. A strand whose visits
  carry both signs nets no sign and is reported `unoriented` rather than guessed. -/
def strandSense {n : ℕ} {S : TraceSource n} (T : LinkTrace S) (start : Dart n) : Sense :=
  TraceCore.senseOfWalk (T.visitWord start) ((T.strandVisits start).map (visitSign T)).sum

/-- The sense of a free circle, walked from one of its darts that the source's arrows point into.
A circle with a directed visit always has one; when every visit collides the walk starts anywhere,
because only the collision count is reported. -/
def componentSense {n : ℕ} {S : TraceSource n} (T : LinkTrace S)
    (C : Finset (Dart n)) : Sense :=
  match (allDarts n).find? (fun d => decide (d ∈ C) && S.incoming d) with
  | some d => strandSense T d
  | none =>
    match repDart C with
    | some d => strandSense T d
    | none => .unoriented

/-- Resolution of a component, unfolded: every crossing it visits has been smoothed. -/
theorem resolvedComponent_iff {n : ℕ} {S : TraceSource n} (T : LinkTrace S)
    {C : Finset (Dart n)} :
    resolvedComponent T C = true ↔ ∀ d ∈ C, (T.choice d.1).isSome := by
  simp only [resolvedComponent, beq_iff_eq, Finset.card_eq_zero]
  constructor
  · intro h d hd
    by_contra hf
    have hf' : (T.choice d.1).isSome = false := by
      cases hc : (T.choice d.1).isSome <;> simp_all
    have hmem : d ∈ C.filter (fun d => (T.choice d.1).isSome = false) :=
      Finset.mem_filter.2 ⟨hd, hf'⟩
    rw [h] at hmem
    simp at hmem
  · intro h
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hf⟩
      have hone := h x hx
      rw [hone] at hf
      exact Bool.noConfusion hf
    · intro hempty
      simp at hempty

/-- A component is a free circle exactly when it is a strand component of the trace and every
crossing on it has been resolved.

This is the statement that a circle created by smoothing is a *resolution* fact, not a stored
object: the component exists in the trace all along, and it becomes a circle when its last
crossing is smoothed. -/
theorem mem_freeCircleComponents {n : ℕ} {S : TraceSource n} (T : LinkTrace S)
    {C : Finset (Dart n)} :
    C ∈ freeCircleComponents T ↔
      C ∈ T.strandDartComponents ∧ ∀ d ∈ C, (T.choice d.1).isSome := by
  rw [freeCircleComponents, Finset.mem_filter, resolvedComponent_iff]

/-- Every crossing a free circle visits has been smoothed. So every joint of a created circle is a
smoothing joint, which is what makes its collision count a count of smoothing collisions. -/
theorem free_circle_crossings_smoothed {n : ℕ} {S : TraceSource n} (T : LinkTrace S)
    {C : Finset (Dart n)} (hC : C ∈ freeCircleComponents T) {d : Dart n} (hd : d ∈ C) :
    (T.choice d.1).isSome :=
  (mem_freeCircleComponents T).1 hC |>.2 d hd

/-- Free circles of a link trace whose sense is `positive`, source circles included. -/
def freeCircleSenseCount {n : ℕ} {S : TraceSource n} (T : LinkTrace S) (positive : Bool) : ℕ :=
  ((freeCircleComponents T).filter fun C => (componentSense T C).toOption = some positive).card
    + (List.finRange S.freeCircles).countP fun i =>
        (S.circles.get i).sense.toOption == some positive

/-- Free circles of a link trace that report at least one collision joint, source circles
included. -/
def freeCircleCollisionCount {n : ℕ} {S : TraceSource n} (T : LinkTrace S) : ℕ :=
  ((freeCircleComponents T).filter fun C => 0 < (componentSense T C).collisionCount).card
    + (List.finRange S.freeCircles).countP fun i => 0 < (S.circles.get i).sense.collisionCount

/-- Every dart of a tangle trace, in a fixed order: interior crossings first, then boundary. -/
def allTangleDarts (n m : ℕ) : List (TangleDart n m) :=
  ((List.finRange n).flatMap fun v =>
      ([0, 1, 2, 3] : List ℕ).map fun p => Sum.inl (v, ((p : ℕ) : ZMod 4)))
    ++ (List.finRange (2 * m)).map Sum.inr

/-- Whether the crossing at this tangle dart has been resolved; a boundary incidence carries no
crossing and is always resolved. -/
def resolvedAt {n m : ℕ} {S : Tangle n m} (T : TangleTrace S) (d : TangleDart n m) : Bool :=
  match d with
  | Sum.inl v => (T.choice v.1).isSome
  | Sum.inr _ => true

/-- Every crossing on this tangle component has been resolved. -/
def resolvedTangleComponent {n m : ℕ} {S : Tangle n m} (T : TangleTrace S)
    (C : Finset (TangleDart n m)) : Bool :=
  (C.filter fun d => resolvedAt T d = false).card == 0

/-- The free circles of a tangle trace: components with no boundary incidence and no unresolved
crossing. -/
def tangleFreeCircleComponents {n m : ℕ} {S : Tangle n m} (T : TangleTrace S) :
    Finset (Finset (TangleDart n m)) :=
  T.strandDartComponents.filter fun C =>
    (T.endpoints C).card = 0 ∧ resolvedTangleComponent T C = true

/-- The traversal a tangle component is reported from, as its `positive` bit. -/
def repPositive {n m : ℕ} {S : Tangle n m} (_T : TangleTrace S)
    (C : Finset (TangleDart n m)) : Bool :=
  match (allTangleDarts n m).find? (fun d => decide (d ∈ C)) with
  | some (Sum.inl v) => !S.incoming (Sum.inl v)
  | _ => true

/-- Free circles of a tangle trace whose sense is `positive`, source circles included. -/
def tangleFreeCircleSenseCount {n m : ℕ} {S : Tangle n m} (T : TangleTrace S)
    (positive : Bool) : ℕ :=
  ((tangleFreeCircleComponents T).filter fun C =>
      (T.senseOfComponent C (repPositive T C)).toOption = some positive).card
    + (List.finRange S.freeCircles).countP fun i =>
        (S.circles.get i).sense.toOption == some positive

/-- Free circles of a tangle trace that report at least one collision joint, source circles
included. -/
def tangleFreeCircleCollisionCount {n m : ℕ} {S : Tangle n m} (T : TangleTrace S) : ℕ :=
  ((tangleFreeCircleComponents T).filter fun C =>
      0 < (T.senseOfComponent C (repPositive T C)).collisionCount).card
    + (List.finRange S.freeCircles).countP fun i => 0 < (S.circles.get i).sense.collisionCount

end Neuna.Representations
