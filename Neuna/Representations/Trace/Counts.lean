/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.LinkComponents
public import Neuna.Representations.Tangle.Components

/-!
# Counting a trace: strands, collisions and free circles

A trace is a crossing structure with a pairing at each crossing, so its strands are the components
of the resulting one-manifold: the orbits of "pair the ports, then cross the edge". A strand is
counted once, and a dart-free circle is counted once, because it is a strand with nothing on it.

Both layers already compute the strand and collision counts — `LinkTrace.strandComponentCount` and
`TangleTrace.strandComponentCount`, each a component count plus `freeCircles`, and the same for
collisions. This module adds the one observation they do not compute: the partition of the free
circles by the sense they report. `Neuna.FRED.Observations` records all of it, once per node.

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

So `positiveFreeCircles`, `negativeFreeCircles` and `collidedFreeCircles` do depend on the trace:
they partition the free circles of the state, and different nodes of one tree generally answer
differently.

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
invariant, and they do not check that the trace's smoothing history is admissible. A collision count
is a property of the *state*, not of the diagram: the root has none, because no crossing is smoothed
yet.
-/

set_option linter.missingDocs true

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

/-- A component's representative dart: the first of its darts in the fixed order. -/
def repDart {n : ℕ} (C : Finset (Dart n)) : Option (Dart n) :=
  (allDarts n).find? fun d => decide (d ∈ C)

/-- One step along a strand: cross the joint, then the original edge. -/
def strandStep {n : ℕ} {S : TraceSource n} (T : LinkTrace S) (d : Dart n) : Dart n :=
  S.map.edge (T.localPairing d)

/-- The visits of the strand through `start`, in walk order, one dart per joint.

The walk stops when the next visit is `start`'s own joint, because a joint is what a strand visits:
`localPairing` sends a dart to its partner, so the two darts of a joint are one visit. The walk is a
computation, not a choice of direction: `strandStep` is a bijection (`localPairing` and `map.edge`
are involutions), so it always terminates and never misses a visit. It never consults an arrow,
which is why a collided strand is walked exactly like a directed one. -/
def visitDarts {n : ℕ} {S : TraceSource n} (T : LinkTrace S) (start : Dart n) :
    ℕ → Dart n → List (Dart n)
  | 0, _ => []
  | fuel + 1, d =>
    let next := strandStep T d
    if next = start ∨ next = T.localPairing start then [d]
    else d :: visitDarts T start fuel next

/-- The visits of the strand through `start`. A strand visits at most `4 * n` joints. -/
def strandVisits {n : ℕ} {S : TraceSource n} (T : LinkTrace S) (start : Dart n) :
    List (Dart n) :=
  visitDarts T start (4 * n) start

/-- Whether the two darts of a visit point the same way. Then the strand's arrows conflict there:
both into the joint is a black hole, both away from it a white hole. -/
def visitCollides {n : ℕ} {S : TraceSource n} (T : LinkTrace S) (d : Dart n) : Bool :=
  S.incoming d == S.incoming (T.localPairing d)

/-- Whether a dart sits on the overpass. Over and under are not stored on a source, they are the
port parity: ports `0` and `2` are over, `1` and `3` under. -/
def visitOver {n : ℕ} (d : Dart n) : Bool := d.2 == 0 || d.2 == 2

/-- The crossing's sign, the writhe convention: stand on the overpass looking along its arrow, and
the understrand running to your left is `1`, to your right `-1`.

Over and under are port parity and each passage carries opposite arrows at its two ports, so the two
strands point the same way round exactly when the arrows at ports `0` and `1` agree, and that is the
negative sign. This is `Neuna.Representations.crossingSign` with the source's own arrows in place of
an oriented diagram's; the two agree wherever both are defined. -/
def traceCrossingSign {n : ℕ} {S : TraceSource n} (_T : LinkTrace S) (v : Fin n) : Int :=
  let q : ZMod 4 := if S.incoming (v, 0) then 0 else 2
  if S.incoming (v, q + 1) then -1 else 1

/-- The signed contribution of one visit to the circle it belongs to.

A visit joins two adjacent ports, one over and one under, so the circle turns from one strand of the
crossing onto the other and the sign of that turn is the crossing's sign. Taking the joint from its
underport to its overport sees the same crossing from the other strand, so it takes the opposite
sign. A passage joins opposite ports instead: nothing is turned, and a strand that has not been
smoothed there is not a circle, so a passage contributes nothing. -/
def visitSign {n : ℕ} {S : TraceSource n} (T : LinkTrace S) (d : Dart n) : Int :=
  let p := (T.localPairing d).2
  if p = d.2 + 2 then 0
  else if visitOver d then traceCrossingSign T d.1 else -traceCrossingSign T d.1

/-- The sense of the strand through `start`, walking from an arrival.

`start` must be a dart the source's arrows point into, so that each visit is entered on its arrival
dart; the arrivals of one strand are exactly one of the walk's two halves, so this fixes the
direction without any dart standing for the whole circle.

* any visit whose two darts point the same way is a collision, so the count is reported instead;
* otherwise every visit runs from its arrival into its departure, and the sense is the net crossing
  sign of its visits, with `directed true` for `1` and `false` for `-1`. A strand whose visits
  carry both signs nets no sign and is reported `unoriented` rather than guessed. -/
def strandSense {n : ℕ} {S : TraceSource n} (T : LinkTrace S) (start : Dart n) : Sense :=
  let vs := strandVisits T start
  let collisions := vs.countP (visitCollides T)
  if collisions = 0 then
    let sign := (vs.map (visitSign T)).sum
    if sign = 0 then .unoriented else .directed (0 < sign)
  else .collided collisions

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
