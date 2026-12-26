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

Both layers already compute this — `LinkTrace.strandComponentCount` and
`TangleTrace.strandComponentCount`, each a component count plus `freeCircles`. This module names the
common operation so one function serves both, which is what a visitor will want to ask before it
does anything else.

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

/-- A trace that can count its strands. -/
class StrandCount (τ : Type) where
  /-- The number of strand components, free circles included. -/
  count : τ → ℕ

/-- The link instance. -/
instance instStrandCountLink {n : ℕ} {S : TraceSource n} : StrandCount (LinkTrace S) :=
  ⟨LinkTrace.strandComponentCount⟩

/-- The tangle instance. -/
instance instStrandCountTangle {n m : ℕ} {S : Tangle n m} : StrandCount (TangleTrace S) :=
  ⟨TangleTrace.strandComponentCount⟩

/-- The number of strands in a trace: its strand components, each counted once, plus every
dart-free free circle. -/
def strandCount {τ : Type} [StrandCount τ] (T : τ) : ℕ := StrandCount.count T

/-- A trace that can count its collisions. -/
class CollisionCount (τ : Type) where
  /-- The number of collision joints. -/
  count : τ → ℕ

/-- The link instance. -/
instance instCollisionCountLink {n : ℕ} {S : TraceSource n} : CollisionCount (LinkTrace S) :=
  ⟨LinkTrace.collisionCount⟩

/-- The tangle instance. -/
instance instCollisionCountTangle {n m : ℕ} {S : Tangle n m} : CollisionCount (TangleTrace S) :=
  ⟨TangleTrace.collisionCount⟩

/-- The number of collisions in a trace: the joints where the strand's arrows conflict. A colliding
crossing contributes two, since it has two joints. -/
def collisionCount {τ : Type} [CollisionCount τ] (T : τ) : ℕ := CollisionCount.count T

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

/-- The sense of a free circle, reported from its representative dart. This is the traversal sense,
not a geometric orientation; see the module note. -/
def componentSense {n : ℕ} {S : TraceSource n} (T : LinkTrace S)
    (C : Finset (Dart n)) : Sense :=
  match repDart C with
  | some d => T.senseAt d
  | none => .unoriented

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

/-- A trace whose positive free circles can be counted. -/
class PositiveFreeCircles (τ : Type) where
  /-- The number of free circles carrying a positive sense. -/
  count : τ → ℕ

/-- The link instance. -/
instance instPositiveFreeCirclesLink {n : ℕ} {S : TraceSource n} :
    PositiveFreeCircles (LinkTrace S) :=
  ⟨fun T => freeCircleSenseCount T true⟩

/-- The tangle instance. -/
instance instPositiveFreeCirclesTangle {n m : ℕ} {S : Tangle n m} :
    PositiveFreeCircles (TangleTrace S) :=
  ⟨fun T => tangleFreeCircleSenseCount T true⟩

/-- The number of free circles in a trace that carry a positive sense. -/
def positiveFreeCircles {τ : Type} [PositiveFreeCircles τ] (T : τ) : ℕ :=
  PositiveFreeCircles.count T

/-- A trace whose negatively sensed free circles can be counted. -/
class NegativeFreeCircles (τ : Type) where
  /-- The number of free circles carrying a negative sense. -/
  count : τ → ℕ

/-- The link instance. -/
instance instNegativeFreeCirclesLink {n : ℕ} {S : TraceSource n} :
    NegativeFreeCircles (LinkTrace S) :=
  ⟨fun T => freeCircleSenseCount T false⟩

/-- The tangle instance. -/
instance instNegativeFreeCirclesTangle {n m : ℕ} {S : Tangle n m} :
    NegativeFreeCircles (TangleTrace S) :=
  ⟨fun T => tangleFreeCircleSenseCount T false⟩

/-- The number of free circles in a trace that carry a negative sense. -/
def negativeFreeCircles {τ : Type} [NegativeFreeCircles τ] (T : τ) : ℕ :=
  NegativeFreeCircles.count T

/-- A trace whose collided free circles can be counted. -/
class CollidedFreeCircles (τ : Type) where
  /-- The number of free circles reporting at least one collision joint. -/
  count : τ → ℕ

/-- The link instance. -/
instance instCollidedFreeCirclesLink {n : ℕ} {S : TraceSource n} :
    CollidedFreeCircles (LinkTrace S) :=
  ⟨freeCircleCollisionCount⟩

/-- The tangle instance. -/
instance instCollidedFreeCirclesTangle {n m : ℕ} {S : Tangle n m} :
    CollidedFreeCircles (TangleTrace S) :=
  ⟨tangleFreeCircleCollisionCount⟩

/-- The number of free circles in a trace that report at least one collision joint. -/
def collidedFreeCircles {τ : Type} [CollidedFreeCircles τ] (T : τ) : ℕ :=
  CollidedFreeCircles.count T

end Neuna.Representations
