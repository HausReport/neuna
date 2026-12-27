/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Clean.Circle

public import Neuna.Clean.OrientedDiagram
public import Neuna.CombinatorialMaps.RotationMap
public import Neuna.Representations.Sense
public import Neuna.Representations.Trace.Core

/-!
# Link traces on original darts

A trace is relative to immutable original four-port data and its compatible
incoming assignment. That data is an `OrientedDiagram`, wrapped by `TraceSource` so the trace layer
can say "source" where it means "the diagram as given". The wrapper adds nothing to it.
At each original vertex it retains either the opposite
pairing or one of the two adjacent pairings. No original darts are deleted.
A collision is an unordered smoothing joint with equal inherited arrows;
it is never silently cancelled. Free circles have stable
indices and optional labels/reference directions, separate from dart cycles.
No geometric nesting or link-equivalence relation is supplied by this model.
-/

@[expose] public section
namespace Neuna.Representations

open Neuna.Clean
open Neuna.CombinatorialMaps

/-- A free circle's label and sense.

This is `Neuna.Clean.Circle`: the same record the code layer reads and writes, so a free circle and
a written circle are one type rather than two that must be kept in step. The label is optional
because the free-circle index is the circle's identity; the sense is a `Sense` rather than an
optional bool so that "no sense was supplied" and "an orientation was supplied and the arrows
conflict at `n` joints" stay distinguishable. -/
abbrev FreeCircleDecoration := Neuna.Clean.Circle

/-- The immutable original oriented diagram a trace is taken of.

A wrapper, not a copy: it names the diagram's role — the link as given, before any crossing is
smoothed — and holds nothing of its own. The wiring and its four-port incidence, the inherited
arrows, the crossing conventions and the decorated free circles are all `OrientedDiagram`'s, so a
source and the diagram behind it cannot drift apart, and the two bridges below lose nothing.

The accessors below abbreviate the diagram's own fields rather than re-declaring them: they only
shorten the names the trace layer reads, and they cannot hold a value the diagram does not. -/
structure TraceSource (n : ℕ) where
  /-- The diagram this trace is taken of: the original link, with no crossing smoothed. Everything
  the source knows is this field. -/
  diagram : OrientedDiagram n

namespace TraceSource
variable {n : ℕ}

/-- The original edge wiring and cyclic four-port incidence, read from the diagram. -/
abbrev map (S : TraceSource n) : Map4 n := S.diagram.toMap4

/-- Whether each original dart points into its incident vertex, read from the diagram. -/
abbrev incoming (S : TraceSource n) : Dart n → Bool := S.diagram.incoming

/-- The original assignment is consistent across edges and opposite ports, because the diagram's
is. -/
abbrev consistent (S : TraceSource n) : IsOrientation S.diagram.toMap4 S.diagram.incoming :=
  S.diagram.consistent

/-- The crossing-free circles without darts, in order, read from the diagram. Their count is the
list's length. -/
abbrev circles (S : TraceSource n) : List FreeCircleDecoration := S.diagram.circles

/-- The source as the diagram it wraps: the original link, with no smoothing applied. Not a rebuilt
record, so no crossing-free circle loses its sense on the way out. -/
abbrev toOrientedDiagram (S : TraceSource n) : OrientedDiagram n := S.diagram

/-- The number of free circles: the length of the circle list. -/
def freeCircles (S : TraceSource n) : ℕ := Neuna.Clean.Circle.count S.circles

/-- Inherited collision-word occurrences on original dart-free circles. No smoothing joint
contributes here; this count is constant throughout a trace tree. -/
def inheritedCollisionCount (S : TraceSource n) : Nat :=
  Neuna.Clean.Circle.collisionSum S.circles

/-- Take a diagram as the source of a trace. No data moves and none is invented, so a decorated free
circle keeps its sense and its label here. -/
def ofOrientedDiagram (D : OrientedDiagram n) : TraceSource n := ⟨D⟩

/-- A source read back as its own diagram: literally the diagram it was taken from, circles and all,
which is why this is `rfl`. -/
theorem toOrientedDiagram_ofOrientedDiagram (D : OrientedDiagram n) :
    (ofOrientedDiagram D).toOrientedDiagram = D := rfl

/-- The other round trip: a source is its diagram wrapped, so wrapping loses nothing either. -/
theorem ofOrientedDiagram_toOrientedDiagram (S : TraceSource n) :
    ofOrientedDiagram S.toOrientedDiagram = S := rfl

end TraceSource

/--
A partial trace state over fixed original data. None means an unsmoothed crossing.

The name says which layer this trace belongs to: `TangleTrace` is the tangle-layer trace and
this is the link-layer one, over a `TraceSource` that both layers build. `root` is the link
itself -- no crossing smoothed -- so a link is a `LinkTrace` and every `LinkTrace` has one
underneath.
-/
structure LinkTrace {n : ℕ} (source : TraceSource n) where
  /-- Local choices on original vertices; the original source remains fixed. -/
  choice : Fin n → Option TraceSmoothing

namespace LinkTrace
variable {n : ℕ} {S : TraceSource n}

/-- The original oriented universe as the trace with no smoothed vertices. -/
def root (source : TraceSource n) : LinkTrace source := ⟨fun _ => none⟩

/-- Local dart pairing retains original vertex associations and dart identities.
The work is the shared core's; this layer only supplies the choice. -/
abbrev localPairing (T : LinkTrace S) (d : Dart n) : Dart n := TraceCore.pairing T.choice d

/-- Every local pairing stays at its original vertex. -/
@[simp] theorem localPairing_fst (T : LinkTrace S) (d : Dart n) :
    (T.localPairing d).1 = d.1 := TraceCore.pairing_fst T.choice d

/-- Local pairings are involutions for partial as well as complete states. -/
theorem localPairing_involutive (T : LinkTrace S) : Function.Involutive T.localPairing :=
  TraceCore.pairing_involutive T.choice

/-- No local pairing identifies a dart with itself. -/
theorem localPairing_no_fixed (T : LinkTrace S) (d : Dart n) : T.localPairing d ≠ d :=
  TraceCore.pairing_no_fixed T.choice d

/-- The permutation pairing local strand incidences, without deleting original crossings. -/
def localPerm (T : LinkTrace S) : Equiv.Perm (Dart n) where
  toFun := T.localPairing
  invFun := T.localPairing
  left_inv := T.localPairing_involutive
  right_inv := T.localPairing_involutive

/-- Directed traversal on original darts, even when no unsmoothed crossing remains. -/
def traversal (T : LinkTrace S) : Equiv.Perm (Dart n) := S.map.edge.trans T.localPerm

/-- A complete trace has an adjacent choice at every original crossing. -/
abbrev Complete (T : LinkTrace S) : Prop := TraceCore.Complete T.choice

/-- No crossing of the retained source has been smoothed: the state a link diagram occupies. -/
abbrev IsDiagram (T : LinkTrace S) : Prop := TraceCore.IsDiagram T.choice

/-- Every link trace starts as its diagram. -/
@[simp] theorem isDiagram_root (source : TraceSource n) : (root source).IsDiagram :=
  fun _ => rfl

/-- A link trace that is a diagram is the root: one inhabitant per source. -/
theorem eq_root_of_isDiagram (T : LinkTrace S) (h : T.IsDiagram) : T = root S := by
  cases T with
  | mk c => exact congrArg LinkTrace.mk (funext h)

/-- Diagrams over a fixed source are unique. -/
theorem diagram_unique (source : TraceSource n) (T : { T : LinkTrace source // T.IsDiagram }) :
    T = ⟨root source, isDiagram_root source⟩ := by
  obtain ⟨T, hT⟩ := T
  exact Subtype.ext (eq_root_of_isDiagram T hT)

/-- A diagram keeps the source's opposite-port pairing at every dart. -/
theorem localPairing_of_isDiagram (T : LinkTrace S) (h : T.IsDiagram) (d : Dart n) :
    T.localPairing d = opposite d := TraceCore.pairing_of_isDiagram T.choice h d

/-- Apply one smoothing to an unsmoothed original crossing.
The precondition prevents silent overwriting of existing joints. -/
def smooth (T : LinkTrace S) (v : Fin n) (s : TraceSmoothing)
    (_h : T.choice v = none) : LinkTrace S :=
  ⟨Function.update T.choice v (some s)⟩

/-- Smoothing leaves every other original vertex's choice unchanged. -/
@[simp] theorem smooth_choice_of_ne (T : LinkTrace S) (v : Fin n) (s : TraceSmoothing)
    (h : T.choice v = none) (w : Fin n) (hw : w ≠ v) :
    (T.smooth v s h).choice w = T.choice w := Function.update_of_ne hw _ _

/-- The selected crossing now carries exactly the requested local smoothing. -/
@[simp] theorem smooth_choice_self (T : LinkTrace S) (v : Fin n) (s : TraceSmoothing)
    (h : T.choice v = none) : (T.smooth v s h).choice v = some s := by
  simp [smooth]

/-- An existing local strand pairing is unchanged at other original vertices. -/
theorem smooth_localPairing_of_ne (T : LinkTrace S) (v : Fin n) (s : TraceSmoothing)
    (h : T.choice v = none) (d : Dart n) (hd : d.1 ≠ v) :
    (T.smooth v s h).localPairing d = T.localPairing d :=
  TraceCore.smooth_pairing_of_ne T.choice v s d hd

/-- A collision marks an actual adjacent joint whose inherited arrows agree. -/
abbrev CollisionAt (T : LinkTrace S) (d : Dart n) : Prop :=
  TraceCore.CollisionAt T.choice S.incoming d

/-- Collision-at-dart is decidable from the retained original data. -/
instance (T : LinkTrace S) (d : Dart n) : Decidable (T.CollisionAt d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Original dart incidences touching collision joints. -/
abbrev collisionDarts (T : LinkTrace S) : Finset (Dart n) :=
  TraceCore.collisionDarts T.choice S.incoming

/-- Unordered collision joints, counted once despite their two dart incidences. -/
abbrev collisionJoints (T : LinkTrace S) : Finset (Finset (Dart n)) :=
  TraceCore.collisionJoints T.choice S.incoming

/-- Total number of retained collision joints, not a quotient by collision cancellation. -/
abbrev collisionCount (T : LinkTrace S) : ℕ := TraceCore.collisionCount T.choice S.incoming

/-- Collision occurrences inherited on original dart-free circles, independent of smoothing. -/
abbrev inheritedCollisionCount (_T : LinkTrace S) : Nat := S.inheritedCollisionCount

/-- Generated collision joints plus inherited occurrences on original circles. -/
def totalCollisionCount (T : LinkTrace S) : Nat :=
  T.collisionCount + T.inheritedCollisionCount

/-- The combined count retains the generated and inherited contributions separately. -/
theorem total_collision_count_eq (T : LinkTrace S) :
    T.totalCollisionCount = T.collisionCount + T.inheritedCollisionCount := rfl

/-- A diagram carries no collision joints. -/
@[simp] theorem collisionCount_eq_zero_of_isDiagram (T : LinkTrace S) (h : T.IsDiagram) :
    T.collisionCount = 0 := TraceCore.collisionCount_eq_zero_of_isDiagram T.choice S.incoming h

/-- R2 at the link layer. A complete state is collision-free at exactly one leaf of the
smoothing tree, the one that smooths every crossing compatibly, so the bracket's "take the
unique collision-free leaf" has a single candidate whatever the link. -/
theorem collisionFree_iff_eq_compatibleState (T : LinkTrace S) (h : T.Complete) :
    (∀ d, ¬ T.CollisionAt d) ↔
      T.choice = TraceCore.compatibleState (fun d => S.incoming d) :=
  TraceCore.collisionFree_iff_eq_compatibleState T.choice S.incoming
    (fun v p => by simpa [opposite] using S.consistent.2 (v, p)) h

/-- The same statement at the level the book counts with: the collision count vanishes at
exactly one leaf. -/
theorem collisionCount_eq_zero_iff_eq_compatibleState (T : LinkTrace S) (h : T.Complete) :
    T.collisionCount = 0 ↔ T.choice = TraceCore.compatibleState (fun d => S.incoming d) := by
  rw [TraceCore.collisionCount_eq_zero_iff, TraceCore.collisionDarts_eq_empty_iff]
  exact collisionFree_iff_eq_compatibleState T h

/-- A smoothing at a previously unsmoothed crossing preserves every earlier collision joint. -/
theorem collisionJoints_subset_smooth (T : LinkTrace S) (v : Fin n)
    (s : TraceSmoothing) (h : T.choice v = none) :
    T.collisionJoints ⊆ (T.smooth v s h).collisionJoints :=
  TraceCore.collisionJoints_subset_smooth T.choice S.incoming v s h

/-- The inherited arrow law along original edges is preserved by every trace state. -/
theorem incoming_edge (_T : LinkTrace S) (d : Dart n) :
    S.incoming (S.map.edge d) = !S.incoming d := S.consistent.1 d

/-- One step along a strand: cross the joint, then the original edge. -/
def strandStep (T : LinkTrace S) (d : Dart n) : Dart n := S.map.edge (T.localPairing d)

/-- Whether the two darts of a visit point the same way: the arrows agree exactly when the joint is
a collision. -/
def visitCollides (T : LinkTrace S) (d : Dart n) : Bool :=
  S.incoming d == S.incoming (T.localPairing d)

/-- The hole this trace makes at one visit, if the visit collides.

A visit is the joint `{d, localPairing d}`. Both darts pointing into the crossing gives a black
hole, both pointing away a white hole, and arrows that disagree are no hole at all. -/
abbrev visitHole (T : LinkTrace S) (d : Dart n) : Option Hole :=
  TraceCore.collisionHole T.choice S.incoming d

/-- The visit at `d` is black exactly when it is a black hole. -/
theorem visitHole_eq_black_iff (T : LinkTrace S) (d : Dart n) :
    T.visitHole d = some .black ↔ T.CollisionAt d ∧ S.incoming d = true :=
  TraceCore.collisionHole_eq_black_iff T.choice S.incoming d

/-- The visit at `d` is white exactly when it is a white hole. -/
theorem visitHole_eq_white_iff (T : LinkTrace S) (d : Dart n) :
    T.visitHole d = some .white ↔ T.CollisionAt d ∧ S.incoming d = false :=
  TraceCore.collisionHole_eq_white_iff T.choice S.incoming d

/-- The visits of the strand through `start`, in walk order, one dart per joint.

The walk stops when the next visit is `start`'s own joint, because a joint is what a strand visits:
`localPairing` sends a dart to its partner, so the two darts of a joint are one visit. The walk is a
computation, not a choice of direction: `strandStep` is a bijection (`localPairing` and `map.edge`
are involutions), so it always terminates and never misses a visit. It never consults an arrow,
which is why a collided strand is walked exactly like a directed one. -/
def visitDarts (T : LinkTrace S) (start : Dart n) : ℕ → Dart n → List (Dart n)
  | 0, _ => []
  | fuel + 1, d =>
    let next := T.strandStep d
    if next = start ∨ next = T.localPairing start then [d]
    else d :: T.visitDarts start fuel next

/-- The visits of the strand through `start`. A strand visits at most `4 * n` joints. -/
def strandVisits (T : LinkTrace S) (start : Dart n) : List (Dart n) :=
  T.visitDarts start (4 * n) start

/-- The collisions of the strand through `start` in traversal order: the word the strand carries.

This is the ordered record a sense keeps: `visitHole` says whether a visit contributes, and the
walk says in which order the contributions come. -/
def visitWord (T : LinkTrace S) (start : Dart n) : HoleWord :=
  (T.strandVisits start).filterMap (T.visitHole)

/-- Forgetting all smoothing choices restores the retained original oriented universe. -/
def originalSource (_T : LinkTrace S) : TraceSource n := S

/-- Forgetting the smoothing of a diagram returns the retained source. -/
theorem originalSource_root (source : TraceSource n) : (root source).originalSource = source := rfl

/-- The root retains the existing opposite-port traversal exactly. -/
theorem root_traversal (source : TraceSource n) :
    (root source).traversal = pathPerm source.map := rfl

/-- Smoothings at distinct original crossings commute as decorated states over one source. -/
theorem smooth_commute (T : LinkTrace S) (v w : Fin n) (s t : TraceSmoothing)
    (hv : T.choice v = none) (hw : T.choice w = none) (hne : v ≠ w) :
    (T.smooth v s hv).smooth w t (by simpa [smooth, hne.symm] using hw) =
      (T.smooth w t hw).smooth v s (by simpa [smooth, hne] using hv) := by
  change (⟨TraceCore.smooth (TraceCore.smooth T.choice v s) w t⟩ : LinkTrace S) =
    ⟨TraceCore.smooth (TraceCore.smooth T.choice w t) v s⟩
  exact congrArg LinkTrace.mk (TraceCore.smooth_commute T.choice v w s t hne)

end LinkTrace


namespace LinkTrace
variable {n : ℕ} {S : TraceSource n}

/-- A smoothed trace uses the existing adjacent pairings on its original darts. -/
theorem localPairing_of_smoothed (T : LinkTrace S) (v : Fin n) (p : ZMod 4)
    (s : TraceSmoothing) (h : T.choice v = some s) :
    T.localPairing (v, p) = (v, s.port p) := by
  cases s <;> simp [localPairing, TraceCore.pairing, h, TraceSmoothing.port, adjacentA, adjacentB]

/-- The original orientation proof supplies the hypothesis of the local collision law. -/
theorem local_collision_count (v : Fin n) (s : TraceSmoothing) :
    (s.collisionPorts (fun p => S.incoming (v, p))).card =
      if s = TraceSmoothing.compatibleChoice (fun p => S.incoming (v, p)) then 0 else 2 :=
  s.collisionPorts_card _ (fun p => S.consistent.2 (v, p))

end LinkTrace
/-- The decoration records a direction for its free circle. -/
def FreeCircleDecoration.IsDirected (d : FreeCircleDecoration) : Prop := d.sense.IsDirected

/-- A decorated circle's direction is decidable from its recorded sense. -/
instance (d : FreeCircleDecoration) : Decidable d.IsDirected :=
  inferInstanceAs (Decidable d.sense.IsDirected)

/-- An undecorated free circle is not directed. -/
theorem freeCircleDecoration_default_not_directed :
    ¬ FreeCircleDecoration.IsDirected {} := by
  simp [FreeCircleDecoration.IsDirected, Sense.IsDirected]

end Neuna.Representations
