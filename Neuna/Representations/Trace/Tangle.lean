/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle.Basic
public import Neuna.Representations.Trace.Core

/-!
# Persistent tangle traces

Choices live on original interior crossings only. Local continuation is partial:
it has no value at a boundary dart. The optional next step first follows an
original edge and then continues through a local joint. It therefore stops on
arrival at a boundary, rather than closing an open strand into a permutation
orbit. A separate boundary-fixing permutation is available for component search;
its fixed boundary darts are an algorithmic device, not boundary strand edges.

Collisions are unordered pairs of original interior darts. Their type excludes
boundary darts. Source orientation, over data and free circles stay fixed
in the trace's source parameter, including at conflicting smoothing joints.
-/

@[expose] public section
namespace Neuna.Representations
open Neuna.CombinatorialMaps

/-- A partial smoothing state over one retained decorated source tangle, together with the over
assignment it is read under.

The assignment is part of the trace and not of the source, because a `Tangle` stores no over/under
data: the same disk with the same arrows is two different diagrams read under the two assignments.
It is what decides which of the two joints at a crossing is `A` (`TraceSmoothing.a`), so a trace
that did not carry it could not name its own states. -/
structure TangleTrace {n m : ℕ} (source : Tangle n m) where
  /-- None retains an original crossing; some selects an adjacent interior pairing. -/
  choice : Fin n → Option TraceSmoothing
  /-- Which passage is over at each crossing: `true` puts the overpass on ports `0` and `2`.
  Not named `over`: that is a parser keyword once this module's imports are in scope. -/
  overChoice : Fin n → Bool

/-- A dart lies on the over passage of its crossing when its port has the parity the crossing's
over bit selects. Ports 0 and 2 are over when the bit is set, 1 and 3 otherwise. -/
def IsOverDart (overChoice : Fin n → Bool) (d : Dart n) : Bool :=
  IsOverPort (overChoice d.1) d.2

/-- Both smoothings pair an even port with an odd one. -/
theorem over_flip_A : ∀ (ov : Bool) (p : ZMod 4),
    IsOverPort ov (1 - p) = !IsOverPort ov p := by decide

/-- Both smoothings pair an even port with an odd one. -/
theorem over_flip_B : ∀ (ov : Bool) (p : ZMod 4),
    IsOverPort ov (3 - p) = !IsOverPort ov p := by decide

namespace TangleTrace
variable {n m : ℕ} {S : Tangle n m}

/-- The original diagram, with no smoothed interior crossing.

The over assignment defaults to the importer's convention, which is the one a code read off the page
implies; a fixture with the other assignment says so by passing its own. -/
def root (S : Tangle n m) (overChoice : Fin n → Bool := Tangle.importedOverChoice) :
    TangleTrace S :=
  ⟨fun _ => none, overChoice⟩

/-- Interior strand pairing, the same operation the link layer uses, stated on the
interior darts of a decorated disk. The work is the shared core's. -/
abbrev localPairing (T : TangleTrace S) (d : Dart n) : Dart n := TraceCore.pairing T.choice d

/-- A local strand joint stays at the original interior crossing. -/
@[simp] theorem localPairing_fst (T : TangleTrace S) (d : Dart n) :
    (T.localPairing d).1 = d.1 := TraceCore.pairing_fst T.choice d

/-- Interior pairings are involutions even when their inherited arrows conflict. -/
theorem localPairing_involutive (T : TangleTrace S) :
    Function.Involutive T.localPairing := TraceCore.pairing_involutive T.choice

/-- A joint never pairs an original interior dart with itself. -/
theorem localPairing_no_fixed (T : TangleTrace S) (d : Dart n) :
    T.localPairing d ≠ d := TraceCore.pairing_no_fixed T.choice d

/-- Local continuation is undefined at every boundary incidence. -/
def dartPairing (T : TangleTrace S) : TangleDart n m → Option (TangleDart n m)
  | .inl d => some (.inl (T.localPairing d))
  | .inr _ => none

/-- Boundary darts have no opposite port and no smoothing joint. -/
@[simp] theorem dart_pairing_boundary (T : TangleTrace S) (b : Fin (2 * m)) :
    T.dartPairing (.inr b) = none := rfl

/-- At an interior incidence, continuation retains the original crossing label. -/
@[simp] theorem dart_pairing_interior (T : TangleTrace S) (d : Dart n) :
    T.dartPairing (.inl d) = some (.inl (T.localPairing d)) := rfl

/-- Local continuation is a partial involution wherever it is defined. -/
theorem dart_pairing_reverse (T : TangleTrace S) {d e : TangleDart n m}
    (h : T.dartPairing d = some e) : T.dartPairing e = some d := by
  cases d with
  | inr b => simp at h
  | inl d =>
    simp only [dartPairing, Option.some.injEq] at h
    subst e
    simp [T.localPairing_involutive d]

/-- One original edge traversal followed by a local continuation, if any. -/
def nextDart (T : TangleTrace S) (d : TangleDart n m) : Option (TangleDart n m) :=
  T.dartPairing (S.edge d)

/-- Traversal stops exactly when that original edge arrives at a boundary vertex. -/
theorem next_dart_eq_none_iff (T : TangleTrace S) (d : TangleDart n m) :
    T.nextDart d = none ↔ ∃ b : Fin (2 * m), S.edge d = .inr b := by
  cases h : S.edge d <;> simp [nextDart, dartPairing, h]

/-- No continuation is manufactured after arrival at a named boundary endpoint. -/
theorem next_dart_arrives_boundary (T : TangleTrace S) (d : TangleDart n m)
    (b : Fin (2 * m)) (h : S.edge d = .inr b) : T.nextDart d = none := by
  simp [nextDart, h]

/-- A fuel-limited walk with an explicit boundary-termination flag.
Exhausted fuel is not a proof that a walk is closed or that traversal has finished. -/
structure WalkPrefix (n m : ℕ) where
  /-- Original dart incidences, retaining both ends of each traversed edge. -/
  darts : List (TangleDart n m)
  /-- True only when the algorithm actually reaches a boundary endpoint. -/
  endedAtBoundary : Bool

/-- Examine at most fuel edges, stopping immediately upon boundary arrival.
Closed walks need not stop before fuel is exhausted; component search is separate. -/
def walkPrefix (T : TangleTrace S) : ℕ → TangleDart n m → WalkPrefix n m
  | 0, d => ⟨[d], false⟩
  | k + 1, d =>
    match T.nextDart d with
    | none => ⟨[d, S.edge d], true⟩
    | some e =>
      let tail := T.walkPrefix k e
      ⟨d :: S.edge d :: tail.darts, tail.endedAtBoundary⟩

/-- A positive-fuel walk ending its first edge at the boundary reports that endpoint. -/
theorem walk_prefix_arrives_boundary (T : TangleTrace S) (k : ℕ) (d : TangleDart n m)
    (b : Fin (2 * m)) (h : S.edge d = .inr b) :
    T.walkPrefix (k + 1) d = ⟨[d, .inr b], true⟩ := by
  simp [walkPrefix, T.next_dart_arrives_boundary d b h, h]

/-- A complete state has smoothed every original interior crossing. -/
abbrev Complete (T : TangleTrace S) : Prop := TraceCore.Complete T.choice

/-- No interior crossing of the decorated source has been smoothed: the state a tangle diagram
occupies. -/
abbrev IsDiagram (T : TangleTrace S) : Prop := TraceCore.IsDiagram T.choice

/-- Every tangle trace starts as its diagram. -/
@[simp] theorem isDiagram_root (S : Tangle n m)
    (overChoice : Fin n → Bool := Tangle.importedOverChoice) :
    (root S overChoice).IsDiagram := fun _ => rfl

/-- A tangle trace that is a diagram is the root read under its own over assignment.

The assignment is carried through the statement: two traces with the same choices and different over
bits are different diagrams, so a uniqueness claim that dropped it would be false. -/
theorem eq_root_of_isDiagram (T : TangleTrace S) (h : T.IsDiagram) :
    T = root S T.overChoice := by
  cases T with
  | mk c ov => exact congrArg₂ TangleTrace.mk (funext h) rfl

/-- Diagrams over a fixed decorated source and over assignment are unique. -/
theorem diagram_unique (T T' : TangleTrace S) (h : T.IsDiagram) (h' : T'.IsDiagram)
    (hov : T.overChoice = T'.overChoice) : T = T' := by
  rw [eq_root_of_isDiagram T h, eq_root_of_isDiagram T' h', hov]

/-- A diagram pairs opposite ports at every interior crossing. -/
theorem localPairing_of_isDiagram (T : TangleTrace S) (h : T.IsDiagram) (d : Dart n) :
    T.localPairing d = opposite d := TraceCore.pairing_of_isDiagram T.choice h d

/-- Apply one smoothing to an unsmoothed interior crossing, retaining its source. -/
def smooth (T : TangleTrace S) (v : Fin n) (s : TraceSmoothing)
    (_h : T.choice v = none) : TangleTrace S := ⟨TraceCore.smooth T.choice v s, T.overChoice⟩

/-- The selected interior crossing receives exactly the requested pairing. -/
@[simp] theorem smooth_choice_self (T : TangleTrace S) (v : Fin n) (s : TraceSmoothing)
    (h : T.choice v = none) : (T.smooth v s h).choice v = some s :=
  TraceCore.smooth_choice_self T.choice v s

/-- Choices at other original interior crossings remain unchanged. -/
@[simp] theorem smooth_choice_of_ne (T : TangleTrace S) (v : Fin n) (s : TraceSmoothing)
    (h : T.choice v = none) (w : Fin n) (hw : w ≠ v) :
    (T.smooth v s h).choice w = T.choice w := TraceCore.smooth_choice_of_ne T.choice v s w hw

/-- Local pairings at other crossings survive smoothing verbatim. -/
theorem smooth_localPairing_of_ne (T : TangleTrace S) (v : Fin n) (s : TraceSmoothing)
    (h : T.choice v = none) (d : Dart n) (hd : d.1 ≠ v) :
    (T.smooth v s h).localPairing d = T.localPairing d :=
  TraceCore.smooth_pairing_of_ne T.choice v s d hd

/-- Smoothing at distinct original crossings commutes as decorated states. -/
theorem smooth_commute (T : TangleTrace S) (v w : Fin n) (s t : TraceSmoothing)
    (hv : T.choice v = none) (hw : T.choice w = none) (hne : v ≠ w) :
    (T.smooth v s hv).smooth w t (by simpa [smooth, hne.symm] using hw) =
      (T.smooth w t hw).smooth v s (by simpa [smooth, hne] using hv) := by
  change (⟨TraceCore.smooth (TraceCore.smooth T.choice v s) w t, T.overChoice⟩ :
      TangleTrace S) =
    ⟨TraceCore.smooth (TraceCore.smooth T.choice w t) v s, T.overChoice⟩
  exact congrArg₂ TangleTrace.mk (TraceCore.smooth_commute T.choice v w s t hne) rfl

/-- A conflicting adjacent joint has equal inherited arrows at its original ports.
The tangle layer passes the inherited arrow restricted to interior ports. -/
abbrev CollisionAt (T : TangleTrace S) (d : Dart n) : Prop :=
  TraceCore.CollisionAt T.choice (fun d => S.incoming (.inl d)) d

/-- Conflict detection is decidable directly from source arrows and state choices. -/
instance (T : TangleTrace S) (d : Dart n) : Decidable (T.CollisionAt d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A collision whose two darts both point toward the joint: a black hole, which the book
also calls an incoming collision. -/
def BlackHole (T : TangleTrace S) (d : Dart n) : Prop :=
  T.CollisionAt d ∧ S.incoming (.inl d) = true

/-- A collision whose two darts both point away from the joint: a white hole, the book's
outgoing collision. -/
def WhiteHole (T : TangleTrace S) (d : Dart n) : Prop :=
  T.CollisionAt d ∧ S.incoming (.inl d) = false

/-- Hole colour is decidable from the source arrows and state choices. -/
instance (T : TangleTrace S) (d : Dart n) : Decidable (T.BlackHole d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Hole colour is decidable from the source arrows and state choices. -/
instance (T : TangleTrace S) (d : Dart n) : Decidable (T.WhiteHole d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Every collision is a black hole or a white hole, and never both. -/
theorem black_hole_or_white_hole (T : TangleTrace S) (d : Dart n)
    (h : T.CollisionAt d) : T.BlackHole d ∨ T.WhiteHole d := by
  cases hb : S.incoming (.inl d)
  · exact Or.inr ⟨h, hb⟩
  · exact Or.inl ⟨h, hb⟩

/-- Both darts of a collision share their arrow, so the hole colour is well defined. -/
theorem black_hole_partner (T : TangleTrace S) (d : Dart n) (h : T.BlackHole d) :
    S.incoming (.inl (T.localPairing d)) = true := h.1.2.trans h.2

/-- Both darts of a white hole point away from the joint. -/
theorem white_hole_partner (T : TangleTrace S) (d : Dart n) (h : T.WhiteHole d) :
    S.incoming (.inl (T.localPairing d)) = false := h.1.2.trans h.2

/-- The hole this trace makes at one interior visit, if the visit collides.

A visit is the joint `{d, localPairing d}`, and its colour is the direction both darts share: both
into the crossing is a black hole (`●`), both away from it a white hole (`○`). -/
abbrev visitHole (T : TangleTrace S) (d : Dart n) : Option Hole :=
  TraceCore.collisionHole T.choice (fun d => S.incoming (.inl d)) d

/-- The visit at `d` is black exactly when it is a black hole. -/
theorem visitHole_eq_black_iff (T : TangleTrace S) (d : Dart n) :
    T.visitHole d = some .black ↔ T.BlackHole d :=
  TraceCore.collisionHole_eq_black_iff T.choice (fun d => S.incoming (.inl d)) d

/-- The visit at `d` is white exactly when it is a white hole. -/
theorem visitHole_eq_white_iff (T : TangleTrace S) (d : Dart n) :
    T.visitHole d = some .white ↔ T.WhiteHole d :=
  TraceCore.collisionHole_eq_white_iff T.choice (fun d => S.incoming (.inl d)) d

/-- The collisions of a walk in traversal order: the word a strand piece carries. -/
def walkWord (T : TangleTrace S) (ds : List (Dart n)) : HoleWord :=
  TraceCore.collisionWordOf T.choice (fun d => S.incoming (.inl d)) ds

/-- The interior darts of the closed walk from `start`, in traversal order.

The walk crosses a joint and then an edge, and stops when it comes back to the joint it was cut at:
a joint is one visit, so the two darts of a joint are not two steps. A strand that reaches the
boundary is not closed, and the list is then only the prefix walked before the boundary.
-/
def orbitVisits (T : TangleTrace S) (start : Dart n) : ℕ → Dart n → List (Dart n)
  | 0, _ => []
  | fuel + 1, d =>
    match S.edge (.inl (T.localPairing d)) with
    | .inr _ => [d]
    | .inl next =>
      if next = start ∨ next = T.localPairing start then [d]
      else d :: T.orbitVisits start fuel next

/-- The word of the closed strand through `start`, walked from `start`. -/
def orbitWord (T : TangleTrace S) (start : Dart n) : HoleWord :=
  T.walkWord (T.orbitVisits start (4 * n) start)

/-- An adjacent pairing never uses the opposite port. -/
theorem adjacentA_ne_opposite_port : ∀ q : ZMod 4, (1 - q : ZMod 4) ≠ q + 2 := by decide

/-- An adjacent pairing never uses the opposite port. -/
theorem adjacentB_ne_opposite_port : ∀ q : ZMod 4, (3 - q : ZMod 4) ≠ q + 2 := by decide

/-- In a complete state no strand passes straight through a crossing: every visit is a turn.

The strand still visits the crossing, but it leaves by an adjacent port, so the crossing is a
joint rather than a passage. This is why a leaf word lists joints and not over/under
passages. -/
theorem complete_state_turns (T : TangleTrace S) (d : Dart n) (h : T.choice d.1 ≠ none) :
    T.localPairing d ≠ opposite d := by
  obtain ⟨v, p⟩ := d
  unfold localPairing TraceCore.pairing
  cases hc : T.choice v with
  | none => exact absurd hc h
  | some s =>
    intro he
    cases s with
    | adjacentA => exact adjacentA_ne_opposite_port p (congrArg Prod.snd he)
    | adjacentB => exact adjacentB_ne_opposite_port p (congrArg Prod.snd he)

/-- Adjacent-A arithmetic on ports: two ports past `1 - p` is `1 - (p + 2)`. -/
theorem zmod4_one_sub_add_two (p : ZMod 4) : (1 : ZMod 4) - (p + 2) = (1 - p) + 2 := by
  revert p; decide

/-- Adjacent-B arithmetic on ports: two ports past `3 - p` is `3 - (p + 2)`. -/
theorem zmod4_three_sub_add_two (p : ZMod 4) : (3 : ZMod 4) - (p + 2) = (3 - p) + 2 := by
  revert p; decide

/-- A joint always pairs an over dart with an under dart.

The diagram loses the crossing when it is smoothed, but the over/under distinction survives: each
joint has one over end and one under end, so it can be carried down the smoothing tree. -/
theorem joint_flips_over (T : TangleTrace S) (overChoice : Fin n → Bool) (d : Dart n)
    (h : T.choice d.1 ≠ none) :
    IsOverDart overChoice (T.localPairing d) = !IsOverDart overChoice d := by
  obtain ⟨v, p⟩ := d
  cases hc : T.choice v with
  | none => exact absurd hc h
  | some s =>
    cases s with
    | adjacentA =>
      simpa [IsOverDart, localPairing, hc, adjacentA] using over_flip_A (overChoice v) p
    | adjacentB =>
      simpa [IsOverDart, localPairing, hc, adjacentB] using over_flip_B (overChoice v) p

/-- A crossing cannot host a single hole: two ports away from a black hole sits a white one.

A smoothed crossing pairs its four ports, two arrows point in and two point out, and
opposite ports disagree. So a joint that pairs two equal arrows leaves the other two ports
equal too, carrying the other value. -/
theorem white_hole_add_two (T : TangleTrace S) (v : Fin n) (p : ZMod 4)
    (h : T.BlackHole (v, p)) : T.WhiteHole (v, p + 2) := by
  obtain ⟨⟨hc, hpair⟩, hin⟩ := h
  have hp2 : S.incoming (.inl (v, p + 2)) = false := by
    have := S.incoming_opposite (v, p)
    simpa [opposite, hin] using this
  refine ⟨⟨?_, ?_⟩, hp2⟩
  · simpa using hc
  · cases hcv : T.choice v with
    | none => exact absurd hcv hc
    | some s =>
      cases s with
      | adjacentA =>
        have hpair' := hpair
        simp only [TraceCore.pairing, hcv, adjacentA] at hpair'
        have h1 : S.incoming (.inl (v, 1 - p)) = true := hpair'.trans hin
        have h3 : S.incoming (.inl (v, (1 - p) + 2)) = false := by
          have := S.incoming_opposite (v, 1 - p)
          simpa [opposite, h1] using this
        have heq : (1 : ZMod 4) - (p + 2) = (1 - p) + 2 := zmod4_one_sub_add_two p
        simp only [TraceCore.pairing, hcv, adjacentA, heq, hp2]
        exact h3
      | adjacentB =>
        have hpair' := hpair
        simp only [TraceCore.pairing, hcv, adjacentB] at hpair'
        have h1 : S.incoming (.inl (v, 3 - p)) = true := hpair'.trans hin
        have h3 : S.incoming (.inl (v, (3 - p) + 2)) = false := by
          have := S.incoming_opposite (v, 3 - p)
          simpa [opposite, h1] using this
        have heq : (3 : ZMod 4) - (p + 2) = (3 - p) + 2 := zmod4_three_sub_add_two p
        simp only [TraceCore.pairing, hcv, adjacentB, heq, hp2]
        exact h3

/-- A crossing hosts a black hole exactly when it hosts a white hole. -/
theorem black_hole_iff_white_hole (T : TangleTrace S) (v : Fin n) :
    (∃ p : ZMod 4, T.BlackHole (v, p)) ↔ (∃ p : ZMod 4, T.WhiteHole (v, p)) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p + 2, T.white_hole_add_two v p hp⟩
  · rintro ⟨p, hp⟩
    obtain ⟨⟨hc, hpair⟩, hin⟩ := hp
    have hp2 : S.incoming (.inl (v, p + 2)) = true := by
      have := S.incoming_opposite (v, p)
      simpa [opposite, hin] using this
    refine ⟨p + 2, ⟨⟨?_, ?_⟩, hp2⟩⟩
    · simpa using hc
    · cases hcv : T.choice v with
      | none => exact absurd hcv hc
      | some s =>
        cases s with
        | adjacentA =>
          have hpair' := hpair
          simp only [TraceCore.pairing, hcv, adjacentA] at hpair'
          have h1 : S.incoming (.inl (v, 1 - p)) = false := hpair'.trans hin
          have h3 : S.incoming (.inl (v, (1 - p) + 2)) = true := by
            have := S.incoming_opposite (v, 1 - p)
            simpa [opposite, h1] using this
          have heq : (1 : ZMod 4) - (p + 2) = (1 - p) + 2 := zmod4_one_sub_add_two p
          simp only [TraceCore.pairing, hcv, adjacentA, heq, hp2]
          exact h3
        | adjacentB =>
          have hpair' := hpair
          simp only [TraceCore.pairing, hcv, adjacentB] at hpair'
          have h1 : S.incoming (.inl (v, 3 - p)) = false := hpair'.trans hin
          have h3 : S.incoming (.inl (v, (3 - p) + 2)) = true := by
            have := S.incoming_opposite (v, 3 - p)
            simpa [opposite, h1] using this
          have heq : (3 : ZMod 4) - (p + 2) = (3 - p) + 2 := zmod4_three_sub_add_two p
          simp only [TraceCore.pairing, hcv, adjacentB, heq, hp2]
          exact h3

/-- A crossing the trace has not smoothed cannot host a collision. -/
theorem not_collision_at_unsmoothed (T : TangleTrace S) (d : Dart n)
    (h : T.choice d.1 = none) : ¬ T.CollisionAt d := fun hc => hc.1 h

/-- Original interior dart incidences of conflicting joints. -/
def collisionDarts (T : TangleTrace S) : Finset (Dart n) :=
  Finset.univ.filter T.CollisionAt

/-- Unordered original interior joints, each counted once and never cancelled. -/
abbrev collisionJoints (T : TangleTrace S) : Finset (Finset (Dart n)) :=
  TraceCore.collisionJoints T.choice (fun d => S.incoming (.inl d))

/-- Total collision joints, rather than their twice-counted port incidences. -/
abbrev collisionCount (T : TangleTrace S) : ℕ :=
  TraceCore.collisionCount T.choice (fun d => S.incoming (.inl d))

/-- Collision occurrences inherited on the source's original dart-free circles. -/
abbrev inheritedCollisionCount (_T : TangleTrace S) : Nat := S.inheritedCollisionCount

/-- Generated collision joints plus inherited occurrences on original circles. -/
def totalCollisionCount (T : TangleTrace S) : Nat :=
  T.collisionCount + T.inheritedCollisionCount

/-- The combined count retains the generated and inherited contributions separately. -/
theorem total_collision_count_eq (T : TangleTrace S) :
    T.totalCollisionCount = T.collisionCount + T.inheritedCollisionCount := rfl

/-- A diagram carries no collision joints. -/
theorem collisionCount_eq_zero_of_isDiagram (T : TangleTrace S) (h : T.IsDiagram) :
    T.collisionCount = 0 :=
  TraceCore.collisionCount_eq_zero_of_isDiagram T.choice (fun d => S.incoming (.inl d)) h

/-- R2 at the tangle layer, with the inherited arrow restricted to interior ports. -/
theorem collisionFree_iff_eq_compatibleState (T : TangleTrace S) (h : T.Complete) :
    (∀ d, ¬ T.CollisionAt d) ↔
      T.choice = TraceCore.compatibleState (fun d => S.incoming (.inl d)) :=
  TraceCore.collisionFree_iff_eq_compatibleState T.choice (fun d => S.incoming (.inl d))
    (fun v p => by simpa [opposite] using S.incoming_opposite (v, p)) h

/-- The collision count vanishes at exactly one leaf of a complete tangle smoothing tree. -/
theorem collisionCount_eq_zero_iff_eq_compatibleState (T : TangleTrace S) (h : T.Complete) :
    T.collisionCount = 0 ↔ T.choice = TraceCore.compatibleState (fun d => S.incoming (.inl d)) := by
  rw [TraceCore.collisionCount_eq_zero_iff, TraceCore.collisionDarts_eq_empty_iff]
  exact collisionFree_iff_eq_compatibleState T h

/-- Further smoothing preserves all previously introduced collision identities. -/
theorem collision_joints_subset_smooth (T : TangleTrace S) (v : Fin n)
    (s : TraceSmoothing) (h : T.choice v = none) :
    T.collisionJoints ⊆ (T.smooth v s h).collisionJoints :=
  TraceCore.collisionJoints_subset_smooth T.choice (fun d => S.incoming (.inl d)) v s h

/-- The unsmoothed source has no marked collision joint. -/
@[simp] theorem root_collision_count (S : Tangle n m) : (root S).collisionCount = 0 :=
  collisionCount_eq_zero_of_isDiagram _ (isDiagram_root S)

/-- The established local zero-or-two collision law applies without a closed-source map. -/
theorem local_collision_count (v : Fin n) (s : TraceSmoothing) :
    (s.collisionPorts (fun p => S.incoming (.inl (v, p)))).card =
      if s = TraceSmoothing.compatibleChoice (fun p => S.incoming (.inl (v, p)))
        then 0 else 2 :=
  s.collisionPorts_card _ (fun p => S.incoming_opposite (v, p))

/-- Source edge arrows remain inherited even after orientation-incompatible smoothings. -/
theorem incoming_edge (_T : TangleTrace S) (d : TangleDart n m) :
    S.incoming (S.edge d) = !S.incoming d := S.incoming_edge d

end TangleTrace
end Neuna.Representations
