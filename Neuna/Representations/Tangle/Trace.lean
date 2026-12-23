/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle.Basic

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

/-- A partial smoothing state over one retained decorated source tangle. -/
structure TangleTrace {n m : ℕ} (source : Tangle n m) where
  /-- None retains an original crossing; some selects an adjacent interior pairing. -/
  choice : Fin n → Option TraceSmoothing

/-- A dart lies on the over passage of its crossing when its port has the parity the crossing's
over bit selects. Ports 0 and 2 are over when the bit is set, 1 and 3 otherwise. -/
def IsOverDart (S : Tangle n m) (d : Dart n) : Bool :=
  (d.2.val % 2 == 0) == S.over d.1

/-- Both smoothings pair an even port with an odd one. -/
theorem over_flip_A : ∀ (ov : Bool) (p : ZMod 4),
    (((1 - p).val % 2 == 0) == ov) = !((p.val % 2 == 0) == ov) := by decide

/-- Both smoothings pair an even port with an odd one. -/
theorem over_flip_B : ∀ (ov : Bool) (p : ZMod 4),
    (((3 - p).val % 2 == 0) == ov) = !((p.val % 2 == 0) == ov) := by decide

namespace TangleTrace
variable {n m : ℕ} {S : Tangle n m}

/-- The original diagram, with no smoothed interior crossing. -/
def root (S : Tangle n m) : TangleTrace S := ⟨fun _ => none⟩

/-- Interior strand pairing, using precisely the existing four-port operations. -/
def localInterior (T : TangleTrace S) (d : Dart n) : Dart n :=
  match T.choice d.1 with
  | none => opposite d
  | some .adjacentA => adjacentA d
  | some .adjacentB => adjacentB d

/-- A local strand joint stays at the original interior crossing. -/
@[simp] theorem local_interior_fst (T : TangleTrace S) (d : Dart n) :
    (T.localInterior d).1 = d.1 := by unfold localInterior; split <;> rfl

/-- Interior pairings are involutions even when their inherited arrows conflict. -/
theorem local_interior_involutive (T : TangleTrace S) :
    Function.Involutive T.localInterior := by
  intro d
  cases h : T.choice d.1 with
  | none => simpa [localInterior, h, opposite] using opposite_involutive d
  | some s => cases s <;> simp [localInterior, h, adjacentA, adjacentB]

/-- A joint never pairs an original interior dart with itself. -/
theorem local_interior_no_fixed (T : TangleTrace S) (d : Dart n) : T.localInterior d ≠ d := by
  unfold localInterior
  split
  · exact opposite_no_fixed d
  · exact adjacentA_no_fixed d
  · exact adjacentB_no_fixed d

/-- Local continuation is undefined at every boundary incidence. -/
def localPairing (T : TangleTrace S) : TangleDart n m → Option (TangleDart n m)
  | .inl d => some (.inl (T.localInterior d))
  | .inr _ => none

/-- Boundary darts have no opposite port and no smoothing joint. -/
@[simp] theorem local_pairing_boundary (T : TangleTrace S) (b : Fin (2 * m)) :
    T.localPairing (.inr b) = none := rfl

/-- At an interior incidence, continuation retains the original crossing label. -/
@[simp] theorem local_pairing_interior (T : TangleTrace S) (d : Dart n) :
    T.localPairing (.inl d) = some (.inl (T.localInterior d)) := rfl

/-- Local continuation is a partial involution wherever it is defined. -/
theorem local_pairing_reverse (T : TangleTrace S) {d e : TangleDart n m}
    (h : T.localPairing d = some e) : T.localPairing e = some d := by
  cases d with
  | inr b => simp at h
  | inl d =>
    simp only [localPairing, Option.some.injEq] at h
    subst e
    simp [T.local_interior_involutive d]

/-- One original edge traversal followed by a local continuation, if any. -/
def nextDart (T : TangleTrace S) (d : TangleDart n m) : Option (TangleDart n m) :=
  T.localPairing (S.edge d)

/-- Traversal stops exactly when that original edge arrives at a boundary vertex. -/
theorem next_dart_eq_none_iff (T : TangleTrace S) (d : TangleDart n m) :
    T.nextDart d = none ↔ ∃ b : Fin (2 * m), S.edge d = .inr b := by
  cases h : S.edge d <;> simp [nextDart, localPairing, h]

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
def Complete (T : TangleTrace S) : Prop := ∀ v, T.choice v ≠ none

/-- Apply one smoothing to an unsmoothed interior crossing, retaining its source. -/
def smooth (T : TangleTrace S) (v : Fin n) (s : TraceSmoothing)
    (_h : T.choice v = none) : TangleTrace S := ⟨Function.update T.choice v (some s)⟩

/-- The selected interior crossing receives exactly the requested pairing. -/
@[simp] theorem smooth_choice_self (T : TangleTrace S) (v : Fin n) (s : TraceSmoothing)
    (h : T.choice v = none) : (T.smooth v s h).choice v = some s := by simp [smooth]

/-- Choices at other original interior crossings remain unchanged. -/
@[simp] theorem smooth_choice_of_ne (T : TangleTrace S) (v : Fin n) (s : TraceSmoothing)
    (h : T.choice v = none) (w : Fin n) (hw : w ≠ v) :
    (T.smooth v s h).choice w = T.choice w := Function.update_of_ne hw _ _

/-- Local pairings at other crossings survive smoothing verbatim. -/
theorem smooth_local_interior_of_ne (T : TangleTrace S) (v : Fin n) (s : TraceSmoothing)
    (h : T.choice v = none) (d : Dart n) (hd : d.1 ≠ v) :
    (T.smooth v s h).localInterior d = T.localInterior d := by
  simp only [localInterior, smooth_choice_of_ne T v s h d.1 hd]

/-- Smoothing at distinct original crossings commutes as decorated states. -/
theorem smooth_commute (T : TangleTrace S) (v w : Fin n) (s t : TraceSmoothing)
    (hv : T.choice v = none) (hw : T.choice w = none) (hne : v ≠ w) :
    (T.smooth v s hv).smooth w t (by simpa [smooth, hne.symm] using hw) =
      (T.smooth w t hw).smooth v s (by simpa [smooth, hne] using hv) := by
  change (⟨Function.update (Function.update T.choice v (some s)) w (some t)⟩ :
    TangleTrace S) = ⟨Function.update (Function.update T.choice w (some t)) v (some s)⟩
  congr 1
  funext u
  by_cases hu : u = v <;> by_cases hu' : u = w <;> simp_all

/-- A conflicting adjacent joint has equal inherited arrows at its original ports. -/
def CollisionAt (T : TangleTrace S) (d : Dart n) : Prop :=
  T.choice d.1 ≠ none ∧ S.incoming (.inl (T.localInterior d)) = S.incoming (.inl d)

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
    S.incoming (.inl (T.localInterior d)) = true := h.1.2.trans h.2

/-- Both darts of a white hole point away from the joint. -/
theorem white_hole_partner (T : TangleTrace S) (d : Dart n) (h : T.WhiteHole d) :
    S.incoming (.inl (T.localInterior d)) = false := h.1.2.trans h.2

/-- An adjacent pairing never uses the opposite port. -/
theorem adjacentA_ne_opposite_port : ∀ q : ZMod 4, (1 - q : ZMod 4) ≠ q + 2 := by decide

/-- An adjacent pairing never uses the opposite port. -/
theorem adjacentB_ne_opposite_port : ∀ q : ZMod 4, (3 - q : ZMod 4) ≠ q + 2 := by decide

/-- In a complete state no strand passes straight through a crossing: every visit is a turn.

The strand still visits the crossing, but it leaves by an adjacent port, so the crossing is a
joint rather than a passage. This is why a leaf word lists joints and not over/under
passages. -/
theorem complete_state_turns (T : TangleTrace S) (d : Dart n) (h : T.choice d.1 ≠ none) :
    T.localInterior d ≠ opposite d := by
  obtain ⟨v, p⟩ := d
  unfold localInterior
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
theorem joint_flips_over (T : TangleTrace S) (d : Dart n) (h : T.choice d.1 ≠ none) :
    IsOverDart S (T.localInterior d) = !IsOverDart S d := by
  obtain ⟨v, p⟩ := d
  cases hc : T.choice v with
  | none => exact absurd hc h
  | some s =>
    cases s with
    | adjacentA =>
      simpa [IsOverDart, localInterior, hc, adjacentA] using over_flip_A (S.over v) p
    | adjacentB =>
      simpa [IsOverDart, localInterior, hc, adjacentB] using over_flip_B (S.over v) p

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
        simp only [localInterior, hcv, adjacentA] at hpair'
        have h1 : S.incoming (.inl (v, 1 - p)) = true := hpair'.trans hin
        have h3 : S.incoming (.inl (v, (1 - p) + 2)) = false := by
          have := S.incoming_opposite (v, 1 - p)
          simpa [opposite, h1] using this
        have heq : (1 : ZMod 4) - (p + 2) = (1 - p) + 2 := zmod4_one_sub_add_two p
        simp only [localInterior, hcv, adjacentA, heq, hp2]
        exact h3
      | adjacentB =>
        have hpair' := hpair
        simp only [localInterior, hcv, adjacentB] at hpair'
        have h1 : S.incoming (.inl (v, 3 - p)) = true := hpair'.trans hin
        have h3 : S.incoming (.inl (v, (3 - p) + 2)) = false := by
          have := S.incoming_opposite (v, 3 - p)
          simpa [opposite, h1] using this
        have heq : (3 : ZMod 4) - (p + 2) = (3 - p) + 2 := zmod4_three_sub_add_two p
        simp only [localInterior, hcv, adjacentB, heq, hp2]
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
          simp only [localInterior, hcv, adjacentA] at hpair'
          have h1 : S.incoming (.inl (v, 1 - p)) = false := hpair'.trans hin
          have h3 : S.incoming (.inl (v, (1 - p) + 2)) = true := by
            have := S.incoming_opposite (v, 1 - p)
            simpa [opposite, h1] using this
          have heq : (1 : ZMod 4) - (p + 2) = (1 - p) + 2 := zmod4_one_sub_add_two p
          simp only [localInterior, hcv, adjacentA, heq, hp2]
          exact h3
        | adjacentB =>
          have hpair' := hpair
          simp only [localInterior, hcv, adjacentB] at hpair'
          have h1 : S.incoming (.inl (v, 3 - p)) = false := hpair'.trans hin
          have h3 : S.incoming (.inl (v, (3 - p) + 2)) = true := by
            have := S.incoming_opposite (v, 3 - p)
            simpa [opposite, h1] using this
          have heq : (3 : ZMod 4) - (p + 2) = (3 - p) + 2 := zmod4_three_sub_add_two p
          simp only [localInterior, hcv, adjacentB, heq, hp2]
          exact h3

/-- A crossing the trace has not smoothed cannot host a collision. -/
theorem not_collision_at_unsmoothed (T : TangleTrace S) (d : Dart n)
    (h : T.choice d.1 = none) : ¬ T.CollisionAt d := fun hc => hc.1 h

/-- Original interior dart incidences of conflicting joints. -/
def collisionDarts (T : TangleTrace S) : Finset (Dart n) :=
  Finset.univ.filter T.CollisionAt

/-- Unordered original interior joints, each counted once and never cancelled. -/
def collisionJoints (T : TangleTrace S) : Finset (Finset (Dart n)) :=
  T.collisionDarts.image (fun d => {d, T.localInterior d})

/-- Total collision joints, rather than their twice-counted port incidences. -/
def collisionCount (T : TangleTrace S) : ℕ := T.collisionJoints.card

/-- Further smoothing preserves all previously introduced collision identities. -/
theorem collision_joints_subset_smooth (T : TangleTrace S) (v : Fin n)
    (s : TraceSmoothing) (h : T.choice v = none) :
    T.collisionJoints ⊆ (T.smooth v s h).collisionJoints := by
  intro joint hj
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
  have hd' := (Finset.mem_filter.mp hd).2
  have hn : d.1 ≠ v := by intro he; exact hd'.1 (he ▸ h)
  refine Finset.mem_image.mpr ⟨d, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by
      simpa only [CollisionAt, smooth_choice_of_ne T v s h d.1 hn,
        smooth_local_interior_of_ne T v s h d hn] using hd'⟩
  · rw [smooth_local_interior_of_ne T v s h d hn]

/-- The unsmoothed source has no marked collision joint. -/
@[simp] theorem root_collision_count (S : Tangle n m) : (root S).collisionCount = 0 := by
  have hc : (root S).collisionDarts = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    exact (Finset.mem_filter.mp hd).2.1 rfl
  rw [collisionCount, collisionJoints, hc, Finset.image_empty, Finset.card_empty]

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
