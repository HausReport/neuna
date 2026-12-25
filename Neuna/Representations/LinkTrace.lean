/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.OrientedDiagram
public import Neuna.CombinatorialMaps.RotationMap
public import Neuna.Representations.StrandSense

/-!
# Link traces on original darts

A trace is relative to immutable original four-port data and its compatible
incoming assignment. At each original vertex it retains either the opposite
pairing or one of the two adjacent pairings. No original darts are deleted.
A collision is an unordered smoothing joint with equal inherited arrows;
it is never silently cancelled. Free circles have stable
indices and optional labels/reference directions, separate from dart cycles.
No geometric nesting or link-equivalence relation is supplied by this model.
-/

@[expose] public section
namespace Neuna.Representations
open Neuna.CombinatorialMaps

/-- Adjacent local pairings; these names are not bracket A/B weights. -/
inductive TraceSmoothing where
  /-- Ports (0,1) and (2,3). -/
  | adjacentA
  /-- Ports (0,3) and (1,2). -/
  | adjacentB
  deriving DecidableEq, Fintype

/-- Optional decoration relative to a free circle's supplied reference path. -/
structure FreeCircleDecoration where
  /-- A label, when known; the free circle index remains its identity. -/
  label : Option String := none
  /--
  The sense the circle carries, relative to a retained reference path.

  `unoriented` is what an absent sense is when nothing supplied one. `collided n` is a
  different answer: an orientation was supplied and the circles's arrows conflict with it at
  `n` joints, so there is no sense to write and the count is kept instead. Reading the two
  as one value would lose the reason, which is why the decoration carries a `StrandSense`
  rather than an optional bool.
  -/
  sense : StrandSense := .unoriented
  deriving DecidableEq

/-- Immutable original oriented universe data; crossing assignments are optional. -/
structure TraceSource (n : ℕ) where
  /-- Original edge wiring and cyclic four-port incidence. -/
  map : Map4 n
  /-- Whether each original dart points into its incident vertex. -/
  incoming : Dart n → Bool
  /-- The original assignment is consistent across edges and opposite ports. -/
  consistent : IsOrientation map incoming
  /-- Optional over-pair bits in the existing Lean polarity. -/
  «over» : Option (Fin n → Bool) := none
  /-- Number of free circles without darts. -/
  freeCircles : ℕ := 0
  /-- Stable per-original-circle metadata, indexed separately from darts. -/
  circles : Fin freeCircles → FreeCircleDecoration := fun _ => {}

/-- Preserve an existing diagram's data without inventing missing free-circle decorations. -/
def TraceSource.ofOrientedDiagram (D : OrientedDiagram n) : TraceSource n where
  map := D.toMap4
  incoming := D.incoming
  consistent := D.consistent
  «over» := some D.over
  freeCircles := D.freeCircles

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

/-- Local dart pairing retains original vertex associations and dart identities. -/
def localPairing (T : LinkTrace S) (d : Dart n) : Dart n :=
  match T.choice d.1 with
  | none => opposite d
  | some .adjacentA => adjacentA d
  | some .adjacentB => adjacentB d

/-- Every local pairing stays at its original vertex. -/
@[simp] theorem localPairing_fst (T : LinkTrace S) (d : Dart n) :
    (T.localPairing d).1 = d.1 := by
  unfold localPairing
  split <;> rfl

/-- Local pairings are involutions for partial as well as complete states. -/
theorem localPairing_involutive (T : LinkTrace S) : Function.Involutive T.localPairing := by
  intro d
  cases h : T.choice d.1 with
  | none => simpa [localPairing, h, opposite, adjacentA, adjacentB] using opposite_involutive d
  | some s =>
    cases s with
    | adjacentA => simp [localPairing, h, adjacentA]
    | adjacentB => simp [localPairing, h, adjacentB]

/-- No local pairing identifies a dart with itself. -/
theorem localPairing_no_fixed (T : LinkTrace S) (d : Dart n) : T.localPairing d ≠ d := by
  unfold localPairing
  split
  · exact opposite_no_fixed d
  · exact adjacentA_no_fixed d
  · exact adjacentB_no_fixed d

/-- The permutation pairing local strand incidences, without deleting original crossings. -/
def localPerm (T : LinkTrace S) : Equiv.Perm (Dart n) where
  toFun := T.localPairing
  invFun := T.localPairing
  left_inv := T.localPairing_involutive
  right_inv := T.localPairing_involutive

/-- Directed traversal on original darts, even when no unsmoothed crossing remains. -/
def traversal (T : LinkTrace S) : Equiv.Perm (Dart n) := S.map.edge.trans T.localPerm

/-- A complete trace has an adjacent choice at every original crossing. -/
def Complete (T : LinkTrace S) : Prop := ∀ v, T.choice v ≠ none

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
    (T.smooth v s h).localPairing d = T.localPairing d := by
  simp only [localPairing, smooth_choice_of_ne T v s h d.1 hd]

/-- A collision marks an actual adjacent joint whose inherited arrows agree. -/
def CollisionAt (T : LinkTrace S) (d : Dart n) : Prop :=
  T.choice d.1 ≠ none ∧ S.incoming (T.localPairing d) = S.incoming d

/-- Collision-at-dart is decidable from the retained original data. -/
instance (T : LinkTrace S) (d : Dart n) : Decidable (T.CollisionAt d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Original dart incidences touching collision joints. -/
def collisionDarts (T : LinkTrace S) : Finset (Dart n) :=
  Finset.univ.filter T.CollisionAt

/-- Unordered collision joints, counted once despite their two dart incidences. -/
def collisionJoints (T : LinkTrace S) : Finset (Finset (Dart n)) :=
  T.collisionDarts.image (fun d => {d, T.localPairing d})

/-- Total number of retained collision joints, not a quotient by collision cancellation. -/
def collisionCount (T : LinkTrace S) : ℕ := T.collisionJoints.card

/-- A smoothing at a previously unsmoothed crossing preserves every earlier collision joint. -/
theorem collisionJoints_subset_smooth (T : LinkTrace S) (v : Fin n)
    (s : TraceSmoothing) (h : T.choice v = none) :
    T.collisionJoints ⊆ (T.smooth v s h).collisionJoints := by
  intro joint hj
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
  have hd' := (Finset.mem_filter.mp hd).2
  have hn : d.1 ≠ v := by
    intro he
    exact hd'.1 (he ▸ h)
  refine Finset.mem_image.mpr ⟨d, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by
      simpa only [CollisionAt, smooth_choice_of_ne T v s h d.1 hn,
        smooth_localPairing_of_ne T v s h d hn] using hd'⟩
  · rw [smooth_localPairing_of_ne T v s h d hn]

/-- The inherited arrow law along original edges is preserved by every trace state. -/
theorem incoming_edge (_T : LinkTrace S) (d : Dart n) :
    S.incoming (S.map.edge d) = !S.incoming d := S.consistent.1 d

/-- Forgetting all smoothing choices restores the retained original oriented universe. -/
def originalSource (_T : LinkTrace S) : TraceSource n := S

/-- The root retains the existing opposite-port traversal exactly. -/
theorem root_traversal (source : TraceSource n) :
    (root source).traversal = pathPerm source.map := rfl

/-- Smoothings at distinct original crossings commute as decorated states over one source. -/
theorem smooth_commute (T : LinkTrace S) (v w : Fin n) (s t : TraceSmoothing)
    (hv : T.choice v = none) (hw : T.choice w = none) (hne : v ≠ w) :
    (T.smooth v s hv).smooth w t (by simpa [smooth, hne.symm] using hw) =
      (T.smooth w t hw).smooth v s (by simpa [smooth, hne] using hv) := by
  change (⟨Function.update (Function.update T.choice v (some s)) w (some t)⟩ :
    LinkTrace S) = ⟨Function.update (Function.update T.choice w (some t)) v (some s)⟩
  congr 1
  funext u
  by_cases hu : u = v <;> by_cases hu' : u = w <;> simp_all

end LinkTrace

namespace TraceSmoothing

/-- Port pairing independent of original vertex labels. -/
def port (s : TraceSmoothing) (p : ZMod 4) : ZMod 4 :=
  match s with
  | .adjacentA => 1 - p
  | .adjacentB => 3 - p

/-- Compatibility is a property of inherited arrows, not topological orientability. -/
def Compatible (s : TraceSmoothing) (incoming : ZMod 4 → Bool) : Prop :=
  ∀ p, incoming (s.port p) = !incoming p

/-- The adjacent choice compatible with a given original four-port arrow assignment. -/
def compatibleChoice (incoming : ZMod 4 → Bool) : TraceSmoothing :=
  if incoming 0 = incoming 1 then .adjacentB else .adjacentA

/-- Collision joints within one original crossing, preserving both original ports. -/
def collisionPorts (s : TraceSmoothing) (incoming : ZMod 4 → Bool) :
    Finset (Finset (ZMod 4)) :=
  (Finset.univ.filter (fun p => incoming (s.port p) = incoming p)).image
    (fun p => {p, s.port p})

/-- Exactly the selected adjacent choice is compatible under the original opposite law. -/
theorem compatible_iff (incoming : ZMod 4 → Bool)
    (h : ∀ p, incoming (p + 2) = !incoming p) (s : TraceSmoothing) :
    s.Compatible incoming ↔ s = compatibleChoice incoming := by
  have finite : ∀ (f : ZMod 4 → Bool), (∀ p, f (p + 2) = !f p) → ∀ s,
      s.Compatible f ↔ s = compatibleChoice f := by
    unfold Compatible
    decide
  exact finite incoming h s

/-- The incompatible choice has two distinct marked joints; the compatible choice has none. -/
theorem collisionPorts_card (incoming : ZMod 4 → Bool)
    (h : ∀ p, incoming (p + 2) = !incoming p) (s : TraceSmoothing) :
    (s.collisionPorts incoming).card = if s = compatibleChoice incoming then 0 else 2 := by
  have finite : ∀ (f : ZMod 4 → Bool), (∀ p, f (p + 2) = !f p) → ∀ s,
      (s.collisionPorts f).card = if s = compatibleChoice f then 0 else 2 := by decide
  exact finite incoming h s

end TraceSmoothing

namespace LinkTrace
variable {n : ℕ} {S : TraceSource n}

/-- A smoothed trace uses the existing adjacent pairings on its original darts. -/
theorem localPairing_of_smoothed (T : LinkTrace S) (v : Fin n) (p : ZMod 4)
    (s : TraceSmoothing) (h : T.choice v = some s) :
    T.localPairing (v, p) = (v, s.port p) := by
  cases s <;> simp [localPairing, h, TraceSmoothing.port, adjacentA, adjacentB]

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
  simp [FreeCircleDecoration.IsDirected, StrandSense.IsDirected]

end Neuna.Representations
