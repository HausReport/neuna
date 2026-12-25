/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Basic

/-!
# The shared trace core

A trace over either layer is a choice at every original crossing, and nothing else: the
source — a link's oriented diagram or a tangle's decorated disk — is fixed and immutable.
Everything that follows from a choice alone, without looking at which kind of source it
sits on, is proved here once.

The one piece of the source such a proof needs is the inherited arrow at an original dart,
so it enters as `incoming : Dart n → Bool` rather than as a structure field. The link layer
passes its own `incoming`; the tangle layer passes the same function composed with the
boundary injection, which is the whole difference between the two.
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

/-- A smoothing state: a choice at every original crossing, retained or resolved. -/
abbrev Choice (n : ℕ) := Fin n → Option TraceSmoothing

namespace TraceCore
variable {n : ℕ}

/-- Interior strand pairing, built from the four-port operations.  A retained crossing
pairs opposite ports; a smoothed one pairs the adjacent ports its choice names. -/
abbrev pairing (c : Choice n) (d : Dart n) : Dart n :=
  match c d.1 with
  | none => opposite d
  | some .adjacentA => adjacentA d
  | some .adjacentB => adjacentB d

/-- A retained crossing pairs opposite ports. -/
@[simp] theorem pairing_of_none (c : Choice n) (d : Dart n) (h : c d.1 = none) :
    pairing c d = opposite d := by simp [pairing, h]

/-- An adjacent-A crossing pairs ports one apart. -/
@[simp] theorem pairing_of_adjacentA (c : Choice n) (d : Dart n)
    (h : c d.1 = some .adjacentA) : pairing c d = adjacentA d := by simp [pairing, h]

/-- An adjacent-B crossing pairs ports three apart. -/
@[simp] theorem pairing_of_adjacentB (c : Choice n) (d : Dart n)
    (h : c d.1 = some .adjacentB) : pairing c d = adjacentB d := by simp [pairing, h]

/-- Every local pairing stays at its original crossing. -/
@[simp] theorem pairing_fst (c : Choice n) (d : Dart n) : (pairing c d).1 = d.1 := by
  unfold pairing
  split <;> rfl

/-- Local pairings are involutions for partial as well as complete states. -/
theorem pairing_involutive (c : Choice n) : Function.Involutive (pairing c) := by
  intro d
  cases h : c d.1 with
  | none => simpa [pairing, h, opposite, adjacentA, adjacentB] using opposite_involutive d
  | some s =>
    cases s with
    | adjacentA => simp [pairing, h, adjacentA]
    | adjacentB => simp [pairing, h, adjacentB]

/-- No local pairing identifies a dart with itself. -/
theorem pairing_no_fixed (c : Choice n) (d : Dart n) : pairing c d ≠ d := by
  unfold pairing
  split
  · exact opposite_no_fixed d
  · exact adjacentA_no_fixed d
  · exact adjacentB_no_fixed d

/-- A complete state has an adjacent choice at every original crossing. -/
abbrev Complete (c : Choice n) : Prop := ∀ v, c v ≠ none

/-- Resolve one more original crossing, leaving the others alone. -/
abbrev smooth (c : Choice n) (v : Fin n) (s : TraceSmoothing) : Choice n :=
  Function.update c v (some s)

/-- Smoothing leaves every other original crossing's choice unchanged. -/
@[simp] theorem smooth_choice_of_ne (c : Choice n) (v : Fin n) (s : TraceSmoothing)
    (w : Fin n) (hw : w ≠ v) : smooth c v s w = c w := Function.update_of_ne hw _ _

/-- The resolved crossing now carries exactly the requested local smoothing. -/
@[simp] theorem smooth_choice_self (c : Choice n) (v : Fin n) (s : TraceSmoothing) :
    smooth c v s v = some s := by
  simp [smooth]

/-- An existing local strand pairing is unchanged at the other crossings. -/
theorem smooth_pairing_of_ne (c : Choice n) (v : Fin n) (s : TraceSmoothing)
    (d : Dart n) (hd : d.1 ≠ v) : pairing (smooth c v s) d = pairing c d := by
  simp only [pairing, smooth_choice_of_ne c v s d.1 hd]

/-- Smoothing two distinct crossings is independent of the order. -/
theorem smooth_commute (c : Choice n) (v w : Fin n) (s t : TraceSmoothing)
    (hne : v ≠ w) : smooth (smooth c v s) w t = smooth (smooth c w t) v s := by
  change Function.update (Function.update c v (some s)) w (some t) =
    Function.update (Function.update c w (some t)) v (some s)
  funext u
  by_cases hu : u = v <;> by_cases hu' : u = w <;> simp_all

/-- A collision marks an actual adjacent joint whose inherited arrows agree. -/
abbrev CollisionAt (c : Choice n) (incoming : Dart n → Bool) (d : Dart n) : Prop :=
  c d.1 ≠ none ∧ incoming (pairing c d) = incoming d

/-- Original dart incidences touching collision joints. -/
abbrev collisionDarts (c : Choice n) (incoming : Dart n → Bool) : Finset (Dart n) :=
  Finset.univ.filter (CollisionAt c incoming)

/-- Unordered collision joints, counted once despite their two dart incidences. -/
abbrev collisionJoints (c : Choice n) (incoming : Dart n → Bool) :
    Finset (Finset (Dart n)) :=
  (collisionDarts c incoming).image (fun d => {d, pairing c d})

/-- Total collision joints, rather than their twice-counted port incidences. -/
abbrev collisionCount (c : Choice n) (incoming : Dart n → Bool) : ℕ :=
  (collisionJoints c incoming).card

/-- Further smoothing preserves all previously introduced collision identities. -/
theorem collisionJoints_subset_smooth (c : Choice n) (incoming : Dart n → Bool)
    (v : Fin n) (s : TraceSmoothing) (h : c v = none) :
    collisionJoints c incoming ⊆ collisionJoints (smooth c v s) incoming := by
  intro joint hj
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
  have hd' := (Finset.mem_filter.mp hd).2
  have hn : d.1 ≠ v := by
    intro he
    exact hd'.1 (he ▸ h)
  refine Finset.mem_image.mpr ⟨d, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by
      simpa only [CollisionAt, smooth_choice_of_ne c v s d.1 hn,
        smooth_pairing_of_ne c v s d hn] using hd'⟩
  · rw [smooth_pairing_of_ne c v s d hn]

end TraceCore
end Neuna.Representations
