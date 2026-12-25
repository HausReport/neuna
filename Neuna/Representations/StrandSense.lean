/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Mathlib.Data.Finset.Card

/-!
# The orientation a strand carries

A strand of a smoothed diagram either has a sense, or has none for one of two different
reasons, and those reasons must not be confused:

* `unoriented` -- nothing ever supplied an orientation. This is a statement about the
  source, not about the strand.
* `collided n` -- the source *is* oriented, and the strand's inherited arrows contradict it
  at `n` joints. The jointly read orientation is `0`, and `n` records the damage.
* `directed p` -- the source is oriented and the whole strand follows it, `p` giving which
  of the two senses the traversal reports.

`toInt` reads this as the signed number `-1`, `0`, `+1`; the count is recovered separately.
So the numeric reading is lossy in one direction only: `toInt = 0` says "no sense", and
`collisionCount` says which of the two reasons applies.

Nothing here decides whether a strand *realizes* a circle, and nothing here is a claim
about the plane. The per-trace functions live with the traces that own the arrow data.
-/

@[expose] public section
namespace Neuna.Representations

/--
The orientation carried by a strand.

The two ways of having no orientation are kept apart because they answer different
questions: `unoriented` says the source never had one, `collided` says the source has one
and the strand contradicts it.
-/
inductive StrandSense where
  /-- No orientation was supplied, so none is being withheld. -/
  | unoriented
  /-- The source is oriented, but the strand's arrows conflict with it at `count` joints. -/
  | collided (count : ℕ)
  /-- The source is oriented and the strand follows it; `positive` picks the sense. -/
  | directed (positive : Bool)
  deriving DecidableEq, Repr

namespace StrandSense

/-- Whether a strand carries a sense at all. -/
def IsDirected : StrandSense → Prop
  | unoriented => False
  | collided _ => False
  | directed _ => True

instance (s : StrandSense) : Decidable s.IsDirected := by
  cases s <;> unfold IsDirected <;> infer_instance

/-- The number of joints at which the strand's arrows conflict with the source's
orientation. Zero when no orientation was supplied, because then nothing can conflict. -/
def collisionCount : StrandSense → ℕ
  | unoriented => 0
  | collided n => n
  | directed _ => 0

/--
The signed reading: `-1` or `+1` for a directed strand, `0` otherwise.

This is lossy on purpose. A `0` means "no sense", and `collisionCount` distinguishes "no
sense because none was given" from "no sense because the arrows conflict".
-/
def toInt : StrandSense → ℤ
  | unoriented => 0
  | collided _ => 0
  | directed p => if p then 1 else -1

/-- A directed strand reads as plus or minus one, never as anything else. -/
@[simp] theorem toInt_directed (p : Bool) : (directed p).toInt = if p then 1 else -1 := rfl

/-- A collided strand reads as zero. -/
@[simp] theorem toInt_collided (n : ℕ) : (collided n).toInt = 0 := rfl

/-- An unoriented strand reads as zero. -/
@[simp] theorem toInt_unoriented : unoriented.toInt = 0 := rfl

/--
Reporting the same strand from its other end.

A directed strand seen from the opposite dart runs the other way, so its sense flips. A
collided strand stays collided and keeps its count, and an unoriented one stays unoriented;
neither has a sense to flip.
-/
def flip : StrandSense → StrandSense
  | unoriented => unoriented
  | collided n => collided n
  | directed p => directed (!p)

/-- Flipping the report dart negates the signed reading, and zero stays zero. -/
theorem toInt_flip (s : StrandSense) : s.flip.toInt = -s.toInt := by
  cases s with
  | unoriented => simp [flip, toInt]
  | collided n => simp [flip, toInt]
  | directed p => cases p <;> simp [flip, toInt]

/-- Reporting from the other end twice returns the original report. -/
@[simp] theorem flip_flip (s : StrandSense) : s.flip.flip = s := by
  cases s with
  | unoriented => rfl
  | collided n => rfl
  | directed p => cases p <;> rfl



/--
The plain direction, when there is one.

A syntax with no marker for conflicts reads both `unoriented` and `collided` as `none`, so
this is lossy in exactly the way `toInt` is: it answers "is there a direction to write", not
"is there a reason there is none".
-/
def toOption : StrandSense → Option Bool
  | directed p => some p
  | _ => none

/-- A strand writes no direction exactly when it has no sense. -/
theorem toOption_eq_none_iff (s : StrandSense) : s.toOption = none ↔ ¬ s.IsDirected := by
  cases s with
  | unoriented => simp [toOption, IsDirected]
  | collided n => simp [toOption, IsDirected]
  | directed p => cases p <;> simp [toOption, IsDirected]

/-- The numeric reading is always one of `-1`, `0`, `1`. -/
theorem toInt_mem (s : StrandSense) : s.toInt = -1 ∨ s.toInt = 0 ∨ s.toInt = 1 := by
  cases s with
  | unoriented => exact Or.inr (Or.inl rfl)
  | collided n => exact Or.inr (Or.inl rfl)
  | directed p => cases p <;> simp

/-- Reading zero is the same as having no sense. Which reason applies is what
`collisionCount` reports, not what `toInt` reports. -/
theorem toInt_eq_zero_iff (s : StrandSense) : s.toInt = 0 ↔ ¬ s.IsDirected := by
  cases s with
  | unoriented => simp [IsDirected, toInt]
  | collided n => simp [IsDirected, toInt]
  | directed p => cases p <;> simp [IsDirected, toInt]

/-- A strand with no sense has no sense for one of the two stated reasons. -/
theorem eq_unoriented_or_collided {s : StrandSense} (h : ¬ s.IsDirected) :
    s = unoriented ∨ ∃ n, s = collided n := by
  cases s with
  | unoriented => exact Or.inl rfl
  | collided n => exact Or.inr ⟨n, rfl⟩
  | directed _ => exact absurd trivial h

/-- An unoriented strand has no conflicts, because nothing was supplied to conflict. -/
@[simp] theorem collisionCount_unoriented : unoriented.collisionCount = 0 := rfl

/-- A directed strand has no conflicts either. -/
@[simp] theorem collisionCount_directed (p : Bool) : (directed p).collisionCount = 0 := rfl

/-- A collided strand reports the conflicts it has. -/
@[simp] theorem collisionCount_collided (n : ℕ) : (collided n).collisionCount = n := rfl

end StrandSense

/--
The marker a code writes for a circle.

There are four spellings and four meanings, but they are not in bijection: `+` and `-` name a
sense, the bare spelling says none was supplied, and `?` says the arrows conflict with each
other. A code cannot write how many conflicts there are, so `?` reads back as one of them and
the count stays in the decoration. That asymmetry is the whole content of this type, and it is
stated rather than left implicit in a printer.
-/
inductive Marker where
  /-- `+`, counterclockwise. -/
  | plus
  /-- `-`, clockwise. -/
  | minus
  /-- Nothing at all: no sense was supplied. -/
  | bare
  /-- `?`: the circle's arrows conflict, so it has no sense. -/
  | collided
  deriving DecidableEq, Repr

namespace Marker

/-- Spelling of a marker. A bare marker writes nothing, which is why a bare circle has the
shortest code. -/
def text : Marker → String
  | plus => "+"
  | minus => "-"
  | bare => ""
  | collided => "?"

/-- The marker a sense writes. -/
def ofSense : StrandSense → Marker
  | .directed true => plus
  | .directed false => minus
  | .unoriented => bare
  | .collided _ => collided

/--
The sense a marker records.

`?` records one conflict, because that is all the text can say. The decoration keeps the true
count; a code cannot, so a parser must not pretend it can.
-/
def toSense : Marker → StrandSense
  | plus => .directed true
  | minus => .directed false
  | bare => .unoriented
  | collided => .collided 1

/-- Reading a printed marker gives the marker back: the four spellings are distinct, so the
text round-trips at the level of markers. -/
theorem toSense_ofSense (m : Marker) : ofSense (toSense m) = m := by
  cases m <;> rfl

/-- A bare marker is written by exactly the unoriented sense, so `?` is not a bare circle in
disguise. -/
theorem ofSense_eq_bare_iff (s : StrandSense) : ofSense s = bare ↔ s = .unoriented := by
  cases s with
  | unoriented => simp [ofSense]
  | collided n => simp [ofSense]
  | directed p => cases p <;> simp [ofSense]

/-- A collided sense writes `?`. -/
@[simp] theorem ofSense_collided (n : ℕ) : ofSense (.collided n) = collided := rfl

/-- A directed sense writes its sign. -/
@[simp] theorem ofSense_directed (p : Bool) :
    ofSense (.directed p) = (if p then plus else minus) := by cases p <;> rfl

/-- Whether the marker names a sense rather than an absence of one. -/
def IsDirected : Marker → Prop
  | plus => True
  | minus => True
  | bare => False
  | collided => False

instance (m : Marker) : Decidable m.IsDirected := by
  cases m <;> unfold IsDirected <;> infer_instance

/--
Reverse a circle's sense. Reflection and retraversal act the same way on a circle, so this
serves both.

`?` stays `?`: a conflict is not a sense to reverse, and reflecting the plane does not
resolve one. Promoting it to a sign here would invent a direction the circle does not have.
-/
def flip : Marker → Marker
  | plus => minus
  | minus => plus
  | bare => bare
  | collided => collided

/-- Flipping a marker twice recovers it, conflicts included. -/
@[simp] theorem flip_flip (m : Marker) : m.flip.flip = m := by
  cases m <;> rfl

/-- Flipping the marker is flipping the sense and then writing: the code layer's flip and
the semantic one commmute, so reversing a code reverses what it says. -/
theorem ofSense_flip (s : StrandSense) : ofSense s.flip = (ofSense s).flip := by
  cases s with
  | unoriented => rfl
  | collided n => rfl
  | directed p => cases p <;> rfl

/-- The marker names a sense exactly when the sense it writes is directed. -/
theorem ofSense_isDirected (s : StrandSense) : (ofSense s).IsDirected ↔ s.IsDirected := by
  cases s with
  | unoriented => simp [ofSense, IsDirected, StrandSense.IsDirected]
  | collided n => simp [ofSense, IsDirected, StrandSense.IsDirected]
  | directed p => cases p <;> simp [ofSense, IsDirected, StrandSense.IsDirected]

/-- The text does not carry the count: every collided sense writes the same marker. -/
theorem ofSense_collided_ignores_count (m n : ℕ) :
    ofSense (.collided m) = ofSense (.collided n) := rfl

/-- Reading back a marker recovers a directed sense exactly. -/
theorem toSense_ofSense_directed (p : Bool) : toSense (ofSense (.directed p)) = .directed p := by
  cases p <;> rfl

/-- Reading `?` back gives one conflict, whatever the decoration said. -/
theorem toSense_ofSense_collided (n : ℕ) : toSense (ofSense (.collided n)) = .collided 1 := rfl

/-- Reading a sense's marker recovers the sense unless it is collided, which is the only case
the text cannot carry. -/
theorem toSense_ofSense_of_ne_collided (s : StrandSense) (h : ∀ n, s ≠ .collided n) :
    Marker.toSense (Marker.ofSense s) = s := by
  cases s with
  | unoriented => rfl
  | collided n => exact absurd rfl (h n)
  | directed p => exact toSense_ofSense_directed p

end Marker

open StrandSense

/--
The sense of a strand from its collision count and the arrow at the dart its traversal is
reported from.

A strand with no conflicts is directed, and `positive` says whether its arrows run with
the reported traversal. A strand with conflicts is collided and keeps the count; there is
no sense to report, since every sense would contradict the arrows somewhere.

This is the form both trace layers use, so that the case analysis is written once.
-/
def strandSenseOf (count : ℕ) (positive : Bool) : StrandSense :=
  if count = 0 then .directed positive else .collided count

/-- A strand is directed exactly when its conflict count vanishes. -/
theorem strandSenseOf_isDirected (count : ℕ) (positive : Bool) :
    (strandSenseOf count positive).IsDirected ↔ count = 0 := by
  unfold strandSenseOf
  split <;> simp_all [StrandSense.IsDirected]

/-- A directed strand with no conflicts reads as its signed sense. -/
theorem strandSenseOf_zero (positive : Bool) :
    strandSenseOf 0 positive = .directed positive := by
  simp [strandSenseOf]

/-- A strand with conflicts is collided, and reports how many. -/
theorem strandSenseOf_pos {count : ℕ} (h : count ≠ 0) (positive : Bool) :
    strandSenseOf count positive = .collided count := by
  simp [strandSenseOf, h]

/-- Reading the report dart from the other end flips the sense and leaves the collision
analysis untouched: a conflict on the strand is a conflict whichever end reports it. -/
theorem strandSenseOf_flip (count : ℕ) (positive : Bool) :
    strandSenseOf count (!positive) = (strandSenseOf count positive).flip := by
  unfold strandSenseOf StrandSense.flip
  by_cases h : count = 0 <;> simp [h]

/-- The sense of a strand never claims to be unoriented: this function is only reached
with an oriented source in hand. -/
theorem strandSenseOf_ne_unoriented (count : ℕ) (positive : Bool) :
    strandSenseOf count positive ≠ .unoriented := by
  unfold strandSenseOf
  split <;> simp

/--
The number of recorded collision joints that lie wholly inside a strand.

Both trace layers keep their joints the same way, so this filter is written once.
-/
def collisionCountOn {α : Type*} [DecidableEq α] (joints : Finset (Finset α))
    (strand : Finset α) : ℕ :=
  (joints.filter fun joint => joint ⊆ strand).card

/-- A strand carrying no joints has no conflicts. -/
@[simp] theorem collisionCountOn_empty_joints {α : Type*} [DecidableEq α]
    (strand : Finset α) : collisionCountOn ∅ strand = 0 := by
  simp [collisionCountOn]

/--
The sense of a strand from the joints recorded in the trace, the strand's own dart set,
and the arrow at the dart its traversal is reported from.

Neither layer has to repeat the case analysis: they supply the three data and read off the
orientation, including the count of conflicts when there is none to report.
-/
def StrandSense.ofStrand {α : Type*} [DecidableEq α] (joints : Finset (Finset α))
    (strand : Finset α) (positive : Bool) : StrandSense :=
  strandSenseOf (collisionCountOn joints strand) positive

/-- A strand is directed exactly when no recorded joint lies inside it. -/
@[simp] theorem StrandSense.ofStrand_isDirected {α : Type*} [DecidableEq α]
    (joints : Finset (Finset α)) (strand : Finset α) (positive : Bool) :
    (StrandSense.ofStrand joints strand positive).IsDirected ↔
      collisionCountOn joints strand = 0 :=
  strandSenseOf_isDirected _ _

/-- A strand with no interior joints is directed and reads as its signed sense. -/
theorem StrandSense.ofStrand_zero {α : Type*} [DecidableEq α]
    (joints : Finset (Finset α)) (strand : Finset α) (positive : Bool)
    (h : collisionCountOn joints strand = 0) :
    StrandSense.ofStrand joints strand positive = .directed positive := by
  simp [StrandSense.ofStrand, strandSenseOf, h]

end Neuna.Representations
