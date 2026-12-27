/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Mathlib.Data.Finset.Card
public import Neuna.Representations.Hole

/-!
# The orientation a strand carries

A strand of a smoothed diagram either has a sense, or has none for one of two different
reasons, and those reasons must not be confused:

* `unoriented` -- nothing ever supplied an orientation. This is a statement about the
  source, not about the strand.
* `collided word` -- the source *is* oriented, and the strand's inherited arrows contradict it
  at the joints `word` records, in traversal order. The jointly read orientation is `0`, and the
  word is the damage: one `black` (`●`) letter where both darts of a joint point into the
  crossing, one `white` (`○`) letter where both point away from it.
* `directed p` -- the source is oriented and the whole strand follows it, `p` giving which
  of the two senses the traversal reports.

`toInt` reads this as the signed number `-1`, `0`, `+1`; the word is recovered separately.
The numeric reading is lossy: `toInt = 0` says "no directed sense". Inspect the constructor
for its reason. `collisionCount` reads only the recorded word length: `collided []` is permitted
and has count zero, just like `unoriented`, while remaining a different value. Parsers retain
this empty-word case for the `?` marker; trace-generated `senseOf []` is directed instead.

A word can be inherited on an original dart-free circle or reported from a trace walk. It is
not, by itself, the containing trace's count of smoothing-generated collision joints.

## The word, and the two reversals

A collision belongs to a *joint*, and a joint is one visit of a strand, so the word is ordered by
the traversal and carries exactly one letter per collided joint. It carries no crossing labels:
which crossing a joint came from is the trace's business, not the orientation's.

Two different operations must not be confused:

* `Sense.flip` reports the same strand from its other end. The word is read backwards and every
  letter keeps its colour, because a joint is black or white whichever end of the strand reports
  it.
* `Hole.swap` mirrors the source. Both arrows of every joint reverse, so black becomes white and
  white becomes black, and the order is untouched.

`HoleWord` is the alphabet of a rendered strand: `●` and `○`, which is what a code writes where a
collided joint used to be invisible.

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
inductive Sense where
  /-- No orientation was supplied, so none is being withheld. -/
  | unoriented
  /-- The source is oriented, but the strand's arrows conflict with it at the joints this word
  records, in traversal order. -/
  | collided (word : HoleWord)
  /-- The source is oriented and the strand follows it; `positive` picks the sense. -/
  | directed (positive : Bool)
  deriving DecidableEq, Repr

namespace Sense

/-- Whether a strand carries a sense at all. -/
def IsDirected : Sense → Prop
  | unoriented => False
  | collided _ => False
  | directed _ => True

instance (s : Sense) : Decidable s.IsDirected := by
  cases s <;> unfold IsDirected <;> infer_instance

/-- The number of joints at which the strand's arrows conflict with the source's
orientation. Zero when no orientation was supplied, because then nothing can conflict. -/
def collisionCount : Sense → ℕ
  | unoriented => 0
  | collided word => word.length
  | directed _ => 0

/-- The ordered collision word a collided strand carries; empty when it carries none. -/
def collisionWord : Sense → HoleWord
  | collided word => word
  | _ => []

/--
The signed reading: `-1` or `+1` for a directed strand, `0` otherwise.

This is lossy on purpose. A `0` means "no directed sense"; inspect the constructor to
distinguish the reasons. The word length alone cannot distinguish `collided []` from `unoriented`.
-/
def toInt : Sense → ℤ
  | unoriented => 0
  | collided _ => 0
  | directed p => if p then 1 else -1

/-- A directed strand reads as plus or minus one, never as anything else. -/
@[simp] theorem toInt_directed (p : Bool) : (directed p).toInt = if p then 1 else -1 := rfl

/-- A collided strand reads as zero. -/
@[simp] theorem toInt_collided (word : HoleWord) : (collided word).toInt = 0 := rfl

/-- An unoriented strand reads as zero. -/
@[simp] theorem toInt_unoriented : unoriented.toInt = 0 := rfl

/--
Reporting the same strand from its other end.

A directed strand seen from the opposite dart runs the other way, so its sense flips. A collided
strand stays collided and its word is read backwards with every letter unchanged: a joint is
black or white whichever end of the strand reports it. An unoriented one stays unoriented; it has
no sense to flip.
-/
def flip : Sense → Sense
  | unoriented => unoriented
  | collided word => collided word.reverse
  | directed p => directed (!p)

/-- Flipping the report dart negates the signed reading, and zero stays zero. -/
theorem toInt_flip (s : Sense) : s.flip.toInt = -s.toInt := by
  cases s with
  | unoriented => simp [flip, toInt]
  | collided word => simp [flip, toInt]
  | directed p => cases p <;> simp [flip, toInt]

/-- Reporting from the other end twice returns the original report. -/
@[simp] theorem flip_flip (s : Sense) : s.flip.flip = s := by
  cases s with
  | unoriented => rfl
  | collided word => simp [flip]
  | directed p => cases p <;> rfl

/-- Flipping the report dart keeps the collision count, because the same joints are on the
strand. -/
@[simp] theorem collisionCount_flip (s : Sense) : s.flip.collisionCount = s.collisionCount := by
  cases s with
  | unoriented => rfl
  | collided word => simp [flip, collisionCount]
  | directed p => cases p <;> rfl

/-- Flipping the report dart reverses the collision word and changes no letter's colour. -/
@[simp] theorem collisionWord_flip (s : Sense) :
    s.flip.collisionWord = s.collisionWord.reverse := by
  cases s with
  | unoriented => rfl
  | collided word => simp [flip, collisionWord]
  | directed p => cases p <;> rfl

/--
The plain direction, when there is one.

A syntax with no marker for conflicts reads both `unoriented` and `collided` as `none`, so
this is lossy in exactly the way `toInt` is: it answers "is there a direction to write", not
"is there a reason there is none".
-/
def toOption : Sense → Option Bool
  | directed p => some p
  | _ => none

/-- A strand writes no direction exactly when it has no sense. -/
theorem toOption_eq_none_iff (s : Sense) : s.toOption = none ↔ ¬ s.IsDirected := by
  cases s with
  | unoriented => simp [toOption, IsDirected]
  | collided word => simp [toOption, IsDirected]
  | directed p => cases p <;> simp [toOption, IsDirected]

/-- The numeric reading is always one of `-1`, `0`, `1`. -/
theorem toInt_mem (s : Sense) : s.toInt = -1 ∨ s.toInt = 0 ∨ s.toInt = 1 := by
  cases s with
  | unoriented => exact Or.inr (Or.inl rfl)
  | collided word => exact Or.inr (Or.inl rfl)
  | directed p => cases p <;> simp

/-- Reading zero is the same as having no directed sense. The constructor, rather than
its collision count, distinguishes `unoriented` from the permitted `collided []`. -/
theorem toInt_eq_zero_iff (s : Sense) : s.toInt = 0 ↔ ¬ s.IsDirected := by
  cases s with
  | unoriented => simp [IsDirected, toInt]
  | collided word => simp [IsDirected, toInt]
  | directed p => cases p <;> simp [IsDirected, toInt]

/-- A strand with no sense has no sense for one of the two stated reasons. -/
theorem eq_unoriented_or_collided {s : Sense} (h : ¬ s.IsDirected) :
    s = unoriented ∨ ∃ word, s = collided word := by
  cases s with
  | unoriented => exact Or.inl rfl
  | collided word => exact Or.inr ⟨word, rfl⟩
  | directed _ => exact absurd trivial h

/-- An unoriented strand has no conflicts, because nothing was supplied to conflict. -/
@[simp] theorem collisionCount_unoriented : unoriented.collisionCount = 0 := rfl

/-- A directed strand has no conflicts either. -/
@[simp] theorem collisionCount_directed (p : Bool) : (directed p).collisionCount = 0 := rfl

/-- A collided strand reports the conflicts it has, which is the length of its word. -/
@[simp] theorem collisionCount_collided (word : HoleWord) :
    (collided word).collisionCount = word.length := rfl

/-- A collided strand returns the word it carries. -/
@[simp] theorem collisionWord_collided (word : HoleWord) :
    (collided word).collisionWord = word := rfl

/-- A directed strand carries no collision word. -/
@[simp] theorem collisionWord_directed (p : Bool) : (directed p).collisionWord = [] := rfl

/-- An unoriented strand carries no collision word. -/
@[simp] theorem collisionWord_unoriented : unoriented.collisionWord = [] := rfl

end Sense

open Sense

/--
The sense of a strand from its ordered collision word and the arrow at the dart its traversal is
reported from.

A strand with no collisions is directed, and `positive` says whether its arrows run with the
reported traversal. A strand with collisions is collided and keeps the word: there is no sense to
report, since every sense would contradict the arrows somewhere.

This is the form both trace layers use, so that the case analysis is written once.
-/
def senseOf (word : HoleWord) (positive : Bool) : Sense :=
  if word.isEmpty then .directed positive else .collided word

/-- A strand is directed exactly when its collision word is empty. -/
theorem senseOf_isDirected (word : HoleWord) (positive : Bool) :
    (senseOf word positive).IsDirected ↔ word = [] := by
  unfold senseOf
  split <;> simp_all [Sense.IsDirected]

/-- A strand with no collisions reads as its signed sense. -/
theorem senseOf_zero (positive : Bool) :
    senseOf [] positive = .directed positive := by
  simp [senseOf]

/-- A strand with collisions is collided, and keeps the word. -/
theorem senseOf_pos {word : HoleWord} (h : word ≠ []) (positive : Bool) :
    senseOf word positive = .collided word := by
  simp [senseOf, h]

/-- Reading the report dart from the other end flips the sense and reverses the word: the same
joints are on the strand, so no letter changes colour. -/
theorem senseOf_flip (word : HoleWord) (positive : Bool) :
    senseOf word.reverse (!positive) = (senseOf word positive).flip := by
  cases word with
  | nil => simp [senseOf, Sense.flip]
  | cons hd tl => simp [senseOf, Sense.flip]

/-- The sense of a strand never claims to be unoriented: this function is only reached
with an oriented source in hand. -/
theorem senseOf_ne_unoriented (word : HoleWord) (positive : Bool) :
    senseOf word positive ≠ .unoriented := by
  unfold senseOf
  split <;> simp

/--
The number of recorded collision joints that lie wholly inside a strand.

Both trace layers keep their joints the same way, so this filter is written once. It counts
joints; the ordered word a strand reports comes from walking it, which is where the order lives.
-/
def collisionCountOn {α : Type*} [DecidableEq α] (joints : Finset (Finset α))
    (strand : Finset α) : ℕ :=
  (joints.filter fun joint => joint ⊆ strand).card

/-- A strand carrying no joints has no conflicts. -/
@[simp] theorem collisionCountOn_empty_joints {α : Type*} [DecidableEq α]
    (strand : Finset α) : collisionCountOn ∅ strand = 0 := by
  simp [collisionCountOn]

/--
The sense of a strand from its ordered collision word and the arrow at the dart its traversal is
reported from.

The traces supply the word they walked and the arrow they started from; the case analysis lives
here once.
-/
def Sense.ofWord (word : HoleWord) (positive : Bool) : Sense :=
  senseOf word positive

/-- A strand is directed exactly when its word is empty. -/
@[simp] theorem Sense.ofWord_isDirected (word : HoleWord) (positive : Bool) :
    (Sense.ofWord word positive).IsDirected ↔ word = [] :=
  senseOf_isDirected word positive

/-- A strand with no collisions is directed and reads as its signed sense. -/
theorem Sense.ofWord_zero (positive : Bool) :
    Sense.ofWord [] positive = .directed positive :=
  senseOf_zero positive

/-- A collided strand keeps its word. -/
theorem Sense.ofWord_word (word : HoleWord) (positive : Bool) (h : word ≠ []) :
    Sense.ofWord word positive = .collided word :=
  senseOf_pos h positive

end Neuna.Representations
