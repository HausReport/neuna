/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Sense
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Circles

A circle is an unknot with no crossings. It has no darts, no crossing structure and no boundary, so
the only thing left to record is its orientation state, and that is all this module records.

A circle is in exactly one of four states:

* `unoriented` — nothing supplied a sense;
* positive — orientation `+1`;
* negative — orientation `-1`;
* `collided word` — an ordered inherited conflict decoration, with no directed sense reported.
  Its word length is the number of recorded occurrences; the permitted empty word records none.

These original circles have no darts. Their inherited letters are not smoothing-generated
joints of a containing trace. `collisionSum` and `collisionMultiset` account for the decorations
without inventing dart incidences. The empty collided word is retained for the `?` marker; it
remains distinct from `unoriented`, despite both having recorded count zero.

This is the single implementation. It keeps the parts that were useful in the older records: the
four-state sense with a collision word (`Sense`), the optional label
(`FreeCircleDecoration`), and the code spelling `+` / `-` / `?` / nothing (`Marker`).

## What is not here

Placement — which circle lies inside which — is not recorded. No existing representation records
it, and adding a field before the input language can express the difference would be guessing.
Containment, nesting and the plane regions of a set of circles are open.
-/

@[expose] public section

namespace Neuna.Clean

open Neuna.Representations

/-- A crossing-free unknot: a label and an orientation state, and nothing else. -/
structure Circle where
  /-- A name, when one is known. A circle's position in a list remains its identity. -/
  label : Option String := none
  /-- The orientation state; `unoriented` when nothing supplied one. -/
  sense : Neuna.Representations.Sense := .unoriented
  deriving DecidableEq, Repr

namespace Circle

/-- The circle with no orientation recorded. -/
def unoriented : Circle := {}

/-- A positively oriented circle, orientation `+1`. -/
def positive : Circle := ⟨none, .directed true⟩

/-- A negatively oriented circle, orientation `-1`. -/
def negative : Circle := ⟨none, .directed false⟩

/-- A circle whose arrows conflict at the joints the word records, in order. -/
def collided (word : HoleWord) : Circle := ⟨none, .collided word⟩

/-- A circle carries a sense exactly when its state is directed. -/
abbrev IsDirected (c : Circle) : Prop := c.sense.IsDirected

instance (c : Circle) : Decidable c.IsDirected := inferInstance

/-- The signed reading: `+1`, `-1`, or `0` when no sense is reported. -/
def signed (c : Circle) : ℤ := c.sense.toInt

/-- Recorded inherited conflict occurrences, zero unless the state is `collided`.
The length is not a count of newly created smoothing joints. -/
def collisionCount (c : Circle) : Nat := c.sense.collisionCount

/-- One inherited collision-word length per original circle, including zero entries.
These are decorations without source darts, not smoothing-generated joints. -/
def collisionMultiset (circles : List Circle) : Multiset Nat :=
  (circles.map collisionCount : List Nat)

/-- Inherited collision occurrences recorded by a list of original circles. -/
def collisionSum (circles : List Circle) : Nat := (collisionMultiset circles).sum

/-- Every original circle contributes exactly one entry, even if its word is empty. -/
@[simp] theorem collisionMultiset_card (circles : List Circle) :
    (collisionMultiset circles).card = circles.length := by
  simp [collisionMultiset]

/-- The ordered conflict word, empty unless the state is `collided`. -/
def collisionWord (c : Circle) : HoleWord := c.sense.collisionWord

/-- Whether the circle reports the positive sense. -/
def isPositive (c : Circle) : Bool := c.sense.toOption == some true

/-- Whether the circle reports the negative sense. -/
def isNegative (c : Circle) : Bool := c.sense.toOption == some false

/-- The code spelling: `+` counterclockwise, `-` clockwise, the ordered conflict word
(`●○●`) for a collided circle, and nothing for an unoriented one. A collided word is the whole
record, so this spelling is lossless: the letters say how many conflicts there are and in which
order, which `?` and `?n` could not. -/
def spell (c : Circle) : String :=
  match c.sense with
  | .unoriented => ""
  | .collided [] => "?"
  | .collided word => HoleWord.spell word
  | .directed true => "+"
  | .directed false => "-"

/-- The circle a code supplies: an optional direction bit and an optional conflict word. A word
wins over a direction, because a collided circle has no sense to report. -/
def ofCode (dir : Option Bool) (collisions : Option HoleWord) : Circle :=
  match collisions with
  | some word => collided word
  | none =>
    match dir with
    | some true => positive
    | some false => negative
    | none => unoriented

/-- Mirroring a circle reverses its sense and interchanges its conflict colours: a black hole's
two arrows point in, and a mirror reverses both, so it reads white. The order is untouched. -/
def flip (c : Circle) : Circle :=
  match c.sense with
  | .directed b => ⟨c.label, .directed (!b)⟩
  | .collided word => ⟨c.label, .collided (HoleWord.swap word)⟩
  | _ => c

/-- Flipping twice is the identity. -/
@[simp] theorem flip_flip (c : Circle) : c.flip.flip = c := by
  cases c with
  | mk label sense =>
    cases sense with
    | unoriented => rfl
    | collided word =>
      simp only [flip]
      exact congrArg (fun s => Circle.mk label (.collided s)) (HoleWord.swap_swap word)
    | directed b => cases b <;> rfl

/-- The four spellings a code can write. -/
@[simp] theorem spell_unoriented : spell unoriented = "" := rfl

/-- A positive circle spells `+`. -/
@[simp] theorem spell_positive : spell positive = "+" := rfl

/-- A negative circle spells `-`. -/
@[simp] theorem spell_negative : spell negative = "-" := rfl

/-- Every circle is in one of the four states. -/
theorem sense_cases (c : Circle) :
    c.sense = .unoriented ∨ c.sense = .directed true ∨ c.sense = .directed false
      ∨ ∃ k, c.sense = .collided k := by
  cases c.sense with
  | unoriented => exact Or.inl rfl
  | collided k => exact Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))
  | directed b => cases b with
    | true => exact Or.inr (Or.inl rfl)
    | false => exact Or.inr (Or.inr (Or.inl rfl))

/-- A directed circle signs as `+1` or `-1`, never as anything else. -/
@[simp] theorem signed_positive : signed positive = 1 := rfl

/-- The negative circle signs as `-1`. -/
@[simp] theorem signed_negative : signed negative = -1 := rfl

/-- An unoriented circle signs as `0`. -/
@[simp] theorem signed_unoriented : signed unoriented = 0 := rfl

/-- A collided circle reports its conflicts and no sign. -/
@[simp] theorem collisionCount_collided (word : HoleWord) :
    collisionCount (collided word) = word.length := rfl

/-- A collided circle keeps its ordered word. -/
@[simp] theorem collisionWord_collided (word : HoleWord) :
    collisionWord (collided word) = word := rfl

/-- Mirroring a collided circle interchanges the colours of its word and keeps the order. -/
@[simp] theorem flip_collided (word : HoleWord) :
    (collided word).flip = collided (HoleWord.swap word) := rfl

end Circle

/-- `n` circles with no label and no sense: the shape a bare circle count used to have. -/
def Circle.ofCount (n : Nat) : List Circle := List.replicate n .unoriented

/-- The number of circles in a list. -/
def Circle.count (cs : List Circle) : Nat := cs.length

end Neuna.Clean
