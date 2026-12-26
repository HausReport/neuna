/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

/-!
# Collision colours

A collision is a joint whose two darts point the same way, so the joint has exactly one colour:

* `black` -- both darts point into the crossing, written `●`;
* `white` -- both darts point away from it, written `○`.

A strand's collisions form a `HoleWord`, ordered by the traversal. Two operations act on a word and
must not be confused: reading the strand from its other end reverses the order and keeps every
colour, and mirroring the source interchanges the colours and keeps the order.

This module is the alphabet only; the detection lives in the trace layer, and the state a strand
carries lives in `Neuna.Representations.Sense`.
-/

@[expose] public section
namespace Neuna.Representations

/-- The colour of one collision, which is the direction the two darts of its joint share. -/
inductive Hole where
  /-- Both darts of the joint point into the crossing. -/
  | black
  /-- Both darts of the joint point away from the crossing. -/
  | white
  deriving DecidableEq, Repr

namespace Hole

/-- The colour a code writes: `●` for black, `○` for white. -/
def spell : Hole → String
  | black => "●"
  | white => "○"

/-- Mirroring the source interchanges the two colours: both arrows of a black joint point in, and
a mirror reverses both, so the joint reads white. -/
def swap : Hole → Hole
  | black => white
  | white => black

/-- Swapping twice is the identity. -/
@[simp] theorem swap_swap (h : Hole) : h.swap.swap = h := by cases h <;> rfl

/-- The two colours are different. -/
theorem black_ne_white : black ≠ white := by decide

/-- Neither colour is the other one, read the other way round. -/
theorem white_ne_black : white ≠ black := fun h => black_ne_white h.symm

end Hole

/-- A strand's collisions in traversal order: one letter per collided joint. -/
abbrev HoleWord := List Hole

namespace HoleWord

/-- The letters of a word, written with nothing between them. -/
def spell (w : HoleWord) : String := String.join (w.map Hole.spell)

/-- Mirroring the source: every letter changes colour, the order does not. -/
def swap (w : HoleWord) : HoleWord := w.map Hole.swap

/-- The number of black letters. -/
def blackCount (w : HoleWord) : Nat := (w.filter fun h => h == Hole.black).length

/-- The number of white letters. -/
def whiteCount (w : HoleWord) : Nat := (w.filter fun h => h == Hole.white).length

/-- Swapping every letter twice is the identity. -/
@[simp] theorem swap_swap (w : HoleWord) : w.swap.swap = w := by
  induction w with
  | nil => rfl
  | cons h tl ih =>
    change Hole.swap (Hole.swap h) :: (swap tl).swap = h :: tl
    rw [Hole.swap_swap, ih]

end HoleWord

end Neuna.Representations
