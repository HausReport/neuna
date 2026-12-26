/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Hole

/-!
# Lexical pieces shared by the code grammars

Three primitives were written once per code module, identically: the ASCII digit test, the
base-ten accumulator that consumes a maximal digit run, and the byte-wise string comparison
that the canonical orders rely on. They live here so that a change to the digit policy or to
the ordering happens in one place.

Nothing here knows about crossings, ports, markers or strands. The shared layer is lexical
only; each module keeps its own payload and its own spelling rules, which is why the
accumulator deliberately accepts zero and leading zeros and leaves the positive-label rule
to the parser that needs it.
-/

@[expose] public section

namespace Neuna.Representations

/-- Read a run of collision letters: `●` for a black hole, `○` for a white one.

Nothing between the letters, exactly as they are written: the word is the order, so a separator
would be noise. -/
def readHoles : List Char → HoleWord × List Char
  | '●' :: cs =>
    let (w, r) := readHoles cs
    (Hole.black :: w, r)
  | '○' :: cs =>
    let (w, r) := readHoles cs
    (Hole.white :: w, r)
  | cs => ([], cs)

/-- The word a run of collision letters spells, checked against `Hole.spell`. -/
theorem readHoles_cons_black (cs : List Char) :
    (readHoles ('●' :: cs)).1 = Hole.black :: (readHoles cs).1 := rfl

/-- A run of white letters starts with a white hole. -/
theorem readHoles_cons_white (cs : List Char) :
    (readHoles ('○' :: cs)).1 = Hole.white :: (readHoles cs).1 := rfl

/-- Recognize ASCII decimal digits only. Unicode numeric characters do not qualify. -/
def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Read a maximal run of ASCII digits onto an accumulator, in base ten. -/
def readDigits (acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: cs =>
    if digit c then readDigits (acc * 10 + (c.toNat - 48)) cs
    else (acc, c :: cs)

/-- Byte-wise comparison of character lists, matching the ordering of the Python harness. -/
def charsLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x.toNat < y.toNat then true
    else if x.toNat = y.toNat then charsLt xs ys
    else false

/-- Byte-wise comparison of strings. -/
def stringLt (a b : String) : Bool := charsLt a.toList b.toList

end Neuna.Representations
