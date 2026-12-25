/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.StrandSense

/-!
# The envelope a code word shares

A word is one strand of a code: either an arc between two boundary ends, or a closed strand
that carries its sense as a marker. The envelope is what says whether the diagram has a
boundary, and in the model that is the `Fin m` summand of `Tangle`'s darts -- the
pseudo-vertices at the edge of the disk. A link diagram has none, so all its words are
closed.

The payload is what a crossing contributes, which a link and a tangle share (`Encounter`),
while a state code writes the smoothing instead (`Joint`). Keeping the envelope parametric
in the payload is what lets one `Code` shape carry all of them: the differences go into the
payload and into a validity predicate, not into another grammar.

The name is `CodeWord` rather than `Word` because the trace code already uses `Word` for its
line-oriented spelling; that one becomes `CodeWord Joint` if its envelope is ever unified.
-/

@[expose] public section

namespace Neuna.Representations

/-- A boundary label: one lowercase letter and an optional digit suffix. -/
structure Label where
  /-- The letter. -/
  letter : Char
  /-- The digit suffix, zero when absent. -/
  suffix : Nat
  deriving Repr, DecidableEq

/-- Spelling of a boundary label. -/
def Label.render (l : Label) : String :=
  if l.suffix = 0 then String.ofList [l.letter]
  else String.ofList [l.letter] ++ toString l.suffix

/-- One end of an open strand: a boundary label, and whether travel opposes its dart. -/
structure End where
  /-- Boundary label. -/
  label : Label
  /-- Whether travel at this end is against the dart. -/
  primed : Bool
  deriving Repr, DecidableEq

/-- Spelling of a strand end. -/
def End.render (e : End) : String :=
  Label.render e.label ++ (if e.primed then "'" else "")

/--
One word of a code: one strand.

A crossing-free circle is a closed word with no payload.  Its marker says what sense it
carries: `+` or `-` for a sense, nothing at all when none was supplied, and `?` when its
arrows conflict.  `Marker` is the shared spelling both layers write.

`arc` carries a boundary end at each side; `closed` has none, and the model's counterpart is
the absence of the `Fin m` pseudo-vertex summand.
-/
inductive CodeWord (α : Type) where
  /-- An open strand between two boundary ends. -/
  | arc (start finish : End) (payload : List α)
  /-- A closed strand: no boundary ends, so its sense is written by a marker. -/
  | closed (marker : Marker) (payload : List α)
  deriving Repr, DecidableEq

/-- A code: the words of one diagram or state. -/
abbrev Code (α : Type) := List (CodeWord α)

/-- The crossings a word carries, in traversal order. -/
def CodeWord.payload : CodeWord α → List α
  | .arc _ _ xs => xs
  | .closed _ xs => xs

/-- The marker a word carries; a strand with ends has no sense of its own to write. -/
def CodeWord.marker : CodeWord α → Marker
  | .arc _ _ _ => .bare
  | .closed m _ => m

/-- Whether the word is closed, so whether the diagram has no boundary at this strand. -/
def CodeWord.isClosed : CodeWord α → Bool
  | .arc _ _ _ => false
  | .closed _ _ => true

/-- A word with no boundary ends and no marker: what a link component is. -/
def CodeWord.closedBare (xs : List α) : CodeWord α := .closed .bare xs

/-- A bare closed word carries exactly the payload it was given. -/
theorem CodeWord.closedBare_payload (xs : List α) : (closedBare xs).payload = xs := rfl

/-- Spelling of a word, using its stored order and the payload's own spelling. -/
def CodeWord.renderWith (render : α → String) : CodeWord α → String
  | .arc a b xs => End.render a ++ String.join (xs.map render) ++ End.render b
  | .closed m xs => Marker.text m ++ String.join (xs.map render)

end Neuna.Representations
