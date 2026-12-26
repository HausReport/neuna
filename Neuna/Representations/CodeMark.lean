/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.TangleCodeIO

/-!
# The code that carries collisions

The tangle code writes the crossings a strand still has. It has no way to say that a *smoothed*
crossing leaves a collision behind, so a strand's collisions were a statistic rather than part of
the code, and two different states could print the same word.

A `Mark` is one token of a strand: either a crossing encounter (`O2-`, `U2-`, exactly as the tangle
code writes it) or a collision letter (`●` black hole, `○` white hole). A `MarkCode` is a code made
of marked words, so a strand writes its collisions *where they happen*, in traversal order:

* `[[ab]]` -- one arc, no crossings and no collisions;
* `[[a●○b]]` -- one arc whose walk meets two collisions;
* `[[a●O2-○b],[cU2-d]]` -- an arc that meets a collision, an unsmoothed crossing, then a collision;
* `[[ab],[●○]]` -- an arc and a collided free circle, whose marker is its own ordered word.

## Markers

A closed word's marker is its classification: `+` counterclockwise, `-` clockwise, its collision
word for a collided circle, `?` when the circle is known to be collided but the word was not
recorded, and nothing when no sense was supplied. `?` and `?n` are the *old* spelling; `?n` is
superseded, since a count has lost the colours that are the whole point of the word.

## What is not here

No canonical order is imposed: words are written in the order the walk produced them, so an arc
writes the boundary end it was entered at first (`[[ba]]` and `[[ab]]` are different words of
different strands). The tangle code's `printTangleCode` sorts and rotates; this surface does not,
because the traversal order is the information.
-/

@[expose] public section

namespace Neuna.Representations

open Neuna.Clean

/-- One token of a marked strand: a crossing encounter or a collision letter. -/
inductive Mark where
  /-- A visit at a crossing that is still a crossing. -/
  | encounter (e : Encounter)
  /-- A collision at a joint the trace smoothed. -/
  | hole (h : Hole)
  deriving Repr, DecidableEq

namespace Mark

/-- Spelling of one token: the encounter's own spelling, or the collision's letter. -/
def render : Mark → String
  | .encounter e => e.render
  | .hole h => h.spell

/-- The collision a token is, when it is one. -/
def hole? : Mark → Option Hole
  | .hole h => some h
  | _ => none

end Mark

/-- One word of a marked code. -/
abbrev MarkWord := CodeWord Mark

/-- A code whose words carry their collisions. -/
abbrev MarkCode := Code Mark

/-- Spelling of the payload of one marked word. -/
def MarkWord.renderPayload (ms : List Mark) : String := String.join (ms.map Mark.render)

/-- Spelling of one marked word, with its boundary ends and its marker. -/
def MarkWord.render (w : MarkWord) : String := CodeWord.renderWith Mark.render w

/-- The collisions of a marked word, in traversal order. -/
def MarkWord.holes (w : MarkWord) : HoleWord := w.payload.filterMap Mark.hole?

/-- Spelling of a marked code under the bracket rule: the outer brackets are the code, the inner
ones its words. -/
def printMarkCode (code : MarkCode) : String :=
  "[" ++ String.intercalate "," (code.map fun w => "[" ++ MarkWord.render w ++ "]") ++ "]"

/-- Parse one token of a marked payload: a collision letter or a crossing encounter. -/
def parseMark : List Char → Except String (Mark × List Char)
  | [] => .error "expected a collision letter or a crossing encounter"
  | '●' :: cs => .ok (.hole .black, cs)
  | '○' :: cs => .ok (.hole .white, cs)
  | cs@('O' :: _) => do
    let (e, r) ← TangleCodeIO.parseVisit cs
    return (.encounter e, r)
  | cs@('U' :: _) => do
    let (e, r) ← TangleCodeIO.parseVisit cs
    return (.encounter e, r)
  | _ => .error "expected a collision letter or a crossing encounter"

/-- Parse a marked payload: collisions and crossing encounters, in the order written.

Fuel is the input length, which is ample: every token consumes at least one character. -/
def parseMarkedPayload : Nat → List Char → List Mark → Except String (List Mark × List Char)
  | 0, _, _ => .error "unterminated marked payload"
  | fuel + 1, cs@(c :: _), acc =>
    if c = '●' || c = '○' || c = 'O' || c = 'U' then
      match parseMark cs with
      | .error e => .error e
      | .ok (m, rest) => parseMarkedPayload fuel rest (m :: acc)
    else .ok (acc.reverse, cs)
  | _ + 1, [], acc => .ok (acc.reverse, [])

/-- Parse one strand whose collisions are written into it.

The word is written where the marker used to be, so `[●○]` is a collided circle with two
collisions and `[?]` is a circle known to be collided whose word was not recorded. An open strand
writes its collisions between its boundary ends, in traversal order. -/
def parseMarkedStrand (cs : List Char) : Except String (MarkWord × List Char) :=
  match cs with
  | [] => .error "unexpected end of input inside a strand"
  | ']' :: rest => return (.closed Circle.unoriented [], rest)
  | '+' :: rest =>
    match rest with
    | ']' :: r' => return (.closed Circle.positive [], r')
    | _ => .error "expected ']' after a strand marker"
  | '-' :: rest =>
    match rest with
    | ']' :: r' => return (.closed Circle.negative [], r')
    | _ => .error "expected ']' after a strand marker"
  | '?' :: rest =>
    match rest with
    | ']' :: r' => return (.closed (Circle.collided []) [], r')
    | _ => .error "expected ']' after a strand marker"
  | '●' :: _ | '○' :: _ =>
    let (word, r) := readHoles cs
    match r with
    | ']' :: r' => return (.closed (Circle.collided word) [], r')
    | _ => .error "expected ']' after a collision word"
  | 'O' :: _ | 'U' :: _ => do
    let (ms, r) ← parseMarkedPayload cs.length cs []
    match r with
    | ']' :: r' => return (.closed Circle.unoriented ms, r')
    | _ => .error "expected ']' after a strand"
  | c :: _ =>
    if 97 ≤ c.toNat && c.toNat ≤ 122 then do
      let (a, r) ← TangleCodeIO.parseEnd cs
      let (ms, r') ← parseMarkedPayload r.length r []
      let (b, r'') ← TangleCodeIO.parseEnd r'
      match r'' with
      | ']' :: r''' => return (.arc a b ms, r''')
      | _ => .error "expected ']' after a strand"
    else .error "expected a boundary label or a strand marker"

/-- Parse the words of a marked code, each bracketed, until the code's closing bracket. -/
def parseMarkWords : Nat → List Char → MarkCode → Except String (MarkCode × List Char)
  | 0, _, _ => .error "word parser exhausted input bound"
  | _ + 1, [], _ => .error "unterminated code"
  | _ + 1, ']' :: rest, acc => return (acc.reverse, rest)
  | fuel + 1, ',' :: rest, acc => parseMarkWords fuel rest acc
  | fuel + 1, '[' :: rest, acc => do
    let (w, r) ← parseMarkedStrand rest
    parseMarkWords fuel r (w :: acc)
  | _ + 1, _ :: _, _ => .error "expected '[' or ']' between words"

/-- Parse a marked code: `[` word (`,` word)* `]`, each word itself bracketed. -/
def parseMarkCode (s : String) : Except String MarkCode := do
  match s.toList with
  | '[' :: rest => do
    let (code, r) ← parseMarkWords rest.length rest []
    match r with
    | [] => return code
    | _ => .error "trailing characters after a code"
  | _ => .error "expected '[' at the start of a code"

end Neuna.Representations
