/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussCode

/-!
# Tangle-trace code: parsing and printing

A trace code is the rendering of a tangle trace: a sorted list of words, one per
strand of the smoothed tangle.  An open word runs from one boundary pseudo-vertex to
another and lists the joints along that arc; a closed word starts `(circle)`.  A joint
is written `k:PS`, where `k` is the crossing and `PS` the pair of ports joined, with a
leading `*` when the joint is a collision.  Tokens are separated by single spaces.

This is the syntax layer only.  A trace code is determined by a tangle code together
with a state, `A`, `B` or untouched at each crossing, and nothing here ties a parsed
code to a `TangleTrace`; that binding is still open.  No general round-trip theorem is
proved: parsing and printing are checked against the golden traces emitted by
`book/code/r3_trace_codes.py`.  The port names `n0`, `n1`, `s0`, `s1` belong to the
standalone harness frame and are not necessarily port zero of the dart model.
-/

@[expose] public section

namespace Neuna.Representations

/-- One of the four ports of a crossing. -/
inductive PortName where
  /-- North-west, the upper port at the left position. -/
  | n0
  /-- North-east, the upper port at the right position. -/
  | n1
  /-- South-west, the lower port at the left position. -/
  | s0
  /-- South-east, the lower port at the right position. -/
  | s1
  deriving Repr, DecidableEq

/-- Spelling of a port name. -/
def PortName.code : PortName → String
  | .n0 => "n0"
  | .n1 => "n1"
  | .s0 => "s0"
  | .s1 => "s1"

/-- Position of a port name in the canonical order used for printing. -/
def PortName.rank : PortName → Nat
  | .n0 => 0
  | .n1 => 1
  | .s0 => 2
  | .s1 => 3

/-- One joint along a strand: a crossing, the two ports joined, and whether it collides.

The pair is stored in canonical order so that printing is deterministic.  The four
legal pairs are the four adjacent ones, `n0s0`, `n1s1`, `n0n1` and `s0s1`; the two
opposite pairs are passages, not joints.
-/
structure Joint where
  /-- Crossing label. -/
  crossing : ℕ
  /-- Lower-ranked port of the pair. -/
  first : PortName
  /-- Higher-ranked port of the pair. -/
  second : PortName
  /-- Whether the two darts at the joint agree, making the joint a collision. -/
  collision : Bool
  deriving Repr, DecidableEq

/-- The pair is adjacent, so the joint is a turn and not a passage. -/
def Joint.adjacent (j : Joint) : Bool :=
  !((j.first.rank, j.second.rank) == (0, 3) || (j.first.rank, j.second.rank) == (1, 2))

/-- One word of a trace code. -/
inductive Word where
  /-- An open strand: a start boundary label, the joints along it, and an end label. -/
  | arc (start : String) (joints : List Joint) (finish : String)
  /-- A closed strand, written `(circle)` followed by its joints. -/
  | circle (joints : List Joint)
  deriving Repr, DecidableEq

/-- A trace code: the words of one smoothed tangle. -/
abbrev TraceCode := List Word

/-- Spelling of one joint, with `*` marking a collision. -/
def Joint.render (j : Joint) : String :=
  (if j.collision then "*" else "") ++ toString j.crossing ++ ":" ++
    j.first.code ++ j.second.code

/-- Spelling of one word. -/
def Word.render : Word → String
  | .arc s js f =>
    if js.isEmpty then s ++ " - " ++ f
    else s ++ " " ++ String.intercalate " " (js.map Joint.render) ++ " - " ++ f
  | .circle js =>
    if js.isEmpty then "(circle)"
    else "(circle)" ++ " " ++ String.intercalate " " (js.map Joint.render)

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

/-- Insert a word into a list already sorted by rendered form. -/
def insertWord (w : Word) : List Word → List Word
  | [] => [w]
  | v :: vs =>
    if stringLt (Word.render w) (Word.render v) then w :: v :: vs
    else v :: insertWord w vs

/-- Sort a trace code by rendered word, so that printing is canonical. -/
def canonicalOrder (code : TraceCode) : TraceCode := code.foldr insertWord []

namespace Internal

/-- Read a maximal run of ASCII digits onto an accumulator. -/
def readDigits (acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: cs =>
    if 48 ≤ c.toNat && c.toNat ≤ 57 then readDigits (acc * 10 + (c.toNat - 48)) cs
    else (acc, c :: cs)

/-- Read a positive crossing label: ASCII digits with a non-zero first digit. -/
def parseCrossingLabel : List Char → Except String (ℕ × List Char)
  | [] => .error "expected a positive crossing label"
  | c :: cs =>
    if 49 ≤ c.toNat && c.toNat ≤ 57 then
      return readDigits (c.toNat - 48) cs
    else .error "expected a positive crossing label"

/-- Read one port name. -/
def parsePort : List Char → Except String (PortName × List Char)
  | a :: b :: rest =>
    match a, b with
    | 'n', '0' => return (.n0, rest)
    | 'n', '1' => return (.n1, rest)
    | 's', '0' => return (.s0, rest)
    | 's', '1' => return (.s1, rest)
    | _, _ => .error "expected a port name n0, n1, s0 or s1"
  | _ => .error "expected a port name n0, n1, s0 or s1"

end Internal

/-- Read a boundary label: a lowercase letter followed by optional digits. -/
def parseLabel (s : String) : Except String String :=
  match s.toList with
  | [] => .error "empty boundary label"
  | c :: rest =>
    if 97 ≤ c.toNat && c.toNat ≤ 122 then
      if rest.all (fun d => 48 ≤ d.toNat && d.toNat ≤ 57) then return s
      else .error "boundary label must be a letter followed by digits"
    else .error "boundary label must start with a lowercase letter"

/-- Parse one joint token, canonicalising the port pair and rejecting opposite pairs. -/
def parseJoint (t : String) : Except String Joint := do
  let cs := t.toList
  let (collision, cs) := match cs with
    | '*' :: r => (true, r)
    | _ => (false, cs)
  let (k, cs) ← Internal.parseCrossingLabel cs
  let cs ← match cs with
    | ':' :: r => pure r
    | _ => throw "expected ':' between crossing and port pair"
  let (p, cs) ← Internal.parsePort cs
  let (q, cs) ← Internal.parsePort cs
  unless cs.isEmpty do throw "trailing characters in a joint"
  let (first, second) := if p.rank ≤ q.rank then (p, q) else (q, p)
  let j : Joint := ⟨k, first, second, collision⟩
  if j.adjacent then return j
  else throw "port pair is opposite, so this is a passage and not a joint"

namespace Internal

/-- Split a token list at the `-` separating joints from the closing label. -/
def splitDash : List String → List String × List String
  | [] => ([], [])
  | "-" :: rest => ([], rest)
  | x :: xs =>
    let (a, b) := splitDash xs
    (x :: a, b)

end Internal

/-- Parse one line of a trace code into a word. -/
def parseWord (toks : List String) : Except String Word :=
  match toks with
  | [] => .error "empty trace line"
  | "(circle)" :: rest => return .circle (← rest.mapM parseJoint)
  | s :: rest => do
    let _ ← parseLabel s
    match Internal.splitDash rest with
    | (js, [f]) => do
      let _ ← parseLabel f
      return .arc s (← js.mapM parseJoint) f
    | (_, []) => throw "missing end label after '-'"
    | _ => throw "expected exactly one boundary label after '-'"

/--
Parse a trace code: one word per line, whitespace-separated tokens, `-` before the
closing boundary label of an open word.  Blank lines are ignored.  The result is
normalised to canonical order; whether the input was already canonical is not reported.
-/
def parseTraceCode (text : String) : Except String TraceCode := do
  let lines := (text.splitOn "\n").filter (fun l => !l.isEmpty)
  let words ← lines.mapM (fun l =>
    parseWord ((l.splitOn " ").filter (fun t => !t.isEmpty)))
  return canonicalOrder words

/-- Print a trace code, one word per line, in canonical order. -/
def printTraceCode (code : TraceCode) : String :=
  String.intercalate "\n" ((canonicalOrder code).map Word.render)

end Neuna.Representations
