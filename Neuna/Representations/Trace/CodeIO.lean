/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.CodeCore
public import Neuna.Representations.GaussCode
public import Neuna.Representations.GaussCodeIO

/-!
# Tangle-trace code: parsing and printing

A trace code is the rendering of a tangle trace: a bracketed, comma-separated list of
words, one per strand of the smoothed tangle, in the same envelope as the tangle code.
An open word runs from one boundary pseudo-vertex to another and names both ends; a
closed word has no ends and so no marker, since a trace has no sense to write.  A joint
is written `k:PS`, where `k` is the crossing and `PS` the pair of ports joined, with a
leading `*` when the joint is a collision.

```
trace ::= '[' ( word ( ',' word )* )?
word  ::= '[' joint* ']'                    -- closed: no boundary ends
        | '[' end joint* end ']'            -- open: exactly two boundary ends
joint ::= '*'? number ':' port port
end   ::= label prime?
```

Tokens inside a word are separated by single spaces.  Unlike the tangle code the
grammar cannot juxtapose them: a boundary label takes a digit suffix, so `a` followed by
`1:n0s0` would read as the label `a1`.  That is the one difference from the tangle code
that the notation forces, and it is why this layer keeps its own spelling while sharing
`CodeWord`, `Code` and the `Encounter`-style payload slot.

This is the syntax layer only.  A trace code is determined by a tangle code together
with a state, `A`, `B` or untouched at each crossing, and nothing here ties a parsed
code to a `TangleTrace`; that binding is still open.  No general round-trip theorem is
proved: parsing and printing are checked against the golden traces emitted by
`book/code/r3_trace_codes.py`.  The port names `n0`, `n1`, `s0`, `s1` belong to the
standalone harness frame and are not necessarily port zero of the dart model.
-/

@[expose] public section

namespace Neuna.Representations

open Neuna.Clean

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

/-- The joint a pair of ports makes, ordered as printing expects. -/
def Joint.ofPorts (k : ℕ) (p q : PortName) (collision : Bool := false) : Joint :=
  let (first, second) := if p.rank ≤ q.rank then (p, q) else (q, p)
  ⟨k, first, second, collision⟩

/-- The pair is adjacent, so the joint is a turn and not a passage. -/
def Joint.adjacent (j : Joint) : Bool :=
  !((j.first.rank, j.second.rank) == (0, 3) || (j.first.rank, j.second.rank) == (1, 2))

/-- One word of a trace code: the shared envelope over joints. -/
abbrev TraceWord := CodeWord Joint

/-- A trace code: the words of one smoothed tangle. -/
abbrev TraceCode := Code Joint

/-- Spelling of one joint, with `*` marking a collision. -/
def Joint.render (j : Joint) : String :=
  (if j.collision then "*" else "") ++ toString j.crossing ++ ":" ++
    j.first.code ++ j.second.code

/-- Spelling of one word's content, tokens separated by single spaces.

A closed word with no joints spells as the empty string, so the word is `[]`: the bracket
is the envelope, exactly as in the tangle code, and no marker is needed to say the word is
closed. -/
def TraceWord.render : TraceWord → String
  | .arc a b js => String.intercalate " " ([End.render a] ++ js.map Joint.render ++ [End.render b])
  | .closed _ js => String.intercalate " " (js.map Joint.render)

/-- Insert a word into a list already sorted by rendered form. -/
def insertWord (w : TraceWord) : List TraceWord → List TraceWord
  | [] => [w]
  | v :: vs =>
    if stringLt (TraceWord.render w) (TraceWord.render v) then w :: v :: vs
    else v :: insertWord w vs

/-- Sort a trace code by rendered word, so that printing is canonical. -/
def canonicalOrder (code : TraceCode) : TraceCode := code.foldr insertWord []

namespace Internal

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

/-- Whitespace, as the trace code allows it between tokens. -/
def isSpaceC (c : Char) : Bool := c = ' ' || c = '\n' || c = '\r' || c = '\t'

/-- Take one atom: the characters up to the next space, bracket or comma. -/
def takeAtom : List Char → String × List Char
  | [] => ("", [])
  | c :: cs =>
    if isSpaceC c || c = '[' || c = ']' || c = ',' then ("", c :: cs)
    else
      let (a, rest) := takeAtom cs
      (String.ofList [c] ++ a, rest)

/-- Drop leading whitespace. -/
def skipSpaces : List Char → List Char
  | c :: cs => if isSpaceC c then skipSpaces cs else c :: cs
  | [] => []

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
  let j := Joint.ofPorts k p q collision
  if j.adjacent then return j
  else throw "port pair is opposite, so this is a passage and not a joint"

/-- Read a boundary end: a label with an optional prime.

A trace arc runs between two boundary pseudo-vertices, so it carries the same two bits as a
tangle code's end: the label, and whether travel opposes the dart.  The harness emits no
prime, but the grammar accepts one, because the datum exists.
-/
def parseEnd (t : String) : Except String End := do
  let cs := t.toList
  let (prime, cs) := match cs.reverse with
    | '\'' :: r => (true, r.reverse)
    | _ => (false, cs)
  match cs with
  | [] => throw "empty boundary label"
  | c :: rest =>
    if 97 ≤ c.toNat && c.toNat ≤ 122 then
      let (n, r) := readDigits 0 rest
      if r.isEmpty then return ⟨⟨c, n⟩, prime⟩
      else throw "boundary label must be a letter followed by digits"
    else throw "boundary label must start with a lowercase letter"

/-- Whether a token starts with a lowercase letter, so spells a boundary end. -/
def isEndToken (t : String) : Bool :=
  match t.toList with
  | c :: _ => 97 ≤ c.toNat && c.toNat ≤ 122
  | [] => false

/-- Read the space-separated tokens of one word, up to its closing bracket.

Fuel is the remaining input length, which is ample: every token consumes at least one
character, and the closing bracket one more.
-/
def wordTokensAux : ℕ → List Char → Except String (List String × List Char)
  | 0, _ => .error "unterminated word"
  | _ + 1, [] => .error "unterminated word, expected ']'"
  | _ + 1, ']' :: rest => return ([], rest)
  | n + 1, c :: rest =>
    if isSpaceC c then wordTokensAux n rest
    else do
      let (a, after) := takeAtom (c :: rest)
      let (ts, r) ← wordTokensAux n after
      return (a :: ts, r)

/-- Read the tokens of one word. -/
def wordTokens (cs : List Char) : Except String (List String × List Char) :=
  wordTokensAux (cs.length + 1) cs

/-- Parse the tokens of one word, without its brackets.

A word opens with a boundary end or a joint; ends come in a pair around the joints, so a
word whose first token is an end is an arc, and one whose tokens are all joints is closed.
-/
def parseWordTokens (toks : List String) : Except String TraceWord :=
  match toks with
  | [] => return .closed Circle.unoriented []
  | t :: _ =>
    if isEndToken t then
      match toks.drop 1 with
      | [] => throw "an open word needs two boundary ends"
      | _ =>
        match toks.getLast? with
        | none => throw "an open word needs two boundary ends"
        | some finish => do
          let a ← parseEnd t
          let b ← parseEnd finish
          return .arc a b (← (toks.drop 1).dropLast.mapM parseJoint)
    else return .closed Circle.unoriented (← toks.mapM parseJoint)

/-- Parse the words of a code, with fuel one more than the input length. -/
def parseWordsAux : ℕ → List Char → Except String (TraceCode × List Char)
  | 0, _ => .error "unterminated trace code"
  | _ + 1, [] => .error "unterminated trace code, expected ']'"
  | _ + 1, ']' :: rest => return ([], rest)
  | n + 1, '[' :: rest => do
    let (toks, after) ← wordTokens rest
    let w ← parseWordTokens toks
    match after with
    | ',' :: more => do
      let (ws, r) ← parseWordsAux n more
      return (w :: ws, r)
    | ']' :: r => return ([w], r)
    | _ => throw "expected ',' or ']' after a word"
  | _ + 1, _ => .error "expected '[' to start a word"

/--
Parse a trace code: a bracketed, comma-separated list of bracketed words, tokens inside a
word separated by spaces, no marker on a closed word.  The result is normalised to
canonical order; whether the input was already canonical is not reported.
-/
def parseTraceCode (text : String) : Except String TraceCode :=
  match skipSpaces text.toList with
  | '[' :: rest => do
    let (code, after) ← parseWordsAux (text.toList.length + 1) rest
    unless (skipSpaces after).isEmpty do throw "trailing characters after the trace code"
    return canonicalOrder code
  | _ => throw "a trace code starts with '['"

/-- Print a trace code in canonical order: words bracketed and comma-separated. -/
def printTraceCode (code : TraceCode) : String :=
  let words := (canonicalOrder code).map (fun w => "[" ++ TraceWord.render w ++ "]")
  "[" ++ String.intercalate "," words ++ "]"

end Neuna.Representations

