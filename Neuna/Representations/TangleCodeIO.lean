/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussCode
public import Neuna.Representations.StrandSense

/-!
# Tangle code: parsing and printing

The tangle code of `docs/tangle-code-grammar.md`: a bracketed, comma-separated list of
strands, with no whitespace.

```
tangle   ::= '[' ( strand ( ',' strand )* )? ']'
strand   ::= '[' end crossing* end ']'      -- open: exactly two boundary ends
           | '[' marker? crossing* ']'      -- closed: no boundary ends
end      ::= label prime?
label    ::= [a-z] [0-9]*
crossing ::= ( 'O' | 'U' ) number sign
```

A closed strand's marker is one of `+`, `-`, `?` or absent. The absent spelling says no sense
was supplied; `?` says the circle's arrows conflict, so it has no sense to write. Both read
as `StrandSense` values, and the two are not the same value.

A prime means travel at that end opposes the dart's arrow, so an open strand can be read
from either end and the primes absorb the reversal.  A closed strand has no ends to
prime, so its direction is recorded by a `+`/`-` marker, or left unrecorded; that marker
is absolute data, which is why a closed strand is canonicalised by rotation and never by
reversal.

Canonical form: an open strand starts at the earlier end in the label order, a closed
strand takes the least rotation of its crossing sequence, and strands are sorted by kind
and then by position.  The parser accepts non-canonical input and normalises it;
canonicity is not a precondition for parsing.

This is the syntax layer only.  Port assignment and the construction of a dart map are
not here: see the spec, where the port convention is stated and its round-trip property
is recorded as unproved.
-/

@[expose] public section

namespace Neuna.Representations

/-- A boundary label: one lowercase letter and an optional digit suffix. -/
structure Label where
  /-- The letter. -/
  letter : Char
  /-- The digit suffix, zero when absent. -/
  suffix : ℕ
  deriving Repr, DecidableEq

namespace TangleCodeIO

/-- Position of a label in the label order `a, b, …, z, a1, b1, …, z1, a2, …`. -/
def Label.position (l : Label) : ℕ := l.suffix * 26 + (l.letter.toNat - 97)

/-- The boundary index of a labelled end.

Labels run clockwise from `a` while `Fin (2m)` indices run counterclockwise, so position
`p` sits at index `2m - p`, with `a` at index zero.  This is the bridge `docs/tangles.md`
warns about: the Python sibling project rotates its boundary array to start at the
smallest non-negative angle, which puts a different label at index zero.
-/
def boundaryIndex (m : ℕ) (l : Label) : ℕ := (2 * m - Label.position l) % (2 * m)

/-- A label among the first `2m` yields an index below `2m`. -/
theorem boundaryIndex_lt {m : ℕ} (hm : 0 < m) (l : Label) : boundaryIndex m l < 2 * m :=
  Nat.mod_lt _ (Nat.mul_pos (by decide) hm)

/-- Read a maximal run of ASCII digits onto an accumulator. -/
def readDigits (acc : ℕ) : List Char → ℕ × List Char
  | [] => (acc, [])
  | c :: cs =>
    if 48 ≤ c.toNat && c.toNat ≤ 57 then readDigits (acc * 10 + (c.toNat - 48)) cs
    else (acc, c :: cs)

/-- Byte-wise comparison of character lists, matching the ordering used elsewhere. -/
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

end TangleCodeIO

/-- One end of an open strand: a boundary label, and whether travel opposes its dart. -/
structure End where
  /-- Boundary label. -/
  label : Label
  /-- Whether travel at this end is against the dart. -/
  primed : Bool
  deriving Repr, DecidableEq

/-- One crossing visit: over or under, the crossing, and the crossing sign. -/
structure Visit where
  /-- Whether the strand passes over. -/
  over : Bool
  /-- Crossing label. -/
  crossing : ℕ
  /-- The crossing sign, `true` for `+`. -/
  sign : Bool
  deriving Repr, DecidableEq

/-- One strand of a tangle code.

A crossing-free circle is a closed strand with no visits.  Its marker says what sense it
carries: `+` or `-` for a sense, nothing at all when none was supplied, and `?` when its
arrows conflict.  The decoration's `StrandSense` is what says which, and `Marker` is the
shared spelling both layers write.
-/
inductive TangleStrand where
  /-- An open strand between two boundary ends. -/
  | open (start finish : End) (visits : List Visit)
  /-- A closed strand: no boundary ends, so its sense is written by a marker. -/
  | closed (marker : Marker) (visits : List Visit)
  deriving Repr, DecidableEq

/-- A tangle code: the strands of one tangle. -/
abbrev TangleCode := List TangleStrand

namespace TangleCodeIO

/-- Spelling of a boundary label. -/
def Label.render (l : Label) : String :=
  if l.suffix = 0 then String.ofList [l.letter]
  else String.ofList [l.letter] ++ toString l.suffix

/-- Spelling of a strand end. -/
def End.render (e : End) : String :=
  Label.render e.label ++ (if e.primed then "'" else "")

/-- Spelling of one crossing visit. -/
def Visit.render (v : Visit) : String :=
  (if v.over then "O" else "U") ++ toString v.crossing ++ (if v.sign then "+" else "-")

/-- Spelling of a list of visits. -/
def renderVisits (vs : List Visit) : String := String.join (vs.map Visit.render)

/-- Spelling of a strand, using its stored order. -/
def TangleStrand.render : TangleStrand → String
  | .open a b vs => End.render a ++ renderVisits vs ++ End.render b
  | .closed m vs => Marker.text m ++ renderVisits vs

/-- Number of boundary ends of a strand. -/
def TangleStrand.endCount : TangleStrand → ℕ
  | .open _ _ _ => 2
  | .closed _ _ => 0

/-- The boundary ends of a code. -/
def endsOf (code : TangleCode) : List End :=
  code.flatMap fun s => match s with
    | .open a b _ => [a, b]
    | .closed _ _ => []

/-- Every crossing visit of a code. -/
def visitsOf (code : TangleCode) : List Visit :=
  code.flatMap fun s => match s with
    | .open _ _ vs => vs
    | .closed _ vs => vs

/-- Rotate a list left by `n`, keeping its length. -/
def rotate (n : ℕ) (l : List Visit) : List Visit := l.drop n ++ l.take n

/-- The lexicographically least rotation of a closed strand's crossing sequence. -/
def leastRotation (vs : List Visit) : List Visit :=
  match vs with
  | [] => []
  | _ =>
    (List.range vs.length).foldl
      (fun best n =>
        let r := rotate n vs
        if stringLt (renderVisits r) (renderVisits best) then r else best)
      vs

/-- Canonical form of one strand. -/
def canonicalStrand : TangleStrand → TangleStrand
  | .open a b vs =>
    if Label.position b.label < Label.position a.label then
      .open ⟨b.label, !b.primed⟩ ⟨a.label, !a.primed⟩ vs.reverse
    else .open a b vs
  | .closed m vs => .closed m (leastRotation vs)

/-- Kind rank used for sorting: open, then closed with visits, then crossing-free. -/
def kindRank : TangleStrand → ℕ
  | .open _ _ _ => 0
  | .closed _ vs => if vs.isEmpty then 2 else 1

/-- Comparison of strands in canonical order. -/
def strandLt (a b : TangleStrand) : Bool :=
  if kindRank a ≠ kindRank b then kindRank a < kindRank b
  else
    match a, b with
    | .open s _ _, .open t _ _ => Label.position s.label < Label.position t.label
    | _, _ => stringLt (TangleStrand.render a) (TangleStrand.render b)

/-- Insert a strand into a list already sorted by `strandLt`. -/
def insertStrand (s : TangleStrand) : List TangleStrand → List TangleStrand
  | [] => [s]
  | t :: ts => if strandLt s t then s :: t :: ts else t :: insertStrand s ts

/-- Canonical form of a code: normalise each strand, then sort. -/
def canonicalOrder (code : TangleCode) : TangleCode :=
  (code.map canonicalStrand).foldr insertStrand []

/-- Parse one boundary label. -/
def parseLabel : List Char → Except String (Label × List Char)
  | [] => .error "expected a boundary label"
  | c :: cs =>
    if 97 ≤ c.toNat && c.toNat ≤ 122 then
      match cs with
      | '0' :: _ => .error "leading zero in a boundary label suffix"
      | _ =>
        let (n, r) := readDigits 0 cs
        return (⟨c, n⟩, r)
    else .error "boundary labels start with a lowercase letter"

/-- Parse one strand end, with its optional prime. -/
def parseEnd (cs : List Char) : Except String (End × List Char) := do
    let (l, r) ← parseLabel cs
    match r with
    | '\'' :: r' => return (⟨l, true⟩, r')
    | _ => return (⟨l, false⟩, r)

/-- Parse one crossing visit. -/
def parseVisit : List Char → Except String (Visit × List Char)
  | [] => .error "expected a crossing visit"
  | c :: cs =>
    if c = 'O' || c = 'U' then
      match cs with
      | [] => .error "expected a crossing label"
      | d :: ds =>
        if 49 ≤ d.toNat && d.toNat ≤ 57 then
          let (n, r) := readDigits (d.toNat - 48) ds
          match r with
          | '+' :: r' => return (⟨c = 'O', n, true⟩, r')
          | '-' :: r' => return (⟨c = 'O', n, false⟩, r')
          | _ => .error "expected a sign after a crossing label"
        else .error "crossing labels are positive with no leading zeros"
    else .error "expected a crossing visit"

/-- Parse a run of crossing visits, accumulating in reverse.

Fuel is the input length, which is ample: every visit consumes at least three
characters.
-/
def parseVisitsAux :
    ℕ → List Char → List Visit → Except String (List Visit × List Char)
  | 0, _, _ => .error "unterminated crossing run"
  | n + 1, cs@(c :: _), acc =>
    if c = 'O' || c = 'U' then
      match parseVisit cs with
      | .error e => .error e
      | .ok (v, rest) => parseVisitsAux n rest (v :: acc)
    else .ok (acc.reverse, cs)
  | _ + 1, [], acc => .ok (acc.reverse, [])

/-- Parse a run of zero or more crossing visits. -/
def parseVisits (cs : List Char) : Except String (List Visit × List Char) :=
  parseVisitsAux (cs.length + 1) cs []

/-- Parse one strand, consuming its closing bracket. -/
def parseStrand (cs : List Char) : Except String (TangleStrand × List Char) :=
  match cs with
  | [] => .error "unexpected end of input inside a strand"
  | ']' :: rest => return (.closed .bare [], rest)
  | '+' :: rest => do
    let (vs, r) ← parseVisits rest
    match r with
    | ']' :: r' => return (.closed .plus vs, r')
    | _ => .error "expected ']' after a strand"
  | '-' :: rest => do
    let (vs, r) ← parseVisits rest
    match r with
    | ']' :: r' => return (.closed .minus vs, r')
    | _ => .error "expected ']' after a strand"
  | '?' :: rest => do
    let (vs, r) ← parseVisits rest
    match r with
    | ']' :: r' => return (.closed .collided vs, r')
    | _ => .error "expected ']' after a strand"
  | 'O' :: _ | 'U' :: _ => do
    let (vs, r) ← parseVisits cs
    match r with
    | ']' :: r' => return (.closed .bare vs, r')
    | _ => .error "expected ']' after a strand"
  | c :: _ =>
    if 97 ≤ c.toNat && c.toNat ≤ 122 then do
      let (a, r) ← parseEnd cs
      let (vs, r') ← parseVisits r
      let (b, r'') ← parseEnd r'
      match r'' with
      | ']' :: r''' => return (.open a b vs, r''')
      | _ => .error "expected ']' after a strand"
    else .error "unexpected character at the start of a strand"

/-- Parse the strand list, with fuel one more than the input length. -/
def parseStrandsAux : ℕ → List Char → Except String (TangleCode × List Char)
  | 0, _ => .error "unterminated strand list"
  | _ + 1, ']' :: rest => return ([], rest)
  | n + 1, '[' :: rest =>
    match parseStrand rest with
    | .error e => .error e
    | .ok (s, rest') =>
      match rest' with
      | ',' :: more =>
        match parseStrandsAux n more with
        | .error e => .error e
        | .ok (ss, r) => .ok (s :: ss, r)
      | ']' :: r => .ok ([s], r)
      | _ => .error "expected ',' or ']' after a strand"
  | _ + 1, _ => .error "a strand starts with '['"

/-- Parse the list of strands inside the outer brackets. -/
def parseStrands (cs : List Char) : Except String (TangleCode × List Char) :=
  parseStrandsAux (cs.length + 1) cs

/-- Structural validity: boundary labels and crossing visits.

This is the analogue of `WellFormed` for the knot code.  Realizability on the disk is
not checked, and is not a condition on a code.
-/
def check (code : TangleCode) : Except String Unit := do
  code.forM fun s => match s with
    | .open a b _ =>
      if a.label = b.label then
        throw "a strand's two ends are the same boundary vertex"
      else if a.primed ≠ b.primed then
        throw "the primes at the two ends of a strand must agree"
      else pure ()
    | .closed _ _ => pure ()
  let labels := (endsOf code).map End.label
  if labels.eraseDups.length ≠ labels.length then
    throw "a boundary label occurs more than once in the code"
  if labels.length % 2 ≠ 0 then
    throw "the number of boundary ends is odd"
  let k := labels.length
  labels.forM fun l =>
    if TangleCodeIO.Label.position l < k then pure ()
    else throw "boundary labels are not the first ones in the label order"
  ((visitsOf code).map Visit.crossing).eraseDups.forM fun c => do
    let g := (visitsOf code).filter (fun v => v.crossing = c)
    if g.length ≠ 2 then
      throw s!"crossing {c} occurs {g.length} times, expected twice"
    if (g.filter (fun v => v.over)).length ≠ 1 then
      throw s!"crossing {c} does not have one over and one under visit"
    if (g.map Visit.sign).eraseDups.length ≠ 1 then
      throw s!"crossing {c} has inconsistent signs"

end TangleCodeIO

/--
Parse a tangle code and return it in canonical form.  Structurally invalid codes are
rejected; non-canonical ones are accepted and normalised.
-/
def parseTangleCode (text : String) : Except String TangleCode := do
  let (code, rest) ← match text.toList with
    | '[' :: cs => TangleCodeIO.parseStrands cs
    | _ => throw "a tangle code starts with '['"
  unless rest.isEmpty do throw "trailing text after the closing bracket"
  TangleCodeIO.check code
  return TangleCodeIO.canonicalOrder code

/-- Print a tangle code in canonical form. -/
def printTangleCode (code : TangleCode) : String :=
  "[" ++ String.intercalate ","
    ((TangleCodeIO.canonicalOrder code).map
      (fun s => "[" ++ TangleCodeIO.TangleStrand.render s ++ "]")) ++ "]"

end Neuna.Representations
