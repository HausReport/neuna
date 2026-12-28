/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Clean.Circle

public import Neuna.Representations.CodeCore
public import Neuna.Representations.LabelHistory
public import Lean.Data.Json
public import Lean.Data.Json.Parser

/-!
# Checked Gauss-code text and state JSON interchange

The compact encounter grammar uses ASCII `O` or `U`, a positive decimal label
without leading zeros, and `+` or `-`. Single components and outer component lists
are accepted; whitespace and trailing text are rejected. `[]` denotes one empty
circle. Successful parsing and printing normalize cyclic starts without relabeling
or changing component order. Input-derived bounds make the text parsers total.

State JSON has exactly `code` and `max_label_used`. The saved ceiling is required
in JSON and may exceed all surviving labels; standalone code parsing can instead
default it to the largest present label. Structural validity and ceiling bounds
are checked, but planar realization and historical allocation traces are not.

External text should use the string decoders. `strictJson` first rejects fractional
and exponent numeric tokens outside strings, then uses the pinned native parser,
which rejects duplicate decoded keys and trailing input. Parsed-tree decoders
cannot recover token spelling or keys already collapsed upstream. Native JSON
operations have runtime guards, not universal formal parser/serialization proofs.
-/

@[expose] public section

namespace Neuna.Representations

open Neuna.Clean
open Lean


/--
Parse encounters through a closing component bracket, returning the component
and remaining text. The opening bracket is already consumed. Visits use
`O`/`U`, a positive decimal label without leading zeros, then `+`/`-`.
The recursion bound counts encounters and is derived from input length by
public callers. Exhaustion, missing delimiters, or bad encounter syntax
returns an error; global crossing validity is checked only after parsing.
-/
def Internal.component : Nat → List Char → Except String (Component × List Char)
  | 0, _ => .error "component parser exhausted input bound"
  | _+1, [] => .error "unterminated component"
  | _+1, ']' :: cs => .ok ([],cs)
  | fuel+1, p :: cs => do
    let strand ← if p == 'O' then pure Strand.over else if p == 'U' then pure Strand.under
      else throw "expected O or U encounter"
    let first ← match cs with | c :: _ => pure c | [] => throw "missing crossing label"
    unless '1' ≤ first && first ≤ '9' do throw "expected positive ASCII label without leading zeros"
    let (n, rest) := readDigits 0 cs
    let (sign, tail) ← match rest with
      | '+' :: tail => pure (Sign.positive, tail)
      | '-' :: tail => pure (Sign.negative, tail)
      | _ => throw "expected crossing sign"
    let (others, remaining) ← Internal.component fuel tail
    return (⟨n,strand,sign⟩ :: others, remaining)

/--
Parse the bracketed component list after the outer opening bracket, requiring
the final outer bracket and complete consumption. Each recursive component
consumes the supplied input-derived bound. Syntax/bound errors return
`Except.error`; normalization and global crossing checks belong to `parseCode`.
-/
def Internal.components : Nat → List Char → Except String Diagram
  | 0, _ => .error "diagram parser exhausted input bound"
  | fuel+1, '[' :: cs => do
    let (c, rest) ← Internal.component (cs.length+1) cs
    match rest with
    | [']'] => return [c]
    | ',' :: tail => return c :: (← Internal.components fuel tail)
    | _ => throw "expected component separator or outer closing bracket"
  | _, _ => .error "expected bracketed component"

/--
Parse a compact signed Gauss code and return its rotation-normalized diagram.
Accepts a single component such as `[O1+U1+]` or an outer component list such
as `[[O1+U1+],[]]`; `[]` denotes one empty component. Whitespace, bare visits,
non-ASCII encounter syntax, zero/leading-zero labels, trailing text, and
structurally invalid crossings return an error. Parser bounds come from
input length; callers supply no fuel. No geometric-realizability test occurs.
-/
def parseCode (text : String) : Except String Diagram := do
  let chars := text.toList
  let D ← match chars with
    | '[' :: '[' :: rest => Internal.components (chars.length+1) ('[' :: rest)
    | '[' :: rest => do
      let (c, tail) ← Internal.component (chars.length+1) rest
      unless tail.isEmpty do throw "unexpected trailing code text"
      pure [c]
    | _ => throw "expected bracketed code"
  unless wellFormedCheck D do throw "invalid crossing multiplicity, passage, sign or label"
  return normalize D

/--
Render one raw encounter as `O`/`U`, its decimal label, and its sign.
This formatter alone permits invalid labels and does not check mate consistency.
-/
def Internal.encounterText (e : Encounter) : String :=
  (if e.strand == .over then "O" else "U") ++ toString e.crossing ++
    (if e.sign == .positive then "+" else "-")

/--
Validate and rotation-normalize a diagram, then print compact Gauss syntax.

The outer brackets are the code and the inner ones are its components, always: a one-component
diagram is `[[O1+U2+…]]`, not `[O1+U2+…]`. A knot is a link with one component and gets the same
treatment, so the printed form never distinguishes the two. Empty circles are retained.
Malformed diagrams return an error. Surviving labels, component order, and traversal orientation
are not changed.
-/
def printCode (D : Diagram) : Except String String := do
  unless wellFormedCheck D do throw "cannot print malformed diagram"
  let parts := (normalize D).map (fun c => "[" ++ String.join (c.map Internal.encounterText) ++ "]")
  return "[" ++ String.intercalate "," parts ++ "]"

/--
Parse and normalize a code, then attach the given allocation ceiling.
When absent, the ceiling defaults to the largest present label, or zero for
crossing-free data. Reject parse errors and ceilings below any present label.
An explicitly larger ceiling is retained; actual past allocations are not reconstructed.
-/
def parseCodeState (text : String) (ceiling : Option Nat := none) : Except String DiagramState := do
  let D ← parseCode text
  let S : DiagramState := ⟨D, ceiling.getD ((labels D).foldl max 0)⟩
  unless stateWellFormedCheck S do throw "allocation ceiling is below a present crossing label"
  return S

/--
Require a JSON object to have exactly the supplied field names, independent
of key order, returning an error on type mismatch or unknown/missing fields.
Callers supply a list without duplicates. This parsed-tree check cannot
recover duplicate keys that an upstream constructor has already discarded.
-/
def requireFields (j : Json) (fields : List String) : Except String Unit := do
  let obj ← j.getObj?
  let keys := obj.toList.map Prod.fst
  unless keys.length == fields.length && fields.all (fun k => keys.contains k) do
    throw s!"expected exactly fields: {String.intercalate ", " fields}"

/--
Decode a parsed JSON number with zero exponent and nonnegative mantissa.
Reject booleans, strings, negative values, and other node types. Lexically
floating tokens can normalize to the same `JsonNumber` as integers, so this
check alone cannot enforce integer spelling; use `strictJson` for external text.
-/
def jsonNat (j : Json) : Except String Nat := do
  match j with
  | .num n =>
    unless n.exponent == 0 && n.mantissa ≥ 0 do throw "expected nonnegative integer"
    return n.mantissa.toNat
  | _ => throw "expected integer, not boolean, string or other value"

/--
Scan characters while tracking string, escape, and numeric-token context.
Reject decimal points or exponent markers following a numeric prefix outside
strings. End of input succeeds even with unclosed strings: this helper only
restricts number spelling, leaving all JSON grammar checks to `Json.parse`.
-/
def Internal.integerTokens : List Char → Bool → Bool → Bool → Except String Unit
  | [], _, _, _ => .ok ()
  | c :: cs, quoted, escaped, numeric =>
    if quoted then
      if escaped then Internal.integerTokens cs true false false
      else if c == '\\' then Internal.integerTokens cs true true false
      else if c == '"' then integerTokens cs false false false
      else integerTokens cs true false false
    else if c == '"' then Internal.integerTokens cs true false false
    else if numeric && (c == '.' || c == 'e' || c == 'E') then
      .error "fractional and exponent numeric tokens are prohibited"
    else Internal.integerTokens cs false false (digit c || c == '-')

/--
Reject fractional/exponent numeric spelling outside JSON strings, respecting
quotes and escapes. A successful scan does not mean the text is valid JSON;
combine it with parsing through `strictJson`. Negative zero is not rejected.
-/
def validateIntegerTokens (text : String) : Except String Unit :=
  Internal.integerTokens text.toList false false false

/--
Apply the integer-token restriction and then the pinned native JSON parser.
Returns errors for lexical/grammar defects, duplicate decoded object keys,
non-JSON numeric constants, and trailing input. Strings may contain decimal
or exponent-looking text. Schema and semantic checks remain the caller's job;
this wrapper has runtime regressions rather than a universal parser proof.
-/
def strictJson (text : String) : Except String Json := do
  validateIntegerTokens text
  Json.parse text

/--
Decode exactly `{code, max_label_used}` from an existing JSON tree.
Require a code string, an admissible natural-number node, valid crossing
data, and a ceiling bounding present labels; normalize cyclic starts.
Unknown/missing fields or invalid data return errors. This entry point
cannot check lexical distinctions already lost by earlier JSON parsing.
-/
def stateFromJson (j : Json) : Except String DiagramState := do
  requireFields j ["code", "max_label_used"]
  let code ← (← j.getObjVal? "code").getStr?
  let ceiling ← jsonNat (← j.getObjVal? "max_label_used")
  parseCodeState code (some ceiling)

/--
Validate a state and encode exactly `code` and `max_label_used`, printing the
code in rotation-normalized form. Invalid diagrams or undersized ceilings
return errors. A larger historical ceiling is retained explicitly.
-/
def stateToJson (S : DiagramState) : Except String Json := do
  unless stateWellFormedCheck S do throw "cannot serialize invalid diagram state"
  let code ← printCode S.diagram
  return Json.mkObj [("code", .str code), ("max_label_used", toJson S.maxLabelUsed)]

/--
Strict external-text state decoder: validate integer token spelling, parse
JSON, then apply `stateFromJson`. Schema, syntax, and state failures return
`Except.error`; success normalizes only cyclic starting points.
-/
def stateFromJsonString (s : String) : Except String DiagramState := do
  stateFromJson (← strictJson s)

/--
Serialize a valid state as compact JSON through the checked tree encoder.
Propagate state/printing errors without emitting a partial string. This pure
function performs no filesystem operations.
-/
def stateToJsonString (S : DiagramState) : Except String String := do
  return (← stateToJson S).compress
/--
Parse a component through its closing bracket, also reporting a crossing-free component's
marker.  `[+]` is counterclockwise, `[-]` clockwise, `[?]` a circle whose arrows conflict,
and `[]` a circle with no recorded sense.
Encounter syntax is as in `Internal.component`; the two parsers share it in spirit but
are kept separate so that the undirected entry point keeps rejecting markers it could not
represent.
-/
def Internal.componentD :
    Nat → List Char → Except String (Component × List Circle × List Char)
  | 0, _ => .error "component parser exhausted input bound"
  | _+1, [] => .error "unterminated component"
  | _+1, ']' :: cs => .ok ([], [Circle.unoriented], cs)
  | _+1, '+' :: ']' :: cs => .ok ([], [Circle.positive], cs)
  | _+1, '-' :: ']' :: cs => .ok ([], [Circle.negative], cs)
  | _+1, '?' :: ']' :: cs => .ok ([], [Circle.collided []], cs)
  | _+1, '?' :: _ :: _ =>
    throw "a counted conflict is superseded by its word: write the letters ● and ○ in order"
  | _+1, cs@('●' :: _) | _+1, cs@('○' :: _) => do
    let (word, rest) := readHoles cs
    match rest with
    | ']' :: cs' => .ok ([], [Circle.collided word], cs')
    | _ => throw "expected closing bracket after a collision word"
  | fuel+1, p :: cs => do
    let strand ← if p == 'O' then pure Strand.over else if p == 'U' then pure Strand.under
      else throw "expected O or U encounter"
    let first ← match cs with | c :: _ => pure c | [] => throw "missing crossing label"
    unless '1' ≤ first && first ≤ '9' do
      throw "expected positive ASCII label without leading zeros"
    let (n, rest) := readDigits 0 cs
    let (sign, tail) ← match rest with
      | '+' :: tail => pure (Sign.positive, tail)
      | '-' :: tail => pure (Sign.negative, tail)
      | _ => throw "expected crossing sign"
    let (others, dirs, remaining) ← Internal.componentD fuel tail
    unless dirs.all (fun c => c == Circle.unoriented) do
      throw "circle markers belong only to crossing-free components"
    return (⟨n,strand,sign⟩ :: others, [], remaining)

/-- Parse a bracketed component list, collecting circle directions in order. -/
def Internal.componentsD :
    Nat → List Char → Except String (List Component × List Circle)
  | 0, _ => .error "diagram parser exhausted input bound"
  | fuel+1, '[' :: cs => do
    let (c, ds, rest) ← Internal.componentD (cs.length+1) cs
    match rest with
    | [']'] => return ([c], ds)
    | ',' :: tail => do
      let (cs', dirs) ← Internal.componentsD fuel tail
      return (c :: cs', ds ++ dirs)
    | _ => throw "expected component separator or outer closing bracket"
  | _, _ => .error "expected bracketed component"

/-- Parse and validate directed code without rotating its written component starts.
Importers that attach metadata to the first written encounter need this order; the
ordinary `parseDirectedCode` still normalizes the resulting encounter lists. -/
def Internal.parseDirectedCodeInOrder (text : String) : Except String DirectedDiagram := do
  let chars := text.toList
  let (D, dirs) ← match chars with
    | '[' :: '[' :: rest => Internal.componentsD (chars.length+1) ('[' :: rest)
    | '[' :: rest => do
      let (c, ds, tail) ← Internal.componentD (chars.length+1) rest
      unless tail.isEmpty do throw "unexpected trailing code text"
      pure ([c], ds)
    | _ => throw "expected bracketed code"
  unless wellFormedCheck D do throw "invalid crossing multiplicity, passage, sign or label"
  return ⟨D, dirs⟩

/--
Parse a compact signed Gauss code together with the markers of its crossing-free
components.  Accepts everything `parseCode` accepts, and additionally `[+]`, `[-]` and `[?]`
as markers on isolated circles.  A `?` records that the circle's arrows conflict, not how
many times; the code has nowhere to write a count.  Structural validity is checked as in
`parseCode`; planar realization is not.
-/
def parseDirectedCode (text : String) : Except String DirectedDiagram := do
  let code ← Internal.parseDirectedCodeInOrder text
  return { code with diagram := normalize code.diagram }

/-- Render components, consuming one marker per crossing-free component. -/
def Internal.renderComponents :
    List Component → List Circle → Except String (List String)
  | [], [] => .ok []
  | [], _ :: _ => throw "circle markers exceed crossing-free components"
  | c :: cs, ds =>
    if c.isEmpty then
      match ds with
      | [] => throw "missing circle marker"
      | d :: ds' =>
        return ("[" ++ Circle.spell d ++ "]") :: (← Internal.renderComponents cs ds')
    else
      return ("[" ++ String.join (c.map Internal.encounterText) ++ "]") ::
        (← Internal.renderComponents cs ds)

/--
Validate and print a directed diagram, writing `[+]` and `[-]` for directed isolated
circles, `[?]` for a circle whose arrows conflict, and `[]` for one with no recorded sense.
A marker count that does not match the number of crossing-free components is refused.
-/
def printDirectedCode (D : DirectedDiagram) : Except String String := do
  unless wellFormedCheck D.diagram do throw "cannot print malformed diagram"
  unless D.dirs.length == freeCircleCount D.diagram do
    throw "circle direction count does not match crossing-free components"
  let parts ← Internal.renderComponents (normalize D.diagram) D.dirs
  return if parts.length == 1 then String.join parts
    else "[" ++ String.intercalate "," parts ++ "]"

end Neuna.Representations
