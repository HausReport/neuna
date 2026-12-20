/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Bracket.Smoothing
public import Examples.exp.Trace
public import Neuna.Knots
public import Neuna.Representations.GaussCodeIO
public import Neuna.Representations.GaussDart.Basic
public import Neuna.CombinatorialMaps.GraphSearch

meta import Neuna.Bracket.Smoothing
meta import Examples.exp.Trace
meta import Neuna.Knots
meta import Neuna.Representations.GaussCodeIO
meta import Neuna.Representations.GaussDart.Basic
meta import Neuna.CombinatorialMaps.GraphSearch

/-!
# One crossing, two smoothings

Run with lake env lean --run Examples/exp/Experiment.lean [right|left|hopf|CODE] [label].
For persistent resolutions try left trace 2A 1B 3A undo 3B.
Pass a quoted signed Gauss code to try a different diagram. Labels survive smoothing.
The dart state retains the four cut ends, even when a whole circle loses its last
crossing. Its arrows are inherited. The Gauss children use Neuna's reorientation.
-/

@[expose] public section

namespace Examples.exp.Experiment

open Neuna Neuna.Bracket Neuna.CombinatorialMaps Neuna.Representations
open Neuna.Representations.GaussDart

/-- Compare cyclic over/under words up to independent reversal and reordering.
This check deliberately ignores orientation-dependent crossing signs. -/
def sameWord (x y : Component) : Bool :=
  let key := fun e : Encounter => (e.crossing, e.strand)
  let a := x.map key
  let b := y.map key
  (List.range (max 1 b.length)).any fun i => a == b.rotate i || a == b.reverse.rotate i

def sameWords : Diagram → Diagram → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys =>
    match ys.find? (sameWord x) with
    | none => false
    | some y => sameWords xs (ys.erase y)

def describe (B : BasedDiagram) (v : Fin B.n) (cs : Option (Colors B.n))
    (s : SmoothingChoice) (child : Diagram) : Except String String := do
  let t := ({} : ResolutionTrace B).push v s (by simp)
  let turn := t.passage
  let paths := t.circuits
  let words := paths.map fun xs => (xs.filter (·.1 != v)).map B.read
  unless sameWords (words ++ List.replicate B.diagram.freeCircles []) child do
    throw "Dart and Gauss component words disagree"
  let mut joins := []
  let mut conflicts := 0
  let mut shade := "uncolored"
  for i in List.range 4 do
    let d : Dart B.n := (v,i)
    let e := turn d
    -- The corner between i and i+1 belongs to the face departing at i+1.
    if e == rotate d then shade := colorName cs e
    if i < e.2.val then
      let a := B.diagram.incoming d
      let b := B.diagram.incoming e
      if a == b then conflicts := conflicts + 1
      let kind := if a != b then "in/out" else if a then "in/in" else "out/out"
      joins := s!"{i}–{e.2.val} {kind}" :: joins
  let expected := preservesTraversal (crossingSign B.diagram v) s
  unless (conflicts == 0) == expected do throw "Smoothing convention mismatch"
  let arm := if s = .a then "├─ A" else "└─ B"
  let pad := if s = .a then "│  " else "   "
  let status := if expected then "coherent" else "conflicts"
  let pathText := paths.map fun xs =>
    String.intercalate " → " (xs.map fun d =>
      if d.1 == v then s!"({d.2.val}↝{(turn d).2.val})" else dartText B d)
  let lines := [
    s!"{arm}  {← printCode child}   (components: {child.length})",
    pad ++ shade ++ " corners: " ++ String.intercalate ", " joins.reverse ++ "   " ++ status,
    pad ++ "dart circuits: " ++ String.intercalate " | " pathText,
    pad ++ "cyclic O/U words agree up to reversal and component order"]
  return String.intercalate "\n" lines

/-- Try every cut of a cyclic word, including the unique cut of an empty circle. -/
def rotations (c : Component) : List Component :=
  (List.range (max 1 c.length)).map c.rotate

/-- Undo the traversal-preserving child. A split leaves two consecutive slots.
A merge hides the seam and the position of the removed component. Try both
signs and both strand roles, then require both forward images to match. -/
def parents (a b : Diagram) (k : ℕ) : List Diagram := Id.run do
  let mut found := []
  for sign in [Sign.positive, Sign.negative] do
    let child := if sign == .positive then a else b
    for (c,i) in child.zipIdx do
      let pre := child.take i
      let post := child.drop (i+1)
      for role in [Strand.over, Strand.under] do
        let e : Encounter := ⟨k,role,sign⟩
        for x in rotations c do
          if let y :: rest := post then
            for z in rotations y do
              let d := normalize (pre ++ [e :: (x ++ e.mate :: z)] ++ rest)
              if aSmoothing? d k == some a && bSmoothing? d k == some b then
                found := d :: found
          for j in [:x.length+1] do
            for r in [:post.length+1] do
              let d := normalize (pre ++ [e :: x.take j] ++ post.take r ++
                [e.mate :: x.drop j] ++ post.drop r)
              if aSmoothing? d k == some a && bSmoothing? d k == some b then
                found := d :: found
  return found.eraseDups


/-- Coordinates in the preserving child. No surviving encounter is stored.
The second slot equals the first for a split. For a merge, seam is the
number of visits in the first component after deleting the crossing. -/
structure Cut where
  first : Encounter
  i : ℕ
  j : ℕ
  seam : ℕ
  undo₁ : ℕ
  undo₂ : ℕ

def cutInfo (D : Diagram) (k : ℕ) : Option Cut := do
  let d := normalize D
  let [(i,pos),(j,_)] := visits d k | none
  let firstWord ← d[i]?
  let e ← firstWord[pos]?
  let choice : SmoothingChoice := if e.sign == .positive then .a else .b
  let (raw,_) ← Neuna.Bracket.Internal.splice? d k choice
  let undo := fun x : Component => (x.length - componentStart x) % max 1 x.length
  let x ← raw[i]?
  let u ← if i == j then (raw[i+1]?).map undo else some 0
  return ⟨e,i,j,if i == j then 0 else firstWord.length - 1,undo x,u⟩

/-- Recover a rotation-normalized parent and replay both branches for validation. -/
def recover (a b : Diagram) (w : Cut) : Option Diagram := do
  let e := w.first
  let child := if e.sign == .positive then a else b
  let x := (← child[w.i]?).rotate w.undo₁
  let pre := child.take w.i
  let post := child.drop (w.i+1)
  let d ← if w.i == w.j then do
      let y :: rest := post | none
      pure (pre ++ [e :: (x ++ e.mate :: y.rotate w.undo₂)] ++ rest)
    else do
      guard (w.i < w.j && w.j ≤ child.length && w.seam ≤ x.length)
      let r := w.j - w.i - 1
      pure (pre ++ [e :: x.take w.seam] ++ post.take r ++
        [e.mate :: x.drop w.seam] ++ post.drop r)
  let parent := normalize d
  guard (aSmoothing? parent e.crossing == some a && bSmoothing? parent e.crossing == some b)
  return parent

def report (D : Diagram) (k : ℕ) : Except String String := do
  let some B := fromGaussCode D | throw "Invalid signed Gauss code"
  let some v := (List.finRange B.n).find? (fun w => B.label w == k)
    | throw s!"No crossing labeled {k}"
  let M := B.diagram.toMap4
  let cs := checker M
  let mut lines := [s!"Smooth crossing {k}",
    s!"Darts: label.port, clockwise from over-in 0. Free circles: {B.diagram.freeCircles}"]
  if cs.isSome then
    lines := lines ++ ["Checkerboard faces (first dart black in each graph component):"]
    for xs in cycles (facePerm M) do
      let d :: _ := xs | throw "Empty face cycle"
      lines := lines ++ ["  " ++ colorName cs d ++ "  " ++
        String.intercalate " → " (xs.map (dartText B))]
  else
    lines := lines ++ ["No checkerboard coloring. The port pairings still apply."]
  let localInfo := (List.range 4).map fun (i : ℕ) =>
    let d : Dart B.n := (v,i)
    let dir := if B.diagram.incoming d then "in" else "out"
    s!"{d.2.val} {dir} ↔ {dartText B (M.edge d)}"
  lines := lines ++ ["Cut ends: " ++ String.intercalate ",  " localInfo,
    "Parent arrows below are inherited. Gauss codes reorient as needed.",
    "Marker corners: in/in = black hole, out/out = white hole (independent of face color).",
    "Parentheses mark the two splices. Circuit arrows show trace order.",
    s!"K  {← printCode D}"]
  let some a := aSmoothing? D k | throw "A smoothing failed"
  let some b := bSmoothing? D k | throw "B smoothing failed"
  lines := lines ++ [← describe B v cs .a a, ← describe B v cs .b b]
  let some w := cutInfo D k | throw "Missing cut coordinates"
  let some restored := recover a b w | throw "Inverse failed replay"
  unless restored == normalize D do throw "Inverse returned a different parent"
  let role := if w.first.strand == .over then "O" else "U"
  let sign := if w.first.sign == .positive then "+" else "-"
  let cut := s!"{role}{k}{sign}, slots ({w.i},{w.j}), seam {w.seam}"
  lines := lines ++ [s!"Cut record: {cut}, undo rotations ({w.undo₁},{w.undo₂})",
    s!"Recovered: {← printCode restored}  ✓ both branches replayed"]
  let candidates := parents a b k
  unless candidates.contains (normalize D) do throw "Reconstruction missed the parent"
  lines := lines ++ [s!"Inverse (A, B, label {k}): {candidates.length} normalized parent code(s)"]
  for candidate in candidates do
    let mark := if candidate == normalize D then "  ← input" else ""
    let some parent := fromGaussCode candidate | throw "Invalid reconstructed code"
    let m := parent.diagram.toMap4
    let g := genus m
    let stats := s!"Faces {faceCount m}  Genus {g}  Planar {g == 0}"
    lines := lines ++ [s!"  {← printCode candidate}  {stats}{mark}"]
  return String.intercalate "\n" lines

def snapshot {B : BasedDiagram} (t : ResolutionTrace B) : String := Id.run do
  let history := t.steps.reverse.map fun (v,s) =>
    toString (B.label v) ++ (if s == .a then "A" else "B")
  let name := String.intercalate " → " ("K" :: history)
  let paths := t.circuits
  let total := paths.length + B.diagram.freeCircles
  let mut lines := [s!"{name}  (circuits {total}, free {t.freeCount})"]
  for xs in paths do
    let visits := xs.map fun d =>
      if (t.steps.lookup d.1).isSome then s!"({dartText B d}↝{(t.passage d).2.val})"
      else dartText B d
    let src := ResolutionTrace.sources B xs
    lines := lines ++ [s!"  slots {src}  " ++ String.intercalate " → " visits]
  let bad := t.defects.map fun (d,e) =>
    let kind := if B.diagram.incoming d then "in/in" else "out/out"
    s!"{dartText B d}–{e.2.val} {kind}"
  let status := if bad.isEmpty then "coherent" else String.intercalate ", " bad
  return String.intercalate "\n" (lines ++ ["  inherited arrows: " ++ status])

def traceReport (D : Diagram) (commands : List String) : Except String String := do
  let some B := fromGaussCode D | throw "Invalid signed Gauss code"
  let mut t : ResolutionTrace B := {}
  let mut lines := [s!"{← printCode D}  (original free circles: {B.diagram.freeCircles})",
    "label.port, (label.arrival↝departure). Arrows show circuit order.", snapshot t]
  for cmd in commands do
    if cmd == "undo" then
      if t.steps.isEmpty then throw "Already at root"
      t := t.undo
    else
      let some k := (cmd.dropEnd 1).toString.toNat? | throw "Expected labelA, labelB or undo"
      let s ← match cmd.back with
        | 'A' => pure SmoothingChoice.a
        | 'B' => pure SmoothingChoice.b
        | _ => throw "Expected A or B"
      t ← t.resolve k s
    lines := lines ++ [snapshot t]
  return String.intercalate "\n" lines

def run (args : List String) : Except String String := do
  let D ← match args.headD "right" with
    | "right" => pure trefoilRight
    | "left" => pure trefoilLeft
    | "hopf" => pure hopf
    | code => parseCode code
  if args[1]? == some "trace" then return ← traceReport D (args.drop 2)
  if args.length > 2 then throw "Expected one label or trace commands"
  let some k := (args[1]?.getD "1").toNat? | throw "Expected a numeric crossing label"
  report D k

end Examples.exp.Experiment

def main (args : List String) : IO Unit := do
  IO.println (← IO.ofExcept (Examples.exp.Experiment.run args))
