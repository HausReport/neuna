/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Bracket.Smoothing
public import Neuna.Representations.GaussDart.Basic
public import Neuna.CombinatorialMaps.Face

/-! Reversible local resolutions on the fixed darts of an imported diagram. -/

@[expose] public section

namespace Examples.exp.Experiment

open Neuna Neuna.Bracket Neuna.CombinatorialMaps Neuna.Representations
open Neuna.Representations.GaussDart

variable {n : ℕ}

def darts (n : ℕ) : List (Dart n) :=
  (List.finRange n).flatMap fun v => (List.range 4).map fun i => (v, i)

def cycles (p : Equiv.Perm (Dart n)) : List (List (Dart n)) :=
  (Traversal.starts p (4*n) [] (darts n)).map fun d =>
    Traversal.bounded p d (4*n) d

abbrev Colors (n : ℕ) := List (Dart n × Bool)

/-- Color the face on the left of each outgoing dart. Propagate equality along
face cycles and inequality across edges. Seed each disconnected piece separately. -/
def checker (M : Map4 n) : Option (Colors n) := Id.run do
  let mut colors : Colors n := []
  let mut todo : List (Dart n × Bool) := []
  for d in darts n do
    if (colors.lookup d).isSome then continue
    todo := [(d, true)]
    -- Each newly visited dart schedules two checks, plus one initial seed.
    for _ in [:8*n+1] do
      let (x, c) :: rest := todo | break
      todo := rest
      if let some old := colors.lookup x then
        if old != c then return none
      else
        colors := (x,c) :: colors
        todo := (faceNext M x,c) :: (M.edge x,!c) :: todo
    if !todo.isEmpty then return none
  for d in darts n do
    let some c := colors.lookup d | return none
    if colors.lookup (faceNext M d) != some c || colors.lookup (M.edge d) != some (!c) then
      return none
  return some colors

def colorName (cs : Option (Colors n)) (d : Dart n) : String :=
  match cs.bind (·.lookup d) with
  | some true => "black"
  | some false => "white"
  | none => "uncolored"

def dartText (B : BasedDiagram) (d : Dart B.n) : String :=
  s!"{B.label d.1}.{d.2.val}"

/-- Keep one of the two directions around each circuit. The local pairing
takes every arrival to the corresponding arrival on the reverse circuit. -/
def trails (M : Map4 n) (turn : Equiv.Perm (Dart n)) : List (List (Dart n)) := Id.run do
  let mut seen := []
  let mut result := []
  for xs in cycles (turn.trans M.edge) do
    if xs.any (fun d => seen.contains d) then continue
    result := xs :: result
    seen := xs.map turn ++ seen
  return result.reverse


/-- The root retains edge mates, cyclic orders, arrows, overpasses and component slots.
History is newest first. Only the passage through a resolved vertex changes. -/
structure ResolutionTrace (B : BasedDiagram) where
  steps : List (Fin B.n × SmoothingChoice) := []
  unique : (steps.map Prod.fst).Nodup := by exact List.nodup_nil

namespace ResolutionTrace

variable {B : BasedDiagram}

def push (t : ResolutionTrace B) (v : Fin B.n) (s : SmoothingChoice)
    (fresh : v ∉ t.steps.map Prod.fst) : ResolutionTrace B :=
  ⟨(v,s) :: t.steps, List.nodup_cons.mpr ⟨fresh, t.unique⟩⟩

def resolve (t : ResolutionTrace B) (k : ℕ) (s : SmoothingChoice) :
    Except String (ResolutionTrace B) := do
  let some v := (List.finRange B.n).find? (fun w => B.label w == k)
    | throw s!"No crossing labeled {k}"
  if h : v ∈ t.steps.map Prod.fst then throw s!"Already resolved crossing {k}"
  else return t.push v s h

def undo (t : ResolutionTrace B) : ResolutionTrace B :=
  ⟨t.steps.tail, by
    have h := t.unique
    cases he : t.steps with
    | nil => exact List.nodup_nil
    | cons x xs =>
      rw [he, List.map_cons] at h
      exact (List.nodup_cons.mp h).2⟩

@[simp] theorem undo_push (t : ResolutionTrace B) (v : Fin B.n) (s : SmoothingChoice)
    (fresh : v ∉ t.steps.map Prod.fst) : (t.push v s fresh).undo = t := rfl

/-- In an over-even frame A pairs 01 and 23. A quarter-turn exchanges the pairings. -/
def passage (t : ResolutionTrace B) : Equiv.Perm (Dart B.n) :=
  let turn : Dart B.n → Dart B.n := fun d =>
    match t.steps.lookup d.1 with
    | none => opposite d
    | some s => if (s == .a) == B.diagram.over d.1 then adjacentA d else adjacentB d
  have inv : Function.Involutive turn := by
    rintro ⟨w,i⟩
    cases h : t.steps.lookup w with
    | none => simp [turn, h, opposite]; ring_nf; norm_num; decide
    | some s =>
      cases s <;> cases g : B.diagram.over w <;>
        simp [turn, h, g, adjacentA, adjacentB]
  inv.toPerm

def circuits (t : ResolutionTrace B) : List (List (Dart B.n)) :=
  trails B.diagram.toMap4 t.passage

/-- Original zero-based component slots supplying edges to this circuit.
For a valid imported code the label and over/under role identify one encounter,
even if we now traverse that edge against its arrow. Empty slots have no darts. -/
def sources (B : BasedDiagram) (xs : List (Dart B.n)) : List ℕ :=
  B.toGaussCode.zipIdx.filterMap fun (word,i) =>
    if xs.any (fun d => word.contains (B.read d)) then some i else none

/-- Include both original empty slots and circuits with no remaining crossing. -/
def freeCount (t : ResolutionTrace B) : ℕ :=
  B.diagram.freeCircles + (t.circuits.filter fun xs =>
    xs.all fun d => (t.steps.lookup d.1).isSome).length

/-- Each defective join once, with the original incoming bits still accessible. -/
def defects (t : ResolutionTrace B) : List (Dart B.n × Dart B.n) :=
  (darts B.n).filterMap fun d =>
    let e := t.passage d
    if d.2.val < e.2.val && B.diagram.incoming d == B.diagram.incoming e then
      some (d,e)
    else none

end ResolutionTrace
end Examples.exp.Experiment
