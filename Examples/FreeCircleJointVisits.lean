/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Knots.Trefoil
public import Neuna.Representations.Trace.OfCode
public import Neuna.FRED.Visitors.Print
meta import Neuna.Knots.Trefoil
meta import Neuna.Representations.Trace.OfCode
meta import Neuna.FRED.Visitors.Print

/-! Standalone demonstration of generated-circle joint visits on the right trefoil.
Run with `lake env lean --run Examples/FreeCircleJointVisits.lean`.
Crossings and ports are zero-based. Lists wrap cyclically from last joint to first.
Each circle starts at its first dart in `allDarts` order; visits are not reordered. -/

public section
open Neuna Neuna.Representations Neuna.CombinatorialMaps Neuna.FRED

/-- Print every complete FRED leaf using the existing source, traversal and joint classifiers. -/
def main : IO Unit := do
  let some ⟨n, source⟩ := TraceSource.ofDiagram trefoilRight |
    throw (IO.userError "right trefoil fixture did not import")
  let tree := FRED (LinkTrace.root source) [0, 1, 2]
  let leaves := tree.fold (fun nd => [nd]) (fun _ left right => left ++ right)
  unless leaves.length == 8 do
    throw (IO.userError s!"expected eight leaves, got {leaves.length}")
  for leaf in leaves do
    let T := leaf.trace
    IO.println (Neuna.FRED.Visitors.choiceString T.choice)
    let mut circle := 0
    for start in allDarts n do
      if repDart (T.componentOf start) = some start then
        if h : T.componentOf start ∈ freeCircleComponents T then
          let visits := T.freeCircleJointVisits start h
          let entries := visits.map fun (entry, exit) =>
            let kind := match T.visitHole entry with
              | none => "compatible"
              | some .black => "black"
              | some .white => "white"
            let sign := crossingSignWeight source.incoming entry.1
            let signed := if 0 < sign then "+" ++ toString sign else toString sign
            s!"(({entry.1.val},{entry.2.val}),({exit.1.val},{exit.2.val}))" ++
              s!"[crossing={entry.1.val},sign={signed},{kind}]"
          IO.println (s!"  circle {circle}: [" ++ String.intercalate ", " entries ++ "]")
          circle := circle + 1
        else
          throw (IO.userError "a leaf component was not a generated free circle")
