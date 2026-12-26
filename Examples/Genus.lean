/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.GraphComponents
import Neuna.Clean.OrientedDiagram



/-!
# Small maps distinguishing Euler characteristic from planarity
-/

open Neuna.Clean

namespace Examples.Genus

open Neuna.CombinatorialMaps Neuna.Representations

example : (OrientedDiagram.unlink 1).componentCount = 1 := by simp
example : IsPlanar (OrientedDiagram.unlink 1).toMap4 := isPlanar_empty _

/-- When every edge is a loop, the graph components are exactly the vertices. -/
public theorem graphComponentCount_of_loops (M : Map4 n) (h : ∀ d, (M.edge d).1 = d.1) :
    graphComponentCount M = n := by
  let e : GraphComponent M ≃ Fin n :=
    { toFun := Quot.lift Prod.fst (by
        rintro d a (rfl | rfl)
        · exact (h d).symm
        · rfl)
      invFun := vertexComponent M
      left_inv := fun q => Quot.inductionOn q (vertexComponent_dart M)
      right_inv := fun v => by rw [vertexComponent_dart M (v, 0)] }
  rw [graphComponentCount, Nat.card_congr e, Nat.card_fin]

example : IsPlanar (adjacentAMap 2) := by
  rw [isPlanar_iff_faceCount, graphComponentCount_of_loops _ (fun _ => rfl)]
  decide

example : totalGenus (oppositeMap 1) = 1 := by
  rw [totalGenus_eq, graphComponentCount_of_loops _ (fun _ => rfl)]
  decide

private def mixedEdge (d : Dart 2) := if d.1 = 0 then adjacentA d else opposite d

private theorem mixed_involutive : Function.Involutive mixedEdge := by
  intro d
  by_cases h : d.1 = 0
  · simpa [mixedEdge, adjacentA, h] using adjacentA_involutive d
  · simpa [mixedEdge, opposite, h] using opposite_involutive d

/-- A spherical vertex and a toroidal vertex, with no edges between them. -/
private def mixed : Map4 2 where
  edge := mixed_involutive.toPerm
  edge_involutive := mixed_involutive
  edge_no_fixed d := by
    change mixedEdge d ≠ d
    unfold mixedEdge
    split
    · exact adjacentA_no_fixed d
    · exact opposite_no_fixed d

example : eulerChar mixed = 2 ∧ totalGenus mixed = 1 ∧ ¬ IsPlanar mixed := by
  have hk : graphComponentCount mixed = 2 := by
    apply graphComponentCount_of_loops
    intro d
    change (mixedEdge d).1 = d.1
    unfold mixedEdge
    split <;> rfl
  have he : eulerChar mixed = 2 := by decide
  have hg := eulerChar_add_twice_genus mixed
  rw [IsPlanar]
  omega

end Examples.Genus
