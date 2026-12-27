/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Checkerboard
public import Neuna.Representations.OrientedDiagramIO
public meta import Neuna.CombinatorialMaps.Checkerboard
public meta import Neuna.Representations.OrientedDiagramIO

/-!
# Checkerboard regressions

One map with no checkerboard, proved by the completeness of the search, and the trefoil's own
colouring, with the crossing bit read off it. Nothing here is a theorem about alternating
diagrams; it is the finite behaviour of `Map4.checkerboard?` on the small maps the rest of the
library uses.
-/

@[expose] public section
namespace Tests.Checkerboard

open Neuna.Clean Neuna.CombinatorialMaps

/-- One crossing whose passages close on themselves. Its single face lies on both sides of both
arcs, so no assignment gives adjacent faces different colours. -/
def loopPair : Map4 1 where
  edge := oppositePerm 1
  edge_involutive := opposite_involutive
  edge_no_fixed := opposite_no_fixed

/-- That map really is uncolourable, and the search is what reports it. -/
theorem loopPair_no_checkerboard : ¬ ∃ c, IsCheckerboard loopPair c :=
  (loopPair.checkerboard?_none_iff (interiorDarts 1) (by decide)).mp (by decide)

-- The trefoil is colourable, and an alternating diagram has one crossing bit for all its
-- crossings: here the sectors at ports `1` and `3` are black everywhere.
#guard match OrientedDiagram.parsePlane "[O1+U2+O3+U1+O2+U3+]" with
  | .ok ⟨_, d⟩ =>
    match h : d.toMap4.checkerboard? (interiorDarts _) with
    | some c =>
      let k : d.toMap4.Checkerboard := ⟨c, d.toMap4.checkerboard?_valid h⟩
      faceCount d.toMap4 == 5 && (List.finRange _).all fun v => !k.blackEven v
    | none => false
  | .error _ => false

-- Reading the same colouring sector by sector: neighbouring sectors differ, opposite sectors
-- agree, and complementing twice returns the original crossing bit.
#guard match OrientedDiagram.parsePlane "[O1+U2+O3+U1+O2+U3+]" with
  | .ok ⟨_, d⟩ =>
    match h : d.toMap4.checkerboard? (interiorDarts _) with
    | some c =>
      let k : d.toMap4.Checkerboard := ⟨c, d.toMap4.checkerboard?_valid h⟩
      (List.finRange _).all fun v => (k.sectorBlack v 0 != k.sectorBlack v 1) &&
        (k.sectorBlack v 0 == k.sectorBlack v 2) &&
        (k.complement.complement.blackEven v == k.blackEven v)
    | none => false
  | .error _ => false

end Tests.Checkerboard
