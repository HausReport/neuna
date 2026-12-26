/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Examples.Tangles
public import Tests.FiniteFixtures
public import Neuna.Representations.GaussDart.Basic
public import Neuna.Representations.Tangle.Sign
public import Neuna.Representations.Trace.Counts
public meta import Neuna.Representations.Trace.Counts
import all Examples.Tangles
import all Tests.FiniteFixtures
import all Mathlib.Data.List.Defs
import all Mathlib.Data.List.Perm.Basic

/-! Finite tangle regressions checked in the kernel against Python observations. -/
public section
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close
namespace Tests.Tangle
open Neuna.CombinatorialMaps Neuna.Representations

theorem arc_original_strand_component_count :
    Examples.Tangles.Arc.original.strandComponentCount = 1 := by decide +kernel
theorem arc_original_graph_component_count :
    Examples.Tangles.Arc.original.graphComponentCount = 1 := by decide +kernel
theorem arc_original_collision_count :
    Examples.Tangles.Arc.original.collisionCount = 0 := by decide +kernel
theorem arc_original_open_component_count :
    Examples.Tangles.Arc.original.openComponentCount = 1 := by decide +kernel
theorem arc_original_closed_component_count :
    Examples.Tangles.Arc.original.closedComponentCount = 0 := by decide +kernel
theorem arc_original_collision_multiset : Examples.Tangles.Arc.original.collisionMultiset =
    (([0] : List Nat) : Multiset Nat) := by decide +kernel
theorem arc_original_boundary_blocks : Examples.Tangles.Arc.original.boundaryBlocks =
    ({{0, 1}} : Finset (Finset (Fin 2))) := by decide +kernel

theorem crossing_original_strand_component_count :
    Examples.Tangles.Crossing.original.strandComponentCount = 2 := by decide +kernel
theorem crossing_original_graph_component_count :
    Examples.Tangles.Crossing.original.graphComponentCount = 1 := by decide +kernel
theorem crossing_original_collision_count :
    Examples.Tangles.Crossing.original.collisionCount = 0 := by decide +kernel
theorem crossing_original_open_component_count :
    Examples.Tangles.Crossing.original.openComponentCount = 2 := by decide +kernel
theorem crossing_original_closed_component_count :
    Examples.Tangles.Crossing.original.closedComponentCount = 0 := by decide +kernel
theorem crossing_original_collision_multiset :
    Examples.Tangles.Crossing.original.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide +kernel
theorem crossing_original_boundary_blocks : Examples.Tangles.Crossing.original.boundaryBlocks =
    ({{1, 3}, {0, 2}} : Finset (Finset (Fin 4))) := by decide +kernel

theorem crossing_smoothed_a_strand_component_count :
    Examples.Tangles.Crossing.smoothedA.strandComponentCount = 2 := by decide +kernel
theorem crossing_smoothed_a_graph_component_count :
    Examples.Tangles.Crossing.smoothedA.graphComponentCount = 2 := by decide +kernel
theorem crossing_smoothed_a_collision_count :
    Examples.Tangles.Crossing.smoothedA.collisionCount = 2 := by decide +kernel
theorem crossing_smoothed_a_open_component_count :
    Examples.Tangles.Crossing.smoothedA.openComponentCount = 2 := by decide +kernel
theorem crossing_smoothed_a_closed_component_count :
    Examples.Tangles.Crossing.smoothedA.closedComponentCount = 0 := by decide +kernel
theorem crossing_smoothed_a_collision_multiset :
    Examples.Tangles.Crossing.smoothedA.collisionMultiset =
    (([1, 1] : List Nat) : Multiset Nat) := by decide +kernel
theorem crossing_smoothed_a_boundary_blocks : Examples.Tangles.Crossing.smoothedA.boundaryBlocks =
    ({{2, 3}, {0, 1}} : Finset (Finset (Fin 4))) := by decide +kernel

theorem crossing_smoothed_b_strand_component_count :
    Examples.Tangles.Crossing.smoothedB.strandComponentCount = 2 := by decide +kernel
theorem crossing_smoothed_b_graph_component_count :
    Examples.Tangles.Crossing.smoothedB.graphComponentCount = 2 := by decide +kernel
theorem crossing_smoothed_b_collision_count :
    Examples.Tangles.Crossing.smoothedB.collisionCount = 0 := by decide +kernel
theorem crossing_smoothed_b_open_component_count :
    Examples.Tangles.Crossing.smoothedB.openComponentCount = 2 := by decide +kernel
theorem crossing_smoothed_b_closed_component_count :
    Examples.Tangles.Crossing.smoothedB.closedComponentCount = 0 := by decide +kernel
theorem crossing_smoothed_b_collision_multiset :
    Examples.Tangles.Crossing.smoothedB.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide +kernel
theorem crossing_smoothed_b_boundary_blocks : Examples.Tangles.Crossing.smoothedB.boundaryBlocks =
    ({{0, 3}, {1, 2}} : Finset (Finset (Fin 4))) := by decide +kernel

theorem curl_original_strand_component_count :
    Examples.Tangles.Curl.original.strandComponentCount = 1 := by decide +kernel
theorem curl_original_graph_component_count :
    Examples.Tangles.Curl.original.graphComponentCount = 1 := by decide +kernel
theorem curl_original_collision_count :
    Examples.Tangles.Curl.original.collisionCount = 0 := by decide +kernel
theorem curl_original_open_component_count :
    Examples.Tangles.Curl.original.openComponentCount = 1 := by decide +kernel
theorem curl_original_closed_component_count :
    Examples.Tangles.Curl.original.closedComponentCount = 0 := by decide +kernel
theorem curl_original_collision_multiset : Examples.Tangles.Curl.original.collisionMultiset =
    (([0] : List Nat) : Multiset Nat) := by decide +kernel
theorem curl_original_boundary_blocks : Examples.Tangles.Curl.original.boundaryBlocks =
    ({{0, 1}} : Finset (Finset (Fin 2))) := by decide +kernel

theorem curl_smoothed_a_strand_component_count :
    Examples.Tangles.Curl.smoothedA.strandComponentCount = 2 := by decide +kernel
theorem curl_smoothed_a_graph_component_count :
    Examples.Tangles.Curl.smoothedA.graphComponentCount = 2 := by decide +kernel
theorem curl_smoothed_a_collision_count :
    Examples.Tangles.Curl.smoothedA.collisionCount = 0 := by decide +kernel
theorem curl_smoothed_a_open_component_count :
    Examples.Tangles.Curl.smoothedA.openComponentCount = 1 := by decide +kernel
theorem curl_smoothed_a_closed_component_count :
    Examples.Tangles.Curl.smoothedA.closedComponentCount = 1 := by decide +kernel
theorem curl_smoothed_a_collision_multiset : Examples.Tangles.Curl.smoothedA.collisionMultiset =
    (([0, 0] : List Nat) : Multiset Nat) := by decide +kernel
theorem curl_smoothed_a_boundary_blocks : Examples.Tangles.Curl.smoothedA.boundaryBlocks =
    ({{0, 1}} : Finset (Finset (Fin 2))) := by decide +kernel

theorem curl_smoothed_b_strand_component_count :
    Examples.Tangles.Curl.smoothedB.strandComponentCount = 1 := by decide +kernel
theorem curl_smoothed_b_graph_component_count :
    Examples.Tangles.Curl.smoothedB.graphComponentCount = 1 := by decide +kernel
theorem curl_smoothed_b_collision_count :
    Examples.Tangles.Curl.smoothedB.collisionCount = 2 := by decide +kernel
theorem curl_smoothed_b_open_component_count :
    Examples.Tangles.Curl.smoothedB.openComponentCount = 1 := by decide +kernel
theorem curl_smoothed_b_closed_component_count :
    Examples.Tangles.Curl.smoothedB.closedComponentCount = 0 := by decide +kernel
theorem curl_smoothed_b_collision_multiset : Examples.Tangles.Curl.smoothedB.collisionMultiset =
    (([2] : List Nat) : Multiset Nat) := by decide +kernel
theorem curl_smoothed_b_boundary_blocks : Examples.Tangles.Curl.smoothedB.boundaryBlocks =
    ({{0, 1}} : Finset (Finset (Fin 2))) := by decide +kernel

/-- Two opposite boundary arcs interlace in the prescribed cyclic order. -/
def interlacedEdge : TangleDart 0 2 → TangleDart 0 2
  | .inl d => Fin.elim0 d.1
  | .inr b => match b.val with
    | 0 => .inr 2
    | 1 => .inr 3
    | 2 => .inr 0
    | _ => .inr 1

/-- A valid raw involution can still fail the disk condition. -/
def interlacedMap : TangleMap 0 2 where
  edge := {
    toFun := interlacedEdge
    invFun := interlacedEdge
    left_inv := by decide
    right_inv := by decide }
  edge_involutive := by change ∀ d, interlacedEdge (interlacedEdge d) = d; decide
  edge_no_fixed := by decide

theorem interlaced_not_disk_planar : ¬ interlacedMap.IsDiskPlanar := by decide +kernel

theorem arc_walk_stops :
    (Examples.Tangles.Arc.original.walkPrefix 4 (.inr 0)).endedAtBoundary = true := by decide

theorem arc_walk_endpoints :
    (Examples.Tangles.Arc.original.walkPrefix 4 (.inr 0)).darts = [.inr 0, .inr 1] := by
  decide

theorem crossing_strand_enters_disk :
    Examples.Tangles.Crossing.diagram.strandEntersDisk 0 = true := by decide

/-! ### Polyak's `Ω3a` tangle

The three strand walks, the boundary arrows and the sign data. These pin the
example against the drawing it came from; they are not move-invariance claims. -/

/-- `d → 2 → 1 → a`, over at both crossings. -/
theorem r3a_high_walk_d_to_a :
    (Examples.Tangles.R3aHigh.original.walkPrefix 3 (.inr 3)).darts =
      [.inr 3, .inl (1, 0), .inl (1, 2), .inl (0, 0), .inl (0, 2), .inr 0] := by
  decide

/-- `b → 1 → 3 → e`, under at 1 and over at 3. -/
theorem r3a_high_walk_b_to_e :
    (Examples.Tangles.R3aHigh.original.walkPrefix 3 (.inr 5)).darts =
      [.inr 5, .inl (0, 3), .inl (0, 1), .inl (2, 2), .inl (2, 0), .inr 2] := by
  decide

/-- `f → 3 → 2 → c`, under at both crossings. -/
theorem r3a_high_walk_f_to_c :
    (Examples.Tangles.R3aHigh.original.walkPrefix 3 (.inr 1)).darts =
      [.inr 1, .inl (2, 1), .inl (2, 3), .inl (1, 1), .inl (1, 3), .inr 4] := by
  decide

/-- Each walk stops at the boundary end the drawing names. -/
theorem r3a_high_walks_end :
    (Examples.Tangles.R3aHigh.original.walkPrefix 3 (.inr 3)).endedAtBoundary = true ∧
    (Examples.Tangles.R3aHigh.original.walkPrefix 3 (.inr 5)).endedAtBoundary = true ∧
    (Examples.Tangles.R3aHigh.original.walkPrefix 3 (.inr 1)).endedAtBoundary = true := by
  decide

/-- `d`, `b` and `f` start the three strands; `a`, `e` and `c` finish them. -/
theorem r3a_high_boundary_arrows :
    Examples.Tangles.R3aHigh.diagram.strandEntersDisk 0 = false ∧
    Examples.Tangles.R3aHigh.diagram.strandEntersDisk 1 = true ∧
    Examples.Tangles.R3aHigh.diagram.strandEntersDisk 2 = false ∧
    Examples.Tangles.R3aHigh.diagram.strandEntersDisk 3 = true ∧
    Examples.Tangles.R3aHigh.diagram.strandEntersDisk 4 = false ∧
    Examples.Tangles.R3aHigh.diagram.strandEntersDisk 5 = true := by
  decide

/-- All three crossings put the even ports on top. -/
theorem r3a_high_over :
    Examples.Tangles.R3aHigh.overChoice 0 = true ∧
    Examples.Tangles.R3aHigh.overChoice 1 = true ∧
    Examples.Tangles.R3aHigh.overChoice 2 = true := by
  decide

/-! ### The black smoothing at crossing 1 of `R3aHigh` -/

/-- `d → 2 → 1 → b`: the smoothing turns the first strand into the sink `d → b`. -/
theorem r3a_high_black_walk_d_to_b :
    (Examples.Tangles.R3aHigh.blackAt1.walkPrefix 3 (.inr 3)).darts =
      [.inr 3, .inl (1, 0), .inl (1, 2), .inl (0, 0), .inl (0, 3), .inr 5] := by
  decide

/-- `a → 1 → 3 → e`: the second strand becomes the source `a → e`. -/
theorem r3a_high_black_walk_a_to_e :
    (Examples.Tangles.R3aHigh.blackAt1.walkPrefix 3 (.inr 0)).darts =
      [.inr 0, .inl (0, 2), .inl (0, 1), .inl (2, 2), .inl (2, 0), .inr 2] := by
  decide

/-- The third strand is untouched by a smoothing at crossing 1. -/
theorem r3a_high_black_leaves_f_to_c :
    (Examples.Tangles.R3aHigh.blackAt1.walkPrefix 3 (.inr 1)).darts =
      [.inr 1, .inl (2, 1), .inl (2, 3), .inl (1, 1), .inl (1, 3), .inr 4] := by
  decide

/-- The smoothing creates exactly two collision joints, both at crossing 1. -/
theorem r3a_high_black_collisions :
    Examples.Tangles.R3aHigh.blackAt1.collisionCount = 2 ∧
    Examples.Tangles.R3aHigh.blackAt1.collisionJoints =
      {{(0, 0), (0, 3)}, {(0, 1), (0, 2)}} := by
  decide

/-- Ports 0/3 form the black hole and ports 1/2 the white hole. -/
theorem r3a_high_black_holes :
    Examples.Tangles.R3aHigh.blackAt1.BlackHole (0, 0) ∧
    Examples.Tangles.R3aHigh.blackAt1.WhiteHole (0, 1) := by
  decide

/-! ### Black at 1, white at 2 and 3

The strand `b → a` visits crossing 1 twice and holds both holes; the other two strands are
short. This is the state where one strand owns every port of a crossing. -/

/-- `b → 1 → 2 → 3 → 1 → a`: ten darts, two of them boundary ends. -/
theorem r3a_high_kww_walk_b_to_a :
    (Examples.Tangles.R3aHigh.blackAt1WhiteAt2WhiteAt3.walkPrefix 5 (.inr 5)).darts =
      [.inr 5, .inl (0, 3), .inl (0, 0), .inl (1, 2), .inl (1, 1),
        .inl (2, 3), .inl (2, 2), .inl (0, 1), .inl (0, 2), .inr 0] := by
  decide

/-- `d → 2 → c`, a single white joint. -/
theorem r3a_high_kww_walk_d_to_c :
    (Examples.Tangles.R3aHigh.blackAt1WhiteAt2WhiteAt3.walkPrefix 2 (.inr 3)).darts =
      [.inr 3, .inl (1, 0), .inl (1, 3), .inr 4] := by
  decide

/-- `f → 3 → e`, a single white joint. -/
theorem r3a_high_kww_walk_f_to_e :
    (Examples.Tangles.R3aHigh.blackAt1WhiteAt2WhiteAt3.walkPrefix 2 (.inr 1)).darts =
      [.inr 1, .inl (2, 1), .inl (2, 0), .inr 2] := by
  decide

/-- The two holes at crossing 1 survive, one of each colour, both on the `b → a` strand. -/
theorem r3a_high_kww_collisions :
    Examples.Tangles.R3aHigh.blackAt1WhiteAt2WhiteAt3.collisionCount = 2 ∧
    Examples.Tangles.R3aHigh.blackAt1WhiteAt2WhiteAt3.collisionJoints =
      {{(0, 0), (0, 3)}, {(0, 1), (0, 2)}} ∧
    Examples.Tangles.R3aHigh.blackAt1WhiteAt2WhiteAt3.BlackHole (0, 0) ∧
    Examples.Tangles.R3aHigh.blackAt1WhiteAt2WhiteAt3.WhiteHole (0, 1) := by
  decide

/-- Every interior dart of the `b → a` strand is paired, so the strand is representable. -/
theorem r3a_high_kww_b_to_a_pairs :
    (Examples.Tangles.R3aHigh.blackAt1WhiteAt2WhiteAt3.walkPrefix 5 (.inr 5)).endedAtBoundary =
      true := by
  decide

/-- The black hole at ports 0/3 forces its partner white hole two ports away at 1/2. -/
theorem r3a_high_kww_holes_paired :
    Examples.Tangles.R3aHigh.blackAt1WhiteAt2WhiteAt3.BlackHole (0, 0) →
      Examples.Tangles.R3aHigh.blackAt1WhiteAt2WhiteAt3.WhiteHole (0, 2) :=
  fun h => Examples.Tangles.R3aHigh.blackAt1WhiteAt2WhiteAt3.white_hole_add_two 0 0 h

/-- Crossing 1 puts ports 0 and 2 over, so its black hole joins an over end to an under end. -/
theorem r3a_high_kww_joint_over_under :
    IsOverDart Examples.Tangles.R3aHigh.overChoice (0, 0) = true ∧
    IsOverDart Examples.Tangles.R3aHigh.overChoice (0, 3) = false := by
  decide

/-- An unsmoothed crossing is never a collision site. -/
theorem r3a_high_root_has_no_collisions :
    Examples.Tangles.R3aHigh.original.collisionCount = 0 := by
  decide

/-- The signs carried by the code are `+ - +`. -/
theorem r3a_high_signs :
    Examples.Tangles.R3aHigh.signs 0 = true ∧
    Examples.Tangles.R3aHigh.signs 1 = false ∧
    Examples.Tangles.R3aHigh.signs 2 = true := by
  decide

namespace R3aLow

/-- `d → 2 → 3 → a`, over at both crossings. -/
theorem walk_d_to_a :
    (Examples.Tangles.R3aLow.original.walkPrefix 3 (.inr 3)).darts =
      [.inr 3, .inl (1, 3), .inl (1, 1), .inl (2, 0), .inl (2, 2), .inr 0] := by
  decide

/-- `b → 1 → 2 → e`, over then under. -/
theorem walk_b_to_e :
    (Examples.Tangles.R3aLow.original.walkPrefix 3 (.inr 5)).darts =
      [.inr 5, .inl (0, 2), .inl (0, 0), .inl (1, 2), .inl (1, 0), .inr 2] := by
  decide

/-- `f → 3 → 1 → c`, under at both crossings. -/
theorem walk_f_to_c :
    (Examples.Tangles.R3aLow.original.walkPrefix 3 (.inr 1)).darts =
      [.inr 1, .inl (2, 1), .inl (2, 3), .inl (0, 1), .inl (0, 3), .inr 4] := by
  decide

/-- `d`, `b` and `f` start the strands; `a`, `e` and `c` finish them. -/
theorem boundary_arrows :
    Examples.Tangles.R3aLow.diagram.strandEntersDisk 0 = false ∧
    Examples.Tangles.R3aLow.diagram.strandEntersDisk 1 = true ∧
    Examples.Tangles.R3aLow.diagram.strandEntersDisk 2 = false ∧
    Examples.Tangles.R3aLow.diagram.strandEntersDisk 3 = true ∧
    Examples.Tangles.R3aLow.diagram.strandEntersDisk 4 = false ∧
    Examples.Tangles.R3aLow.diagram.strandEntersDisk 5 = true := by
  decide

/-- Crossing 2 puts the odd ports on top; crossings 1 and 3 the even ports. -/
theorem over_bits :
    Examples.Tangles.R3aLow.overChoice 0 = true ∧
    Examples.Tangles.R3aLow.overChoice 1 = false ∧
    Examples.Tangles.R3aLow.overChoice 2 = true := by
  decide

/-- The signs carried by the code are `+ + -`. -/
theorem sign_data :
    Examples.Tangles.R3aLow.signs 0 = true ∧
    Examples.Tangles.R3aLow.signs 1 = true ∧
    Examples.Tangles.R3aLow.signs 2 = false := by
  decide

/-- The Seifert state has no collisions and four components, one of them closed. -/
theorem seifert_counts :
    Examples.Tangles.R3aLow.seifert.collisionCount = 0 ∧
    Examples.Tangles.R3aLow.seifert.strandComponentCount = 4 ∧
    Examples.Tangles.R3aLow.seifert.closedComponentCount = 1 := by
  decide

/-- Seifert leaves three short strands, each joining neighbouring boundary ends. -/
theorem seifert_walks :
    (Examples.Tangles.R3aLow.seifert.walkPrefix 2 (.inr 0)).darts =
        [.inr 0, .inl (2, 2), .inl (2, 1), .inr 1] ∧
    (Examples.Tangles.R3aLow.seifert.walkPrefix 2 (.inr 3)).darts =
        [.inr 3, .inl (1, 3), .inl (1, 0), .inr 2] ∧
    (Examples.Tangles.R3aLow.seifert.walkPrefix 2 (.inr 4)).darts =
        [.inr 4, .inl (0, 3), .inl (0, 2), .inr 5] := by
  decide

end R3aLow

/-- The over bit selects ports 0/2, the same reading the Python `leanOver` reports. -/
theorem over_selects_ports_0_2 :
    (List.finRange 4).map (fun p => Neuna.Representations.GaussDart.isOver
      Tests.FiniteFixtures.R1.diagram (0, ((p : ℕ) : ZMod 4)))
      = [true, false, true, false] := by
  decide

/-- A known closed source with independently decorated free circles. -/
def closedSource : TraceSource 1 where
  diagram :=
    { toMap4 := Tests.FiniteFixtures.R1.map
      incoming := Tests.FiniteFixtures.R1.incoming
      consistent := Tests.FiniteFixtures.R1.orientation
      circles := [⟨some "outer", .directed true⟩, ⟨some "inner", .directed false⟩] }

/-- The old source enters the new model only with an explicit disk certificate. -/
def closedTangle : Tangle 1 0 :=
  Tangle.ofTraceSource closedSource

/-- An incompatible closed smoothing, retaining two conflict joints and source circles. -/
def closedState : TangleTrace closedTangle :=
  ⟨fun _ => some .adjacentB, Tangle.importedOverChoice⟩

-- The same decoration on the tangle side: the outer circle positive, the inner one not. This is a
-- kernel check rather than a runtime guard, because `Tangle.ofTraceSource` has no native code.
theorem closed_positive_free_circles :
    tangleFreeCircleSenseCount closedState true = 1 := by decide

/-- The other circle of the same pair, on the tangle side. -/
theorem closed_negative_free_circles :
    tangleFreeCircleSenseCount closedState false = 1 := by decide

/-- The source circles are both directed, but the resolved closed component carries two conflict
joints, so it is a collided free circle in its own right. -/
theorem closed_collided_free_circles :
    tangleFreeCircleCollisionCount closedState = 1 := by decide

theorem closed_circles_retained : closedTangle.toTraceSource.circles.get ⟨1, by decide⟩ =
    ⟨some "inner", .directed false⟩ := by decide

theorem closed_collision_count : closedState.collisionCount = 2 := by decide

theorem closed_adapter_collision_count : closedState.toClosedTrace.collisionCount = 2 := by
  decide

theorem closed_component_count : closedState.closedComponentCount = 3 := by decide +kernel

theorem closed_zero_boundary : closedState.openComponentCount = 0 := by decide +kernel

theorem closed_collision_multiset : closedState.collisionMultiset =
    (([0, 0, 2] : List Nat) : Multiset Nat) := by decide +kernel

/-- The kink of `Curl` is its `2`--`3` passage, and that passage is the overpass: `Ω1b`. -/
theorem curl_over_preserved : Examples.Tangles.Curl.overChoice 0 = true := by decide

/-- The kink of `CurlB` is its `1`--`2` passage, and that passage is under: `Ω1a`. -/
theorem curlb_over_preserved : Examples.Tangles.CurlB.overChoice 0 = false := by decide

/-- The letters are crosswise: `Curl` closes at `adjacentA`, `CurlB` at `adjacentB`. -/
theorem curls_close_at_different_joints :
    Examples.Tangles.Curl.smoothedA.choice 0 = some .adjacentA ∧
      Examples.Tangles.CurlB.smoothedA.choice 0 = some .adjacentB := by decide

/-! ### Crossing signs computed from the local arrows

`signOf` reads a crossing's sign off `over` and the inherited arrows.  These two
theorems pin the convention: it reproduces the signs recorded as data in both Polyak
drawings, `+ - +` and `+ + -`. -/

theorem r3aHigh_computed_signs :
    ∀ v : Fin 3,
      Examples.Tangles.R3aHigh.signs v =
        signOf Examples.Tangles.R3aHigh.diagram Examples.Tangles.R3aHigh.overChoice v := by
  decide +kernel

theorem r3aLow_computed_signs :
    ∀ v : Fin 3,
      Examples.Tangles.R3aLow.signs v =
        signOf Examples.Tangles.R3aLow.diagram Examples.Tangles.R3aLow.overChoice v := by
  decide +kernel

end Tests.Tangle
