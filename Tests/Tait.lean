/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Tait
public import Tests.FiniteFixtures
public import Tests.RotationMap
import all Tests.RotationMap
import all Tests.FiniteFixtures
import all Mathlib.Data.List.Defs

/-! Concrete kernel checks for boundary order, repeated sectors and Tait incidence. -/
public section
namespace Tests.Tait
open Neuna.CombinatorialMaps

namespace Trefoil
open Tests.FiniteFixtures.Trefoil

def coloring (f : Face map) : ZMod 2 :=
  if f.val = {(0, 0), (1, 0), (2, 0)} then 0 else
  if f.val = {(0, 1), (1, 3)} then 1 else
  if f.val = {(0, 2), (1, 2), (2, 2)} then 0 else
  if f.val = {(0, 3), (2, 1)} then 1 else
  if f.val = {(1, 1), (2, 3)} then 1 else
  0

theorem checkerboard : IsCheckerboard map coloring := by
  unfold IsCheckerboard
  decide
theorem boundary_0 : map.faceBoundary (0, 0) =
    [(0, 0), (1, 0), (2, 0)] := by decide
theorem boundary_1 : map.faceBoundary (0, 1) =
    [(0, 1), (1, 3)] := by decide
theorem boundary_2 : map.faceBoundary (0, 2) =
    [(0, 2), (2, 2), (1, 2)] := by decide
theorem boundary_3 : map.faceBoundary (0, 3) =
    [(0, 3), (2, 1)] := by decide
theorem boundary_4 : map.faceBoundary (1, 1) =
    [(1, 1), (2, 3)] := by decide
theorem tait_vertices_0 : (taitMap map coloring checkerboard 0).vertexCount = 2 := by
  decide
theorem tait_edges_0 : (taitMap map coloring checkerboard 0).edgeCount = 3 := by decide
theorem dual_rotation_0 (d : TaitDart map coloring 0) :
    taitColorChange map coloring checkerboard 0
      ((taitMap map coloring checkerboard 0).dual.rotation d) =
    (taitMap map coloring checkerboard (1 - 0)).rotation.symm
      (taitColorChange map coloring checkerboard 0 d) :=
  taitColorChange_dual_rotation _ _ _ _ _
theorem tait_vertices_1 : (taitMap map coloring checkerboard 1).vertexCount = 3 := by
  decide
theorem tait_edges_1 : (taitMap map coloring checkerboard 1).edgeCount = 3 := by decide
theorem dual_rotation_1 (d : TaitDart map coloring 1) :
    taitColorChange map coloring checkerboard 1
      ((taitMap map coloring checkerboard 1).dual.rotation d) =
    (taitMap map coloring checkerboard (1 - 1)).rotation.symm
      (taitColorChange map coloring checkerboard 1 d) :=
  taitColorChange_dual_rotation _ _ _ _ _
end Trefoil

namespace R1
open Tests.FiniteFixtures.R1

def coloring (f : Face map) : ZMod 2 :=
  if f.val = {(0, 0), (0, 2)} then 0 else
  if f.val = {(0, 1)} then 1 else
  if f.val = {(0, 3)} then 1 else
  0

theorem checkerboard : IsCheckerboard map coloring := by
  unfold IsCheckerboard
  decide
theorem boundary_0 : map.faceBoundary (0, 0) =
    [(0, 0), (0, 2)] := by decide
theorem boundary_1 : map.faceBoundary (0, 1) =
    [(0, 1)] := by decide
theorem boundary_2 : map.faceBoundary (0, 3) =
    [(0, 3)] := by decide
theorem tait_vertices_0 : (taitMap map coloring checkerboard 0).vertexCount = 1 := by
  decide
theorem tait_edges_0 : (taitMap map coloring checkerboard 0).edgeCount = 1 := by decide
theorem dual_rotation_0 (d : TaitDart map coloring 0) :
    taitColorChange map coloring checkerboard 0
      ((taitMap map coloring checkerboard 0).dual.rotation d) =
    (taitMap map coloring checkerboard (1 - 0)).rotation.symm
      (taitColorChange map coloring checkerboard 0 d) :=
  taitColorChange_dual_rotation _ _ _ _ _
theorem tait_vertices_1 : (taitMap map coloring checkerboard 1).vertexCount = 2 := by
  decide
theorem tait_edges_1 : (taitMap map coloring checkerboard 1).edgeCount = 1 := by decide
theorem dual_rotation_1 (d : TaitDart map coloring 1) :
    taitColorChange map coloring checkerboard 1
      ((taitMap map coloring checkerboard 1).dual.rotation d) =
    (taitMap map coloring checkerboard (1 - 1)).rotation.symm
      (taitColorChange map coloring checkerboard 1 d) :=
  taitColorChange_dual_rotation _ _ _ _ _
theorem repeated_sectors : map.sectorFaces 0 1 = map.sectorFaces 0 3 := by decide
theorem tait_loop : (taitGraph map coloring checkerboard 0).tail 0 =
    (taitGraph map coloring checkerboard 0).head 0 := by decide
end R1

namespace Hopf
open Tests.FiniteFixtures.Hopf

def coloring (f : Face map) : ZMod 2 :=
  if f.val = {(0, 0), (1, 0)} then 0 else
  if f.val = {(0, 1), (1, 3)} then 1 else
  if f.val = {(0, 2), (1, 2)} then 0 else
  if f.val = {(0, 3), (1, 1)} then 1 else
  0

theorem checkerboard : IsCheckerboard map coloring := by
  unfold IsCheckerboard
  decide
theorem boundary_0 : map.faceBoundary (0, 0) =
    [(0, 0), (1, 0)] := by decide
theorem boundary_1 : map.faceBoundary (0, 1) =
    [(0, 1), (1, 3)] := by decide
theorem boundary_2 : map.faceBoundary (0, 2) =
    [(0, 2), (1, 2)] := by decide
theorem boundary_3 : map.faceBoundary (0, 3) =
    [(0, 3), (1, 1)] := by decide
theorem tait_vertices_0 : (taitMap map coloring checkerboard 0).vertexCount = 2 := by
  decide
theorem tait_edges_0 : (taitMap map coloring checkerboard 0).edgeCount = 2 := by decide
theorem dual_rotation_0 (d : TaitDart map coloring 0) :
    taitColorChange map coloring checkerboard 0
      ((taitMap map coloring checkerboard 0).dual.rotation d) =
    (taitMap map coloring checkerboard (1 - 0)).rotation.symm
      (taitColorChange map coloring checkerboard 0 d) :=
  taitColorChange_dual_rotation _ _ _ _ _
theorem tait_vertices_1 : (taitMap map coloring checkerboard 1).vertexCount = 2 := by
  decide
theorem tait_edges_1 : (taitMap map coloring checkerboard 1).edgeCount = 2 := by decide
theorem dual_rotation_1 (d : TaitDart map coloring 1) :
    taitColorChange map coloring checkerboard 1
      ((taitMap map coloring checkerboard 1).dual.rotation d) =
    (taitMap map coloring checkerboard (1 - 1)).rotation.symm
      (taitColorChange map coloring checkerboard 1 d) :=
  taitColorChange_dual_rotation _ _ _ _ _
end Hopf
theorem trefoil_no_loops_black : ∀ v,
    (taitGraph Tests.FiniteFixtures.Trefoil.map Trefoil.coloring Trefoil.checkerboard 1).tail v ≠
    (taitGraph Tests.FiniteFixtures.Trefoil.map Trefoil.coloring Trefoil.checkerboard 1).head v :=
  by decide

theorem trefoil_no_loops_white : ∀ v,
    (taitGraph Tests.FiniteFixtures.Trefoil.map Trefoil.coloring Trefoil.checkerboard 0).tail v ≠
    (taitGraph Tests.FiniteFixtures.Trefoil.map Trefoil.coloring Trefoil.checkerboard 0).head v :=
  by decide

example : ((Tests.FiniteFixtures.R1.map).coloredSectorFaces R1.coloring 0 0).length = 2 :=
  by decide

theorem degree_one_boundary : Tests.RotationMap.SingleEdge.map.faceBoundary 0 = [0, 1] :=
  by decide

theorem shifted_trefoil_boundary : Tests.FiniteFixtures.Trefoil.map.faceBoundary (1, 0) =
    [(1, 0), (2, 0), (0, 0)] := by decide

end Tests.Tait
