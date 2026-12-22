/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Map4Adapter
public import Tests.FiniteFixtures
import all Tests.FiniteFixtures

/-! Kernel-checked integration of the shared tables with the general map API.
Isolates and vacant allocated slots remain external fixture metadata. -/

public section
namespace Tests.RotationMap
open Neuna.CombinatorialMaps

namespace SingleEdge
open Tests.FiniteFixtures.SingleEdge

def map : RotationMap (Fin 2) where
  edge :=
    { toFun := edge
      invFun := edge
      left_inv := edge_involutive
      right_inv := edge_involutive }
  edge_involutive := edge_involutive
  edge_no_fixed := edge_no_fixed
  rotation :=
    { toFun := rotation
      invFun := rotationInverse
      left_inv := rotation_left_inv
      right_inv := rotation_right_inv }

theorem face_table : ∀ d, map.facePerm d = expectedFace d := by decide
theorem vertex_count : map.vertexCount = 2 := by decide
theorem face_count : map.faceCount = 1 := by decide
theorem dual_vertices : map.dual.vertexCount = 1 := by decide
theorem dual_faces : map.dual.faceCount = 2 := by decide
theorem double_dual : map.dual.dual = map := map.dual_dual

end SingleEdge

namespace Triangle
open Tests.FiniteFixtures.Triangle

def map : RotationMap (Fin 6) where
  edge :=
    { toFun := edge
      invFun := edge
      left_inv := edge_involutive
      right_inv := edge_involutive }
  edge_involutive := edge_involutive
  edge_no_fixed := edge_no_fixed
  rotation :=
    { toFun := rotation
      invFun := rotationInverse
      left_inv := rotation_left_inv
      right_inv := rotation_right_inv }

theorem face_table : ∀ d, map.facePerm d = expectedFace d := by decide
theorem vertex_count : map.vertexCount = 3 := by decide
theorem face_count : map.faceCount = 2 := by decide
theorem dual_vertices : map.dual.vertexCount = 2 := by decide
theorem dual_faces : map.dual.faceCount = 3 := by decide
theorem double_dual : map.dual.dual = map := map.dual_dual

end Triangle

namespace Theta
open Tests.FiniteFixtures.Theta

def map : RotationMap (Fin 6) where
  edge :=
    { toFun := edge
      invFun := edge
      left_inv := edge_involutive
      right_inv := edge_involutive }
  edge_involutive := edge_involutive
  edge_no_fixed := edge_no_fixed
  rotation :=
    { toFun := rotation
      invFun := rotationInverse
      left_inv := rotation_left_inv
      right_inv := rotation_right_inv }

theorem face_table : ∀ d, map.facePerm d = expectedFace d := by decide
theorem vertex_count : map.vertexCount = 2 := by decide
theorem face_count : map.faceCount = 3 := by decide
theorem dual_vertices : map.dual.vertexCount = 3 := by decide
theorem dual_faces : map.dual.faceCount = 2 := by decide
theorem double_dual : map.dual.dual = map := map.dual_dual

end Theta

namespace HigherValenceVacancy
open Tests.FiniteFixtures.HigherValenceVacancy

def map : RotationMap (Fin 12) where
  edge :=
    { toFun := edge
      invFun := edge
      left_inv := edge_involutive
      right_inv := edge_involutive }
  edge_involutive := edge_involutive
  edge_no_fixed := edge_no_fixed
  rotation :=
    { toFun := rotation
      invFun := rotationInverse
      left_inv := rotation_left_inv
      right_inv := rotation_right_inv }

theorem face_table : ∀ d, map.facePerm d = expectedFace d := by decide
theorem vertex_count : map.vertexCount = 2 := by decide
theorem face_count : map.faceCount = 6 := by decide
theorem dual_vertices : map.dual.vertexCount = 6 := by decide
theorem dual_faces : map.dual.faceCount = 2 := by decide
theorem double_dual : map.dual.dual = map := map.dual_dual

end HigherValenceVacancy

namespace DisconnectedIsolates
open Tests.FiniteFixtures.DisconnectedIsolates

def map : RotationMap (Fin 2) where
  edge :=
    { toFun := edge
      invFun := edge
      left_inv := edge_involutive
      right_inv := edge_involutive }
  edge_involutive := edge_involutive
  edge_no_fixed := edge_no_fixed
  rotation :=
    { toFun := rotation
      invFun := rotationInverse
      left_inv := rotation_left_inv
      right_inv := rotation_right_inv }

theorem face_table : ∀ d, map.facePerm d = expectedFace d := by decide
theorem vertex_count : map.vertexCount = 2 := by decide
theorem face_count : map.faceCount = 1 := by decide
theorem dual_vertices : map.dual.vertexCount = 1 := by decide
theorem dual_faces : map.dual.faceCount = 2 := by decide
theorem double_dual : map.dual.dual = map := map.dual_dual

end DisconnectedIsolates

namespace Empty
open Tests.FiniteFixtures.Empty
theorem adapter_vertices : map.toRotationMap.vertexCount = 0 := by decide
theorem adapter_faces : map.toRotationMap.faceCount = faceCount map := rfl
theorem dual_graph : map.toRotationMap.dualGraph = dualGraph map := rfl
end Empty

namespace R1
open Tests.FiniteFixtures.R1
theorem adapter_vertices : map.toRotationMap.vertexCount = 1 := by decide
theorem adapter_faces : map.toRotationMap.faceCount = faceCount map := rfl
theorem dual_graph : map.toRotationMap.dualGraph = dualGraph map := rfl
end R1

namespace Hopf
open Tests.FiniteFixtures.Hopf
theorem adapter_vertices : map.toRotationMap.vertexCount = 2 := by decide
theorem adapter_faces : map.toRotationMap.faceCount = faceCount map := rfl
theorem dual_graph : map.toRotationMap.dualGraph = dualGraph map := rfl
end Hopf

namespace Trefoil
open Tests.FiniteFixtures.Trefoil
theorem adapter_vertices : map.toRotationMap.vertexCount = 3 := by decide
theorem adapter_faces : map.toRotationMap.faceCount = faceCount map := rfl
theorem dual_graph : map.toRotationMap.dualGraph = dualGraph map := rfl
end Trefoil

namespace Interlaced
open Tests.FiniteFixtures.Interlaced
theorem adapter_vertices : map.toRotationMap.vertexCount = 1 := by decide
theorem adapter_faces : map.toRotationMap.faceCount = faceCount map := rfl
theorem dual_graph : map.toRotationMap.dualGraph = dualGraph map := rfl
end Interlaced

end Tests.RotationMap
