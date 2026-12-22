/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Duality
public import Neuna.Representations.OrientedDiagram

/-! Generated finite interoperability checks. Regenerate with generate_fixtures.py.
Python expectations are independently checked by the Lean kernel.
General tables check finite permutation laws pending the general-map adapter. -/

public section
namespace Tests.FiniteFixtures
open Neuna.CombinatorialMaps

namespace Empty
def edge (d : Dart 0) : Dart 0 :=
  match d.1.val, d.2.val with
  | _, _ => d
def map : Map4 0 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change forall d, edge (edge d) = d; decide
  edge_no_fixed := by decide
theorem face_count : faceCount map = 0 := by decide
theorem original_circle_count :
    (Neuna.Representations.OrientedDiagram.unlink 0).componentCount = 0 := by
  decide
end Empty

namespace Unknot
def edge (d : Dart 0) : Dart 0 :=
  match d.1.val, d.2.val with
  | _, _ => d
def map : Map4 0 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change forall d, edge (edge d) = d; decide
  edge_no_fixed := by decide
theorem face_count : faceCount map = 0 := by decide
theorem original_circle_count :
    (Neuna.Representations.OrientedDiagram.unlink 1).componentCount = 1 := by
  decide
end Unknot

namespace TwoCircles
def edge (d : Dart 0) : Dart 0 :=
  match d.1.val, d.2.val with
  | _, _ => d
def map : Map4 0 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change forall d, edge (edge d) = d; decide
  edge_no_fixed := by decide
theorem face_count : faceCount map = 0 := by decide
theorem original_circle_count :
    (Neuna.Representations.OrientedDiagram.unlink 2).componentCount = 2 := by
  decide
end TwoCircles

namespace Triangle
def edge (d : Fin 6) : Fin 6 :=
  match d.val with
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | _ => d
def rotation (d : Fin 6) : Fin 6 :=
  match d.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | _ => d
def rotationInverse (d : Fin 6) : Fin 6 :=
  match d.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | _ => d
def expectedFace (d : Fin 6) : Fin 6 :=
  match d.val with
  | 0 => 2
  | 1 => 5
  | 2 => 4
  | 3 => 1
  | 4 => 0
  | 5 => 3
  | _ => d
theorem edge_involutive : Function.Involutive edge := by unfold Function.Involutive; decide
theorem edge_no_fixed : forall d, Not (edge d = d) := by decide
theorem rotation_left_inv : Function.LeftInverse rotationInverse rotation := by
  unfold Function.LeftInverse
  decide
theorem rotation_right_inv : Function.RightInverse rotationInverse rotation := by
  unfold Function.RightInverse Function.LeftInverse
  decide
theorem face_table : forall d, rotation (edge d) = expectedFace d := by decide
end Triangle

namespace Trefoil
def edge (d : Dart 3) : Dart 3 :=
  match d.1.val, d.2.val with
  | 0, 0 => (1, 3)
  | 0, 1 => (1, 2)
  | 0, 2 => (2, 1)
  | 0, 3 => (2, 0)
  | 1, 0 => (2, 3)
  | 1, 1 => (2, 2)
  | 1, 2 => (0, 1)
  | 1, 3 => (0, 0)
  | 2, 0 => (0, 3)
  | 2, 1 => (0, 2)
  | 2, 2 => (1, 1)
  | 2, 3 => (1, 0)
  | _, _ => d
def map : Map4 3 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change forall d, edge (edge d) = d; decide
  edge_no_fixed := by decide
theorem face_next_0 : faceNext map (0, 0) = (1, 0) := by decide
theorem face_next_1 : faceNext map (0, 1) = (1, 3) := by decide
theorem face_next_2 : faceNext map (0, 2) = (2, 2) := by decide
theorem face_next_3 : faceNext map (0, 3) = (2, 1) := by decide
theorem face_next_4 : faceNext map (1, 0) = (2, 0) := by decide
theorem face_next_5 : faceNext map (1, 1) = (2, 3) := by decide
theorem face_next_6 : faceNext map (1, 2) = (0, 2) := by decide
theorem face_next_7 : faceNext map (1, 3) = (0, 1) := by decide
theorem face_next_8 : faceNext map (2, 0) = (0, 0) := by decide
theorem face_next_9 : faceNext map (2, 1) = (0, 3) := by decide
theorem face_next_10 : faceNext map (2, 2) = (1, 2) := by decide
theorem face_next_11 : faceNext map (2, 3) = (1, 1) := by decide
theorem face_set_0 : faceOf map (0, 0) = {(0, 0), (1, 0), (2, 0)} := by decide
theorem face_set_4 : faceOf map (1, 0) = {(0, 0), (1, 0), (2, 0)} := by decide
theorem face_set_8 : faceOf map (2, 0) = {(0, 0), (1, 0), (2, 0)} := by decide
theorem face_set_1 : faceOf map (0, 1) = {(0, 1), (1, 3)} := by decide
theorem face_set_7 : faceOf map (1, 3) = {(0, 1), (1, 3)} := by decide
theorem face_set_2 : faceOf map (0, 2) = {(0, 2), (1, 2), (2, 2)} := by decide
theorem face_set_10 : faceOf map (2, 2) = {(0, 2), (1, 2), (2, 2)} := by decide
theorem face_set_6 : faceOf map (1, 2) = {(0, 2), (1, 2), (2, 2)} := by decide
theorem face_set_3 : faceOf map (0, 3) = {(0, 3), (2, 1)} := by decide
theorem face_set_9 : faceOf map (2, 1) = {(0, 3), (2, 1)} := by decide
theorem face_set_5 : faceOf map (1, 1) = {(1, 1), (2, 3)} := by decide
theorem face_set_11 : faceOf map (2, 3) = {(1, 1), (2, 3)} := by decide
theorem face_count : faceCount map = 5 := by decide
def incoming (d : Dart 3) : Bool :=
  match d.1.val, d.2.val with
  | 0, 0 => true
  | 0, 1 => true
  | 0, 2 => false
  | 0, 3 => false
  | 1, 0 => true
  | 1, 1 => true
  | 1, 2 => false
  | 1, 3 => false
  | 2, 0 => true
  | 2, 1 => true
  | 2, 2 => false
  | 2, 3 => false
  | _, _ => false
theorem orientation : IsOrientation map incoming := by unfold IsOrientation; decide
end Trefoil

namespace SingleEdge
def edge (d : Fin 2) : Fin 2 :=
  match d.val with
  | 0 => 1
  | 1 => 0
  | _ => d
def rotation (d : Fin 2) : Fin 2 :=
  match d.val with
  | 0 => 0
  | 1 => 1
  | _ => d
def rotationInverse (d : Fin 2) : Fin 2 :=
  match d.val with
  | 0 => 0
  | 1 => 1
  | _ => d
def expectedFace (d : Fin 2) : Fin 2 :=
  match d.val with
  | 0 => 1
  | 1 => 0
  | _ => d
theorem edge_involutive : Function.Involutive edge := by unfold Function.Involutive; decide
theorem edge_no_fixed : forall d, Not (edge d = d) := by decide
theorem rotation_left_inv : Function.LeftInverse rotationInverse rotation := by
  unfold Function.LeftInverse
  decide
theorem rotation_right_inv : Function.RightInverse rotationInverse rotation := by
  unfold Function.RightInverse Function.LeftInverse
  decide
theorem face_table : forall d, rotation (edge d) = expectedFace d := by decide
end SingleEdge

namespace Theta
def edge (d : Fin 6) : Fin 6 :=
  match d.val with
  | 0 => 5
  | 1 => 4
  | 2 => 3
  | 3 => 2
  | 4 => 1
  | 5 => 0
  | _ => d
def rotation (d : Fin 6) : Fin 6 :=
  match d.val with
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 4
  | 4 => 5
  | 5 => 3
  | _ => d
def rotationInverse (d : Fin 6) : Fin 6 :=
  match d.val with
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | 3 => 5
  | 4 => 3
  | 5 => 4
  | _ => d
def expectedFace (d : Fin 6) : Fin 6 :=
  match d.val with
  | 0 => 3
  | 1 => 5
  | 2 => 4
  | 3 => 0
  | 4 => 2
  | 5 => 1
  | _ => d
theorem edge_involutive : Function.Involutive edge := by unfold Function.Involutive; decide
theorem edge_no_fixed : forall d, Not (edge d = d) := by decide
theorem rotation_left_inv : Function.LeftInverse rotationInverse rotation := by
  unfold Function.LeftInverse
  decide
theorem rotation_right_inv : Function.RightInverse rotationInverse rotation := by
  unfold Function.RightInverse Function.LeftInverse
  decide
theorem face_table : forall d, rotation (edge d) = expectedFace d := by decide
end Theta

namespace R1
def edge (d : Dart 1) : Dart 1 :=
  match d.1.val, d.2.val with
  | 0, 0 => (0, 1)
  | 0, 1 => (0, 0)
  | 0, 2 => (0, 3)
  | 0, 3 => (0, 2)
  | _, _ => d
def map : Map4 1 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change forall d, edge (edge d) = d; decide
  edge_no_fixed := by decide
theorem face_next_0 : faceNext map (0, 0) = (0, 2) := by decide
theorem face_next_1 : faceNext map (0, 1) = (0, 1) := by decide
theorem face_next_2 : faceNext map (0, 2) = (0, 0) := by decide
theorem face_next_3 : faceNext map (0, 3) = (0, 3) := by decide
theorem face_set_0 : faceOf map (0, 0) = {(0, 0), (0, 2)} := by decide
theorem face_set_2 : faceOf map (0, 2) = {(0, 0), (0, 2)} := by decide
theorem face_set_1 : faceOf map (0, 1) = {(0, 1)} := by decide
theorem face_set_3 : faceOf map (0, 3) = {(0, 3)} := by decide
theorem face_count : faceCount map = 3 := by decide
def incoming (d : Dart 1) : Bool :=
  match d.1.val, d.2.val with
  | 0, 0 => true
  | 0, 1 => false
  | 0, 2 => false
  | 0, 3 => true
  | _, _ => false
theorem orientation : IsOrientation map incoming := by unfold IsOrientation; decide
def diagram : Neuna.Representations.OrientedDiagram 1 where
  toMap4 := map
  incoming := incoming
  consistent := orientation
  «over» := fun v => match v.val with
    | 0 => true
    | _ => false
  freeCircles := 0
theorem over_0 : diagram.over 0 = true := by decide
end R1

namespace Hopf
def edge (d : Dart 2) : Dart 2 :=
  match d.1.val, d.2.val with
  | 0, 0 => (1, 3)
  | 0, 1 => (1, 2)
  | 0, 2 => (1, 1)
  | 0, 3 => (1, 0)
  | 1, 0 => (0, 3)
  | 1, 1 => (0, 2)
  | 1, 2 => (0, 1)
  | 1, 3 => (0, 0)
  | _, _ => d
def map : Map4 2 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change forall d, edge (edge d) = d; decide
  edge_no_fixed := by decide
theorem face_next_0 : faceNext map (0, 0) = (1, 0) := by decide
theorem face_next_1 : faceNext map (0, 1) = (1, 3) := by decide
theorem face_next_2 : faceNext map (0, 2) = (1, 2) := by decide
theorem face_next_3 : faceNext map (0, 3) = (1, 1) := by decide
theorem face_next_4 : faceNext map (1, 0) = (0, 0) := by decide
theorem face_next_5 : faceNext map (1, 1) = (0, 3) := by decide
theorem face_next_6 : faceNext map (1, 2) = (0, 2) := by decide
theorem face_next_7 : faceNext map (1, 3) = (0, 1) := by decide
theorem face_set_0 : faceOf map (0, 0) = {(0, 0), (1, 0)} := by decide
theorem face_set_4 : faceOf map (1, 0) = {(0, 0), (1, 0)} := by decide
theorem face_set_1 : faceOf map (0, 1) = {(0, 1), (1, 3)} := by decide
theorem face_set_7 : faceOf map (1, 3) = {(0, 1), (1, 3)} := by decide
theorem face_set_2 : faceOf map (0, 2) = {(0, 2), (1, 2)} := by decide
theorem face_set_6 : faceOf map (1, 2) = {(0, 2), (1, 2)} := by decide
theorem face_set_3 : faceOf map (0, 3) = {(0, 3), (1, 1)} := by decide
theorem face_set_5 : faceOf map (1, 1) = {(0, 3), (1, 1)} := by decide
theorem face_count : faceCount map = 4 := by decide
def incoming (d : Dart 2) : Bool :=
  match d.1.val, d.2.val with
  | 0, 0 => true
  | 0, 1 => true
  | 0, 2 => false
  | 0, 3 => false
  | 1, 0 => true
  | 1, 1 => true
  | 1, 2 => false
  | 1, 3 => false
  | _, _ => false
theorem orientation : IsOrientation map incoming := by unfold IsOrientation; decide
def diagram : Neuna.Representations.OrientedDiagram 2 where
  toMap4 := map
  incoming := incoming
  consistent := orientation
  «over» := fun v => match v.val with
    | 0 => true
    | 1 => true
    | _ => false
  freeCircles := 0
theorem over_0 : diagram.over 0 = true := by decide
theorem over_1 : diagram.over 1 = true := by decide
end Hopf

namespace Interlaced
def edge (d : Dart 1) : Dart 1 :=
  match d.1.val, d.2.val with
  | 0, 0 => (0, 2)
  | 0, 1 => (0, 3)
  | 0, 2 => (0, 0)
  | 0, 3 => (0, 1)
  | _, _ => d
def map : Map4 1 where
  edge := { toFun := edge, invFun := edge, left_inv := by decide, right_inv := by decide }
  edge_involutive := by change forall d, edge (edge d) = d; decide
  edge_no_fixed := by decide
theorem face_next_0 : faceNext map (0, 0) = (0, 3) := by decide
theorem face_next_1 : faceNext map (0, 1) = (0, 0) := by decide
theorem face_next_2 : faceNext map (0, 2) = (0, 1) := by decide
theorem face_next_3 : faceNext map (0, 3) = (0, 2) := by decide
theorem face_set_0 : faceOf map (0, 0) = {(0, 0), (0, 1), (0, 2), (0, 3)} := by decide
theorem face_set_3 : faceOf map (0, 3) = {(0, 0), (0, 1), (0, 2), (0, 3)} := by decide
theorem face_set_2 : faceOf map (0, 2) = {(0, 0), (0, 1), (0, 2), (0, 3)} := by decide
theorem face_set_1 : faceOf map (0, 1) = {(0, 0), (0, 1), (0, 2), (0, 3)} := by decide
theorem face_count : faceCount map = 1 := by decide
end Interlaced

namespace HigherValenceVacancy
def edge (d : Fin 12) : Fin 12 :=
  match d.val with
  | 0 => 11
  | 1 => 10
  | 2 => 9
  | 3 => 8
  | 4 => 7
  | 5 => 6
  | 6 => 5
  | 7 => 4
  | 8 => 3
  | 9 => 2
  | 10 => 1
  | 11 => 0
  | _ => d
def rotation (d : Fin 12) : Fin 12 :=
  match d.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 0
  | 6 => 7
  | 7 => 8
  | 8 => 9
  | 9 => 10
  | 10 => 11
  | 11 => 6
  | _ => d
def rotationInverse (d : Fin 12) : Fin 12 :=
  match d.val with
  | 0 => 5
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 11
  | 7 => 6
  | 8 => 7
  | 9 => 8
  | 10 => 9
  | 11 => 10
  | _ => d
def expectedFace (d : Fin 12) : Fin 12 :=
  match d.val with
  | 0 => 6
  | 1 => 11
  | 2 => 10
  | 3 => 9
  | 4 => 8
  | 5 => 7
  | 6 => 0
  | 7 => 5
  | 8 => 4
  | 9 => 3
  | 10 => 2
  | 11 => 1
  | _ => d
theorem edge_involutive : Function.Involutive edge := by unfold Function.Involutive; decide
theorem edge_no_fixed : forall d, Not (edge d = d) := by decide
theorem rotation_left_inv : Function.LeftInverse rotationInverse rotation := by
  unfold Function.LeftInverse
  decide
theorem rotation_right_inv : Function.RightInverse rotationInverse rotation := by
  unfold Function.RightInverse Function.LeftInverse
  decide
theorem face_table : forall d, rotation (edge d) = expectedFace d := by decide
end HigherValenceVacancy

namespace DisconnectedIsolates
def edge (d : Fin 2) : Fin 2 :=
  match d.val with
  | 0 => 1
  | 1 => 0
  | _ => d
def rotation (d : Fin 2) : Fin 2 :=
  match d.val with
  | 0 => 0
  | 1 => 1
  | _ => d
def rotationInverse (d : Fin 2) : Fin 2 :=
  match d.val with
  | 0 => 0
  | 1 => 1
  | _ => d
def expectedFace (d : Fin 2) : Fin 2 :=
  match d.val with
  | 0 => 1
  | 1 => 0
  | _ => d
theorem edge_involutive : Function.Involutive edge := by unfold Function.Involutive; decide
theorem edge_no_fixed : forall d, Not (edge d = d) := by decide
theorem rotation_left_inv : Function.LeftInverse rotationInverse rotation := by
  unfold Function.LeftInverse
  decide
theorem rotation_right_inv : Function.RightInverse rotationInverse rotation := by
  unfold Function.RightInverse Function.LeftInverse
  decide
theorem face_table : forall d, rotation (edge d) = expectedFace d := by decide
end DisconnectedIsolates

end Tests.FiniteFixtures
