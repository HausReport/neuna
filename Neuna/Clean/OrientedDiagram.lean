/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Clean.Circle

public import Neuna.CombinatorialMaps.Orientation
public import Neuna.CombinatorialMaps.Face

/-!
# Oriented diagrams on arbitrary orientable surfaces

The underlying map records only components with crossings. No planarity
or connectivity condition is imposed. An optional dart designates one local face
orbit as exterior; it does not place disconnected components or crossing-free circles.
-/

@[expose] public section

namespace Neuna.Clean

open Neuna.CombinatorialMaps

/-- Crossing information and a strand orientation on a four-valent map. -/
structure OrientedDiagram (n : ℕ) extends Map4 n where
  /-- Whether the oriented strand enters the vertex at this dart. -/
  incoming : Dart n → Bool
  /-- Both edge traversal and passage through a vertex exchange incoming and outgoing. -/
  consistent : IsOrientation toMap4 incoming
  /-- The crossing-free circles, in order. A circle with no direction and no label is
  `Neuna.Clean.Circle.unoriented`, so the list carries the count as well as the directions. -/
  circles : List Neuna.Clean.Circle := []
  /-- Representative of the selected local exterior face orbit. Without written traversal
  data, default to the departing dart at vertex zero on the port-0 passage: port zero if
  outgoing, its opposite otherwise. No crossings means no dart and hence `none`.
  This selection neither certifies planarity nor resolves disconnected-component placement. -/
  exteriorDart : Option (Dart n) :=
    if h : 0 < n then
      let d : Dart n := (⟨0, h⟩, 0)
      some (if incoming d then opposite d else d)
    else none

namespace OrientedDiagram

/-- Select a different exterior face by any representative dart, preserving the map,
source orientation and original circles. This only changes the selected local face orbit. -/
def withExteriorDart (D : OrientedDiagram n) (d : Dart n) : OrientedDiagram n :=
  { D with exteriorDart := some d }

/-- The selected local face orbit, or `none` when no representative is selected.
For a departing dart, `faceNext = rotate ∘ edge` with clockwise rotation follows the
left side of the directed edge. Gauss import therefore selects the opposite of its first
incoming occurrence, not that incoming dart itself. No disconnected face merging,
circle placement, or planarity assertion is supplied by this accessor. -/
def exteriorFace (D : OrientedDiagram n) : Option (Finset (Dart n)) :=
  D.exteriorDart.map (faceOf D.toMap4)

/-- Exterior reassignment leaves all original edge incidences unchanged. -/
@[simp] theorem with_exterior_dart_to_map4 (D : OrientedDiagram n) (d : Dart n) :
    (D.withExteriorDart d).toMap4 = D.toMap4 := rfl

/-- Exterior reassignment retains every original orientation bit. -/
@[simp] theorem with_exterior_dart_incoming (D : OrientedDiagram n) (d : Dart n) :
    (D.withExteriorDart d).incoming = D.incoming := rfl

/-- Exterior reassignment retains the original circle list and all its decorations. -/
@[simp] theorem with_exterior_dart_circles (D : OrientedDiagram n) (d : Dart n) :
    (D.withExteriorDart d).circles = D.circles := rfl

/-- The number of crossing-free circles. -/
def freeCircleTotal (D : OrientedDiagram n) : ℕ := Neuna.Clean.Circle.count D.circles

/-- Count all strand components, including those with no darts. -/
def componentCount (D : OrientedDiagram n) : ℕ :=
  Neuna.CombinatorialMaps.componentCount D.toMap4 + D.freeCircleTotal

/-- The unlink of m circles has no crossings. The unknot is unlink 1. -/
def unlink (m : ℕ) : OrientedDiagram 0 where
  toMap4 := oppositeMap 0
  incoming d := Fin.elim0 d.1
  consistent := ⟨fun d => Fin.elim0 d.1, fun d => Fin.elim0 d.1⟩
  circles := Neuna.Clean.Circle.ofCount m

@[simp] theorem componentCount_unlink (m : ℕ) : (unlink m).componentCount = m := by
  have h : Neuna.CombinatorialMaps.componentCount (oppositeMap 0) = 0 := by decide
  simp [componentCount, freeCircleTotal, unlink, h, Neuna.Clean.Circle.count,
    Neuna.Clean.Circle.ofCount]

end OrientedDiagram
end Neuna.Clean
