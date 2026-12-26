/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Clean.Circle

public import Neuna.CombinatorialMaps.Orientation

/-!
# Oriented diagrams on arbitrary orientable surfaces

The underlying map records only components with crossings. No planarity
or connectivity condition is imposed.
-/

@[expose] public section

namespace Neuna.Clean

open Neuna.CombinatorialMaps

/-- Crossing information and a strand orientation on a four-valent map. -/
structure OrientedDiagram (n : ℕ) extends Map4 n where
  /-- If true, ports 0 and 2 pass over. If false, ports 1 and 3 pass over. -/
  «over» : Fin n → Bool
  /-- Whether the oriented strand enters the vertex at this dart. -/
  incoming : Dart n → Bool
  /-- Both edge traversal and passage through a vertex exchange incoming and outgoing. -/
  consistent : IsOrientation toMap4 incoming
  /-- The crossing-free circles, in order. A circle with no direction and no label is
  `Neuna.Clean.Circle.unoriented`, so the list carries the count as well as the directions. -/
  circles : List Neuna.Clean.Circle := []

namespace OrientedDiagram

/-- The number of crossing-free circles. -/
def freeCircleTotal (D : OrientedDiagram n) : ℕ := Neuna.Clean.Circle.count D.circles

/-- Count all strand components, including those with no darts. -/
def componentCount (D : OrientedDiagram n) : ℕ :=
  Neuna.CombinatorialMaps.componentCount D.toMap4 + D.freeCircleTotal

/-- The unlink of m circles has no crossings. The unknot is unlink 1. -/
def unlink (m : ℕ) : OrientedDiagram 0 where
  toMap4 := oppositeMap 0
  «over» := Fin.elim0
  incoming d := Fin.elim0 d.1
  consistent := ⟨fun d => Fin.elim0 d.1, fun d => Fin.elim0 d.1⟩
  circles := Neuna.Clean.Circle.ofCount m

@[simp] theorem componentCount_unlink (m : ℕ) : (unlink m).componentCount = m := by
  have h : Neuna.CombinatorialMaps.componentCount (oppositeMap 0) = 0 := by decide
  simp [componentCount, freeCircleTotal, unlink, h, Neuna.Clean.Circle.count,
    Neuna.Clean.Circle.ofCount]

end OrientedDiagram
end Neuna.Clean
