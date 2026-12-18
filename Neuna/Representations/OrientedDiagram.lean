/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Orientation

/-!
# Oriented diagrams on arbitrary orientable surfaces

The underlying map records only components with crossings. No planarity
or connectivity condition is imposed.
-/

@[expose] public section

namespace Neuna.Representations

open Neuna.CombinatorialMaps

/-- Crossing information and a strand orientation on a four-valent map. -/
structure OrientedDiagram (n : ℕ) extends Map4 n where
  /-- If true, ports 0 and 2 pass over. If false, ports 1 and 3 pass over. -/
  «over» : Fin n → Bool
  /-- Whether the oriented strand enters the vertex at this dart. -/
  incoming : Dart n → Bool
  /-- Both edge traversal and passage through a vertex exchange incoming and outgoing. -/
  consistent : IsOrientation toMap4 incoming
  /-- Number of crossing-free circles, without an ordering or individual labels. -/
  freeCircles : ℕ

namespace OrientedDiagram

/-- Count all strand components, including those with no darts. -/
def componentCount (D : OrientedDiagram n) : ℕ :=
  Neuna.CombinatorialMaps.componentCount D.toMap4 + D.freeCircles

/-- The unlink of m circles has no crossings. The unknot is unlink 1. -/
def unlink (m : ℕ) : OrientedDiagram 0 where
  toMap4 := oppositeMap 0
  «over» := Fin.elim0
  incoming d := Fin.elim0 d.1
  consistent := ⟨fun d => Fin.elim0 d.1, fun d => Fin.elim0 d.1⟩
  freeCircles := m

@[simp] theorem componentCount_unlink (m : ℕ) : (unlink m).componentCount = m := by
  change Neuna.CombinatorialMaps.componentCount (oppositeMap 0) + m = m
  have h : Neuna.CombinatorialMaps.componentCount (oppositeMap 0) = 0 := by decide
  rw [h, zero_add]

end OrientedDiagram
end Neuna.Representations
