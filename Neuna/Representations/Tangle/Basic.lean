/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.Link
public import Neuna.CombinatorialMaps.RotationMapSearch

/-!
# Combinatorial disk tangles

Interior darts use the established clockwise four-port convention. Boundary
indices specify counterclockwise order on one marked boundary circle; index
zero is distinguished. The boundary circle contributes no strand edges.

`TangleMap` is raw ribbon incidence data. To test disk admissibility, cap its
boundary ends at one exterior vertex, whose rotation follows boundary order.
`IsDiskPlanar` requires Euler equality for this capped occupied rotation map.
This is a combinatorial genus-zero certificate, following the library's Euler
convention; no theorem identifying it with an analytic disk embedding is claimed.
In particular, two crossing-free interlaced boundary arcs fail this condition.

`Tangle` adds that certificate, inherited arrows, overpasses and indexed source
circles. Circle nesting and a merged geometric exterior region are not encoded.
No coordinates, layout, polygon sampling, or rendering data occur in this layer.
-/

@[expose] public section
namespace Neuna.Representations

open Neuna.Clean
open Neuna.CombinatorialMaps

/-- Original incidences: four darts per crossing and one per boundary endpoint. -/
abbrev TangleDart (n m : ℕ) := Dart n ⊕ Fin (2 * m)

/-- The full dart count includes every boundary incidence exactly once. -/
theorem tangle_dart_card (n m : ℕ) : Fintype.card (TangleDart n m) = 4 * n + 2 * m := by
  simp [TangleDart, Dart, Fintype.card_sum, Fintype.card_prod, ZMod.card, Nat.mul_comm]

/-- Raw edge wiring with labeled clockwise interior ports and a marked boundary order. -/
structure TangleMap (n m : ℕ) where
  /-- Original edge involution, including boundary-to-boundary edges. -/
  edge : Equiv.Perm (TangleDart n m)
  /-- Every edge has two ends, and traversal twice restores the dart. -/
  edge_involutive : Function.Involutive edge
  /-- Loops at crossings still have two distinct dart incidences. -/
  edge_no_fixed : ∀ d, edge d ≠ d

namespace TangleMap
variable {n m : ℕ}

/-- Interior cyclic rotation; the exterior cap follows CCW boundary index order. -/
def capRotation (n m : ℕ) : Equiv.Perm (TangleDart n m) :=
  Equiv.sumCongr (rotatePerm n) (finRotate (2 * m))

/-- Cap all boundary ends at one exterior vertex, without adding strand edges.
For m = 0 there is no exterior vertex and no extra dart. -/
def capMap (M : TangleMap n m) : RotationMap (TangleDart n m) where
  edge := M.edge
  edge_involutive := M.edge_involutive
  edge_no_fixed := M.edge_no_fixed
  rotation := capRotation n m

/-- Combinatorial genus-zero certificate for the capped occupied ribbon map.
Componentwise Euler equality handles disconnected occupied components. Original
circles are separate decorations and do not contribute occupied darts here. -/
def IsDiskPlanar (M : TangleMap n m) : Prop :=
  M.capMap.vertexCount + M.capMap.faceCount =
    M.capMap.edgeCount + 2 * RotationMap.Search.componentCount M.capMap

/-- Disk admissibility is decidable on finite original incidence tables. -/
instance (M : TangleMap n m) : Decidable M.IsDiskPlanar :=
  inferInstanceAs (Decidable (_ = _))

/-- The rotation at an interior crossing agrees with the existing Map4 convention. -/
@[simp] theorem cap_rotation_interior (d : Dart n) :
    capRotation n m (Sum.inl d) = Sum.inl (rotate d) := rfl

/-- Exterior rotation advances in the prescribed CCW boundary order. -/
@[simp] theorem cap_rotation_boundary (b : Fin (2 * m)) :
    capRotation n m (Sum.inr b) = Sum.inr (finRotate (2 * m) b) := rfl

end TangleMap

/-- An oriented combinatorial tangle with n crossings and 2m boundary ends.

Nothing is asserted about the surface. Disk-ness is the predicate `TangleMap.IsDiskPlanar`,
decidable on finite incidence tables, so a consumer that needs it takes it as a hypothesis
rather than every construction being obliged to supply a proof. Smoothing traces retain the
source decorations without requiring their inherited arrows to be compatible.

Over and under are not stored. The interior rotation fixes only the cyclic port order, so
which passage is the overpass is extra data; the readers that need it (`signOf`, `toCode`)
take it as an explicit assignment of interior crossings. -/
structure Tangle (n m : ℕ) extends TangleMap n m where
  /-- The strand points toward the incident vertex. An interior port is entered by the
  strand; a boundary pseudo-vertex sits on the rim, so the same rule makes the strand
  point out of the disk. `strandEntersDisk` is the disk-relative reading. -/
  incoming : TangleDart n m → Bool
  /-- The two ends of each oriented source edge have opposite incoming values. -/
  incoming_edge : ∀ d, incoming (edge d) = !incoming d
  /-- The original passages use opposite interior ports with opposite arrows. -/
  incoming_opposite : ∀ d : Dart n, incoming (.inl (opposite d)) = !incoming (.inl d)
  /-- Free circles, separate from every dart-bearing component, in order. -/
  circles : List FreeCircleDecoration := []

namespace Tangle
variable {n m : ℕ}

/-- The number of free circles: the length of the circle list. -/
def freeCircles (T : Tangle n m) : ℕ := Neuna.Clean.Circle.count T.circles

/-- Inherited collision-word occurrences on original dart-free circles. Boundary and interior
smoothing joints contribute nothing to this source-only count. -/
def inheritedCollisionCount (T : Tangle n m) : Nat :=
  Neuna.Clean.Circle.collisionSum T.circles

/-- The strand enters the disk at this boundary end: true when it leaves the rim toward
the interior, so the word starts here. `incoming` is vertex-relative everywhere; this is
the disk-relative reading of the same datum, and the two differ by negation only. -/
def strandEntersDisk (T : Tangle n m) (b : Fin (2 * m)) : Bool := !T.incoming (.inr b)

/-- The over assignment the importer installs: at every imported crossing the incoming overpass is
interior port zero, so ports zero and two are over. `Tangle` stores no over/under data, so readers
that need an assignment (`signOf`, `toCode`, the smoothing tree) take this one for an imported
tangle. It is what `TangleTrace.root` installs, not a statement about tangles in general. -/
def importedOverChoice {n : Nat} : Fin n → Bool := fun _ => true

/-- The vertex-relative and disk-relative readings differ by negation and nothing else. -/
@[simp] theorem not_strandEntersDisk (T : Tangle n m) (b : Fin (2 * m)) :
    !T.strandEntersDisk b = T.incoming (.inr b) := by simp [strandEntersDisk]

end Tangle
end Neuna.Representations
