module

public import Neuna.CombinatorialMaps.Face
public import Neuna.CombinatorialMaps.Edge
public import Neuna.CombinatorialMaps.Connectivity
/-!
  Euler characteristic for 4-valent combinatorial maps.
 -/
@[expose] public section

namespace Neuna.CombinatorialMaps

/-- The Euler characteristic of the combinatorial map. -/
def eulerChar (M : Map4 n) : ℤ :=
  (n : ℤ) - (edgeCount M : ℤ) + (faceCount M : ℤ)

/-- The original spherical criterion for a single nonempty connected map. -/
def IsConnectedPlanar (M : Map4 n) : Prop :=
  0 < n ∧ Connected M ∧ eulerChar M = 2

/-- Each graph component contributes its own closed surface, including
its own faces. The empty map is planar. -/
def IsPlanar (M : Map4 n) : Prop :=
  eulerChar M = 2 * (graphComponentCount M : ℤ)

theorem eulerChar_eq (M : Map4 n) : eulerChar M = (faceCount M : ℤ) - n := by
  rw [eulerChar, edgeCount_eq]
  omega

theorem isPlanar_iff_faceCount (M : Map4 n) :
    IsPlanar M ↔ faceCount M = n + 2 * graphComponentCount M := by
  rw [IsPlanar, eulerChar_eq]
  omega

theorem isPlanar_iff_connectedPlanar (M : Map4 n) (hn : 0 < n) (hc : Connected M) :
    IsPlanar M ↔ IsConnectedPlanar M := by
  simp [IsPlanar, IsConnectedPlanar, hn, hc, graphComponentCount_eq_one M hn hc]

@[simp] theorem isPlanar_empty (M : Map4 0) : IsPlanar M := by
  simp [isPlanar_iff_faceCount, faceCount, faces]

end Neuna.CombinatorialMaps
