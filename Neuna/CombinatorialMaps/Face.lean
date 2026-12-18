module

public import Neuna.CombinatorialMaps.Basic
/-!
# Faces of 4-valent combinatorial maps
-/
@[expose] public section


namespace Neuna.CombinatorialMaps
/- /-- The type of individual faces of a map. -/
-- Face definitions go here. -/
/-- The permutation whose cycles define combinatorial faces. -/
def facePerm (M : Map4 n) : Equiv.Perm (Dart n) :=
  M.edge.trans (rotatePerm n)

theorem facePerm_apply (M : Map4 n) (d : Dart n) :
    facePerm M d = faceNext M d := by
  rfl

/-- Whether two darts belong to the same face. -/
def sameFace (M : Map4 n) (d e : Dart n) : Prop :=
  (facePerm M).SameCycle d e

/-- The set of darts belonging to the face containing d. -/
def faceOf (M : Map4 n) (d : Dart n) :
    Finset (Dart n) :=
  Finset.univ.filter ((facePerm M).SameCycle d)

/-- The collection of all combinatorial faces of a map. -/
def faces (M : Map4 n) : Finset (Finset (Dart n)) :=
  Finset.univ.image (faceOf M)

abbrev Face (M : Map4 n) :=
  {f : Finset (Dart n) // f ∈ faces M}

/-- The number of faces of a map. -/
def faceCount (M : Map4 n) : ℕ :=
  (faces M).card
/-- The degrees of all faces, including multiplicities. -/
def faceDegrees (M : Map4 n) : Multiset ℕ :=
  (faces M).val.map Finset.card

/-- The degrees of all faces, sorted in ascending order. -/
def faceDegreesSorted (M : Map4 n) : List ℕ :=
  (faceDegrees M).sort (· ≤ ·)

/-!
## Face theory: pending theorems

### Elementary properties

TODO: sameFace is an equivalence relation.
  - Reflexive
  - Symmetric
  - Transitive

TODO: Every dart belongs to its own face.

TODO: Two darts belong to the same face if and only if
      their faceOf sets are equal.

TODO: Every face is nonempty.

### Partition properties

TODO: Distinct faces are disjoint.

TODO: The union of all faces is the entire dart set.

TODO: Every dart belongs to exactly one face.

### Counting theorems

TODO: The sum of all face degrees is 4 * n.

TODO: The sum of all vertex degrees is equal to
      the sum of all face degrees.

TODO: For n > 0, 1 ≤ faceCount M ≤ 4 * n.

### Small faces and local geometry

TODO: A dart belongs to a monogonal face if and only if
      it is a fixed point of facePerm.

TODO: Characterize bigonal faces in terms of edge
      and rotation permutations.

TODO: Characterize triangular faces similarly.

### Euler characteristic and curvature
These require additional connectivity and genus definitions.

TODO: The Euler characteristic is even.

TODO: For a connected, nonempty map,
      the Euler characteristic is at most 2.

TODO: If f_k is the number of faces of degree k,
      then the sum of (4 - k) * f_k equals 4 * χ.

TODO: For a connected spherical map,
      this sum equals 8.

TODO: A spherical map without monogons or bigons
      has at least eight triangular faces.

### Geometric correspondence (long-term)

TODO: Establish the correspondence between combinatorial
      faces and the topological faces of the associated
      cellular embedding (Heffter–Edmonds principle).
--/
end Neuna.CombinatorialMaps
