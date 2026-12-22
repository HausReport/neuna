/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Neuna.GraphTheory.Incidence

/-!
# Finite rotation maps

A rotation map records occupied darts, an edge pairing, and cyclic rotation.
Rotation cycles are occupied vertices of arbitrary positive valence. Loops,
parallel edges, and disconnected maps are allowed. No planarity is assumed.
Isolated vertices, allocated vacant slots, crossing-free circles, an exterior
face, and geometric nesting are not encoded. In particular, empty dart data
has no face orbits, whereas an empty plane drawing has one exterior region.

The face permutation is rotation after edge, matching `Map4` and the Python
fixture convention. Duality here is componentwise ribbon-map duality, not
merging disconnected exterior regions into the ordinary geometric plane dual.
-/

@[expose] public section

namespace Neuna.CombinatorialMaps

/-- A finite occupied-dart map with arbitrary cyclic vertex valences. -/
structure RotationMap (D : Type*) [Fintype D] where
  /-- The permutation pairing the two incidences of every edge. -/
  edge : Equiv.Perm D
  /-- Edge traversal twice returns to the same dart. -/
  edge_involutive : Function.Involutive edge
  /-- Edges have two distinct incidences, even for loops. -/
  edge_no_fixed : ∀ d, edge d ≠ d
  /-- Positive rotation at vertices; singleton cycles represent degree one. -/
  rotation : Equiv.Perm D

namespace RotationMap

variable {D : Type*} [Fintype D] (M : RotationMap D)

/-- Positive face traversal: cross the edge, then rotate at its endpoint. -/
def facePerm : Equiv.Perm D := M.edge.trans M.rotation

/-- One graph movement, either across an edge or around a vertex. -/
def graphStep (d e : D) : Prop := e = M.edge d ∨ e = M.rotation d

/-- Underlying graph connectivity, allowing all turns at vertices. -/
def sameGraphComponent (d e : D) : Prop := Relation.EqvGen M.graphStep d e

/-- Dart-indexed connectedness; empty maps satisfy this vacuously. -/
def Connected : Prop := ∀ d e, M.sameGraphComponent d e

/-- Components of occupied darts; no extra isolated vertices are inserted. -/
abbrev GraphComponent := Quot M.graphStep

/-- The number of occupied graph components. -/
noncomputable def graphComponentCount : ℕ := Nat.card M.GraphComponent

/-- The embedded dual retains darts and edges and rotates along primal faces. -/
def dual : RotationMap D where
  edge := M.edge
  edge_involutive := M.edge_involutive
  edge_no_fixed := M.edge_no_fixed
  rotation := M.facePerm

/-- Dual face traversal is exactly primal vertex rotation, without relabeling. -/
@[simp] theorem dual_facePerm : M.dual.facePerm = M.rotation := by
  ext d
  change M.rotation (M.edge (M.edge d)) = M.rotation d
  rw [M.edge_involutive]

/-- The same-dart convention makes double duality literal equality of maps. -/
@[simp] theorem dual_dual : M.dual.dual = M := by
  have h := M.dual_facePerm
  cases M
  unfold dual
  congr 1

/-- Any path in the embedded dual is a path in the primal occupied graph. -/
theorem sameGraphComponent_of_dual {d e : D}
    (h : M.dual.sameGraphComponent d e) : M.sameGraphComponent d e := by
  induction h with
  | rel a b hab =>
    rcases hab with h | h
    · exact .rel _ _ (Or.inl h)
    · subst b
      exact .trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij

/-- Componentwise ribbon duality preserves connectivity of each pair of darts.
This does not claim connectedness of the geometric plane dual of a disconnected drawing. -/
@[simp] theorem dual_sameGraphComponent (d e : D) :
    M.dual.sameGraphComponent d e ↔ M.sameGraphComponent d e := by
  constructor
  · exact M.sameGraphComponent_of_dual
  · intro h
    apply M.dual.sameGraphComponent_of_dual
    simpa only [dual_dual] using h

/-- Dart-indexed connectedness is preserved under embedded duality. -/
@[simp] theorem dual_connected : M.dual.Connected ↔ M.Connected := by
  simp only [Connected, dual_sameGraphComponent]

variable [DecidableEq D]

/-- The occupied vertex containing a dart, as its positive rotation orbit. -/
def vertexOf (d : D) : Finset D := Finset.univ.filter (M.rotation.SameCycle d)

/-- The face containing a dart, as its positive face-permutation orbit. -/
def faceOf (d : D) : Finset D := Finset.univ.filter (M.facePerm.SameCycle d)

/-- The edge containing a dart, preserving the two incidences of a loop. -/
def edgeOf (d : D) : Finset D := {d, M.edge d}

/-- Every edge has two incidences, even when both meet the same occupied vertex. -/
theorem edgeOf_card (d : D) : (M.edgeOf d).card = 2 := by
  exact Finset.card_pair (Ne.symm (M.edge_no_fixed d))

/-- All occupied vertices, represented by their dart orbits. -/
def vertices : Finset (Finset D) := Finset.univ.image M.vertexOf

/-- All combinatorial faces, independently for each component. -/
def faces : Finset (Finset D) := Finset.univ.image M.faceOf

/-- All edges, preserving parallel edges through their different dart pairs. -/
def edges : Finset (Finset D) := Finset.univ.image M.edgeOf

/-- The type of occupied vertex orbits. -/
abbrev Vertex := {v // v ∈ M.vertices}

/-- The number of occupied vertices. -/
def vertexCount : ℕ := M.vertices.card

/-- The number of face orbits; this is not a disconnected plane-region count. -/
def faceCount : ℕ := M.faces.card

/-- The number of edges. -/
def edgeCount : ℕ := M.edges.card

/-- Membership in a vertex orbit is rotation-cycle membership. -/
@[simp] theorem mem_vertexOf (d e : D) : e ∈ M.vertexOf d ↔ M.rotation.SameCycle d e := by
  simp [vertexOf]

/-- A dart belongs to the orbit of its own vertex. -/
theorem vertexOf_mem_vertices (d : D) : M.vertexOf d ∈ M.vertices :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Orbit equality is equivalent to belonging to the same occupied vertex. -/
theorem vertexOf_eq_iff (d e : D) :
    M.vertexOf d = M.vertexOf e ↔ M.rotation.SameCycle d e := by
  constructor
  · intro h
    apply (M.mem_vertexOf d e).mp
    rw [h]
    exact (M.mem_vertexOf e e).mpr (.refl _ _)
  · intro h
    ext x
    rw [mem_vertexOf, mem_vertexOf]
    exact ⟨h.symm.trans, h.trans⟩

/-- Primal faces become dual vertices on the identical dart set. -/
@[simp] theorem dual_vertexOf (d : D) : M.dual.vertexOf d = M.faceOf d := rfl

/-- Primal vertices become dual faces on the identical dart set. -/
@[simp] theorem dual_faceOf (d : D) : M.dual.faceOf d = M.vertexOf d := by
  simp only [faceOf, dual_facePerm, vertexOf]

/-- Duality exchanges the complete collections of vertex and face orbits. -/
@[simp] theorem dual_vertices : M.dual.vertices = M.faces := rfl

/-- Dual faces are precisely the primal occupied vertices. -/
@[simp] theorem dual_faces : M.dual.faces = M.vertices := by
  change Finset.univ.image (fun d => M.dual.faceOf d) =
    Finset.univ.image (fun d => M.vertexOf d)
  simp only [dual_faceOf]

/-- Duality leaves every dart-labeled edge unchanged. -/
@[simp] theorem dual_edges : M.dual.edges = M.edges := rfl

/-- Dual vertex count equals primal combinatorial face count. -/
@[simp] theorem dual_vertexCount : M.dual.vertexCount = M.faceCount := rfl

/-- Dual face count equals primal occupied vertex count. -/
@[simp] theorem dual_faceCount : M.dual.faceCount = M.vertexCount := by
  simp only [faceCount, dual_faces, vertexCount]

/-- Edge counts are preserved by embedded duality. -/
@[simp] theorem dual_edgeCount : M.dual.edgeCount = M.edgeCount := rfl

/-- The type of combinatorial faces, excluding extra geometric exterior regions. -/
abbrev Face := {f // f ∈ M.faces}

/-- The type of dart-labeled edges. -/
abbrev Edge := {e // e ∈ M.edges}

/-- The combinatorial face incident to a given dart. -/
def faceIndex (d : D) : M.Face :=
  ⟨M.faceOf d, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Every edge has a representative dart; the edge set is defined as an image. -/
theorem exists_edgeRep (e : M.Edge) : ∃ d : D, M.edgeOf d = e.val := by
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp e.property
  exact ⟨d, hd⟩

/-- A specification-only representative; executable code should choose a finite ordering. -/
noncomputable def edgeRep (e : M.Edge) : D := Classical.choose (M.exists_edgeRep e)

/-- The abstract dual projection forgets cyclic orders but keeps dart-labeled edges. -/
noncomputable def dualGraph : Neuna.GraphTheory.EndpointGraph M.Face M.Edge where
  tail := fun e => M.faceIndex (M.edgeRep e)
  head := fun e => M.faceIndex (M.edge (M.edgeRep e))

/-- Reverse all vertex cyclic orders while retaining the same edge incidences. -/
def reverseRotation : RotationMap D where
  edge := M.edge
  edge_involutive := M.edge_involutive
  edge_no_fixed := M.edge_no_fixed
  rotation := M.rotation.symm

/-- An embedded-map isomorphism preserves dart pairing and positive vertex rotation. -/
structure Iso {E : Type*} [Fintype E] (N : RotationMap E) where
  /-- Correspondence between individual dart incidences. -/
  darts : D ≃ E
  /-- The correspondence respects edge pairing, retaining loops and multiplicity. -/
  edge_comm : ∀ d, darts (M.edge d) = N.edge (darts d)
  /-- The correspondence respects cyclic order rather than only abstract adjacency. -/
  rotation_comm : ∀ d, darts (M.rotation d) = N.rotation (darts d)

end RotationMap
end Neuna.CombinatorialMaps
