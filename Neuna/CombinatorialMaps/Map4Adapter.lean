/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.RotationMap
public import Neuna.CombinatorialMaps.Duality

/-!
# The four-valent specialization as a general rotation map

The adapter retains the original dart type and edge permutation. It changes
no existing `Map4` definition, proof, or reduction rule. Face and edge sets
agree literally. Occupied vertex orbits correspond to `Fin n`; this includes
`n = 0`, with no artificially inserted vertex or exterior face.
-/

@[expose] public section
namespace Neuna.CombinatorialMaps

variable {n : ℕ}

/-- View an existing fully occupied four-port map as an arbitrary-valence map. -/
def Map4.toRotationMap (M : Map4 n) : RotationMap (Dart n) where
  edge := M.edge
  edge_involutive := M.edge_involutive
  edge_no_fixed := M.edge_no_fixed
  rotation := rotatePerm n

/-- The adapter preserves the actual edge permutation, without relabeling. -/
@[simp] theorem Map4.toRotationMap_edge (M : Map4 n) : M.toRotationMap.edge = M.edge := rfl

/-- The adapter uses the existing positive port rotation. -/
@[simp] theorem Map4.toRotationMap_rotation (M : Map4 n) :
    M.toRotationMap.rotation = rotatePerm n := rfl

/-- Face traversal agrees literally with the existing `Map4` permutation. -/
@[simp] theorem Map4.toRotationMap_facePerm (M : Map4 n) :
    M.toRotationMap.facePerm = facePerm M := rfl

/-- Every original dart has exactly the same face in the general view. -/
@[simp] theorem Map4.toRotationMap_faceOf (M : Map4 n) (d : Dart n) :
    M.toRotationMap.faceOf d = faceOf M d := rfl

/-- The collections of faces agree, preserving disconnected orbit conventions. -/
@[simp] theorem Map4.toRotationMap_faces (M : Map4 n) : M.toRotationMap.faces = faces M := rfl

/-- The general view preserves the old face count, including the empty case. -/
@[simp] theorem Map4.toRotationMap_faceCount (M : Map4 n) :
    M.toRotationMap.faceCount = faceCount M := rfl

/-- Every edge retains both original dart incidences. -/
@[simp] theorem Map4.toRotationMap_edgeOf (M : Map4 n) (d : Dart n) :
    M.toRotationMap.edgeOf d = edgeOf M d := rfl

/-- The adapter preserves the complete edge collection. -/
@[simp] theorem Map4.toRotationMap_edges (M : Map4 n) : M.toRotationMap.edges = edges M := rfl

/-- The general view preserves the old edge count. -/
@[simp] theorem Map4.toRotationMap_edgeCount (M : Map4 n) :
    M.toRotationMap.edgeCount = edgeCount M := rfl

/-- The generators of graph connectivity are unchanged. -/
@[simp] theorem Map4.toRotationMap_graphStep (M : Map4 n) :
    M.toRotationMap.graphStep = graphStep M := rfl

/-- Graph connectivity agrees, rather than only its aggregate count. -/
@[simp] theorem Map4.toRotationMap_sameGraphComponent (M : Map4 n) (d e : Dart n) :
    M.toRotationMap.sameGraphComponent d e ↔ sameGraphComponent M d e := Iff.rfl

/-- Connectedness of the adapter is the original predicate. -/
@[simp] theorem Map4.toRotationMap_connected (M : Map4 n) :
    M.toRotationMap.Connected ↔ Connected M := Iff.rfl

/-- The occupied graph component count is preserved. -/
@[simp] theorem Map4.toRotationMap_graphComponentCount (M : Map4 n) :
    M.toRotationMap.graphComponentCount = graphComponentCount M := rfl

/-- Repeated four-port rotation keeps the vertex coordinate unchanged. -/
theorem rotatePerm_pow_fst (k : ℕ) (d : Dart n) : ((rotatePerm n ^ k) d).1 = d.1 := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => simpa [pow_succ, Equiv.Perm.mul_apply, rotatePerm, rotate] using ih (rotate d)

/-- Positive rotation cycles are exactly the four darts at one vertex. -/
theorem rotatePerm_sameCycle_iff (d e : Dart n) :
    (rotatePerm n).SameCycle d e ↔ d.1 = e.1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← hk, rotatePerm_pow_fst]
  · intro h
    obtain ⟨v, i⟩ := d
    obtain ⟨w, j⟩ := e
    change v = w at h
    subst w
    have cases : ∀ a b : ZMod 4,
        b = a ∨ b = a + 1 ∨ b = a + 1 + 1 ∨ b = a + 1 + 1 + 1 := by decide
    have step := (Equiv.Perm.SameCycle.refl (rotatePerm n) (v, i)).apply_right
    rcases cases i j with rfl | rfl | rfl | rfl
    · exact .refl _ _
    · exact step
    · exact step.apply_right
    · exact step.apply_right.apply_right

/-- General vertex orbit membership is equality of original vertex coordinates. -/
theorem Map4.toRotationMap_vertexOf_mem (M : Map4 n) (d e : Dart n) :
    e ∈ M.toRotationMap.vertexOf d ↔ e.1 = d.1 := by
  simp only [RotationMap.mem_vertexOf, toRotationMap_rotation, rotatePerm_sameCycle_iff]
  exact eq_comm

/-- Original vertices identify occupied vertex orbits, with no choice of dart numbering. -/
noncomputable def Map4.vertexOrbitEquiv (M : Map4 n) : Fin n ≃ M.toRotationMap.Vertex :=
  Equiv.ofBijective (fun v => ⟨M.toRotationMap.vertexOf (v, 0),
    M.toRotationMap.vertexOf_mem_vertices (v, 0)⟩) (by
    constructor
    · intro v w h
      have he := (M.toRotationMap.vertexOf_eq_iff (v, 0) (w, 0)).mp (congrArg Subtype.val h)
      exact (rotatePerm_sameCycle_iff _ _).mp he
    · rintro ⟨orbit, horbit⟩
      obtain ⟨d, _, hd⟩ := Finset.mem_image.mp horbit
      refine ⟨d.1, Subtype.ext ?_⟩
      change M.toRotationMap.vertexOf (d.1, 0) = orbit
      rw [← hd]
      exact (M.toRotationMap.vertexOf_eq_iff _ _).mpr
        ((rotatePerm_sameCycle_iff _ _).mpr rfl))

/-- Every original vertex gives exactly one general occupied vertex. -/
@[simp] theorem Map4.toRotationMap_vertexCount (M : Map4 n) :
    M.toRotationMap.vertexCount = n := by
  have h := Fintype.card_congr M.vertexOrbitEquiv
  simpa [RotationMap.vertexCount, RotationMap.Vertex] using h.symm

/-- Dual vertex orbits are the existing faces of the four-port map. -/
theorem Map4.dual_vertexOf (M : Map4 n) (d : Dart n) :
    M.toRotationMap.dual.vertexOf d = faceOf M d := rfl

/-- Dual faces recover exactly the original vertex orbits. -/
theorem Map4.dual_faceCount (M : Map4 n) : M.toRotationMap.dual.faceCount = n := by
  rw [RotationMap.dual_faceCount, M.toRotationMap_vertexCount]

/-- The general dual graph projection agrees with the established abstract dual API.
The same edge representative specification makes endpoint orientations agree as well. -/
theorem Map4.toRotationMap_dualGraph (M : Map4 n) :
    M.toRotationMap.dualGraph = dualGraph M := rfl

end Neuna.CombinatorialMaps
