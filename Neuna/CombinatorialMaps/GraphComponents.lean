module

public import Neuna.CombinatorialMaps.DisjointUnion

/-!
# Restriction to a graph component

Renumber each component's vertices by a finite ordinal, leaving ports unchanged.
-/

public section

namespace Neuna.CombinatorialMaps

noncomputable section

variable {n : ℕ} (M : Map4 n)

/-- The graph component of a vertex, represented by port zero. -/
def vertexComponent (v : Fin n) : GraphComponent M := Quot.mk _ (v, 0)

theorem vertexComponent_dart (d : Dart n) :
    vertexComponent M d.1 = Quot.mk (graphStep M) d := by
  obtain ⟨v,i⟩ := d
  have h (j : ZMod 4) : Quot.mk (graphStep M) (v,j) = Quot.mk _ (v,j+1) :=
    Quot.sound (Or.inr rfl)
  have hall : ∀ j : ZMod 4, j = 0 ∨ j = 0+1 ∨ j = 0+1+1 ∨ j = 0+1+1+1 := by decide
  rcases hall i with rfl | rfl | rfl | rfl
  · rfl
  · exact h 0
  · exact (h 0).trans (h _)
  · exact ((h 0).trans (h _)).trans (h _)

variable (c : GraphComponent M)

/-- Vertices in the given graph component. -/
abbrev ComponentVertex := {v // vertexComponent M v = c}

open scoped Classical in
def componentSize := Fintype.card (ComponentVertex M c)

open scoped Classical in
private def numbering : Fin (componentSize M c) ≃ ComponentVertex M c :=
  (Fintype.equivFin _).symm

private def embedDart (d : Dart (componentSize M c)) : Dart n :=
  ((numbering M c d.1).val, d.2)

private theorem embed_injective : Function.Injective (embedDart M c) := by
  intro a b h
  exact Prod.ext ((numbering M c).injective (Subtype.ext (congrArg Prod.fst h)))
    (show (embedDart M c a).2 = (embedDart M c b).2 from congrArg Prod.snd h)

private theorem stays (d : Dart (componentSize M c)) :
    vertexComponent M (M.edge (embedDart M c d)).1 = c := by
  rw [vertexComponent_dart, ← show Quot.mk (graphStep M) (embedDart M c d) =
    Quot.mk _ (M.edge (embedDart M c d)) from Quot.sound (Or.inl rfl), ← vertexComponent_dart]
  exact (numbering M c d.1).property

private def localEdge (d : Dart (componentSize M c)) : Dart (componentSize M c) :=
  ((numbering M c).symm ⟨_, stays M c d⟩, (M.edge (embedDart M c d)).2)

private theorem embed_edge (d : Dart (componentSize M c)) :
    embedDart M c (localEdge M c d) = M.edge (embedDart M c d) := by
  unfold localEdge
  simp only [embedDart, Equiv.apply_symm_apply]

private theorem localEdge_involutive : Function.Involutive (localEdge M c) := by
  intro d
  apply embed_injective M c
  rw [embed_edge, embed_edge, M.edge_involutive]

/-- The induced map on one graph component. -/
def componentMap : Map4 (componentSize M c) where
  edge := (localEdge_involutive M c).toPerm
  edge_involutive := localEdge_involutive M c
  edge_no_fixed d h := M.edge_no_fixed (embedDart M c d)
    ((embed_edge M c d).symm.trans (congrArg (embedDart M c) h))

/-- The original map is the disjoint union of its graph components. -/
def graphDecomposition : Decomposition M (componentMap M) where
  darts := (Equiv.sigmaProdDistrib (fun i => Fin (componentSize M i)) (ZMod 4)).symm.trans
    (Equiv.prodCongr ((Equiv.sigmaCongrRight (numbering M)).trans
      (Equiv.sigmaFiberEquiv (vertexComponent M))) (Equiv.refl _))
  edge i d := (embed_edge M i d).symm
  rotation _ _ := rfl

theorem componentSize_pos : 0 < componentSize M c := by
  classical
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨c.out.1, (vertexComponent_dart M c.out).trans c.out_eq⟩⟩

theorem componentMap_connected : Connected (componentMap M c) := by
  let := Fintype.ofFinite (GraphComponent M)
  have h (i : GraphComponent M) (_ : i ∈ Finset.univ) :
      1 ≤ graphComponentCount (componentMap M i) := by
    have : Nonempty (GraphComponent (componentMap M i)) :=
      ⟨Quot.mk _ (⟨0, componentSize_pos M i⟩, 0)⟩
    exact Nat.card_pos
  have he := (graphDecomposition M).graphComponentCount_eq
  have hs := (Finset.sum_eq_sum_iff_of_le h).mp (by
    rw [← he]
    simp [graphComponentCount, Nat.card_eq_fintype_card])
  have hu := (Nat.card_eq_one_iff_unique.mp (hs c (Finset.mem_univ _)).symm).1
  intro a b
  exact Quot.eq.mp (hu.elim _ _)

theorem isPlanar_iff_components :
    IsPlanar M ↔ ∀ i, IsPlanar (componentMap M i) := by
  exact (graphDecomposition M).isPlanar_iff

theorem isPlanar_iff_connected_components :
    IsPlanar M ↔ ∀ i, IsConnectedPlanar (componentMap M i) := by
  rw [isPlanar_iff_components]
  exact forall_congr' fun i =>
    isPlanar_iff_connectedPlanar _ (componentSize_pos M i) (componentMap_connected M i)

end
end Neuna.CombinatorialMaps
