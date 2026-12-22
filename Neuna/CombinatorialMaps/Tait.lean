/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.OrderedBoundary
public import Neuna.CombinatorialMaps.Checkerboard

/-!
# Tait graphs with retained crossing incidences

Fix an actual checkerboard coloring. Abstract Tait graphs have one vertex for
every face of the selected color and one labeled edge per original crossing.
The embedded version uses colored face-corner darts: opposite corners form an
edge and positive original face traversal supplies the cyclic vertex order.
Repeated corners remain distinct darts, so loops and parallel edges survive.
This construction uses combinatorial face orbits, not disconnected geometric
regions, and carries no crossing assignments or strand orientation data.
-/

@[expose] public section
namespace Neuna.CombinatorialMaps

variable {n : ℕ} (M : Map4 n) (c : Face M → ZMod 2)

/-- Face color changes on rotating one port, under a checkerboard coloring. -/
theorem checkerboard_color_rotate (hc : IsCheckerboard M c) (d : Dart n) :
    c (faceIndex M (rotate d)) = 1 - c (faceIndex M d) := by
  rw [faceIndex_rotate]
  have h := hc d
  linear_combination h

/-- Two successive rotations are the original opposite-port involution. -/
theorem rotate_rotate (d : Dart n) : rotate (rotate d) = opposite d := by
  rcases d with ⟨v, p⟩
  simp only [rotate, opposite, Prod.mk.injEq, true_and]
  ring

/-- Opposite face corners have the same color, including repeated faces. -/
theorem checkerboard_color_opposite (hc : IsCheckerboard M c) (d : Dart n) :
    c (faceIndex M (opposite d)) = c (faceIndex M d) := by
  rw [← rotate_rotate, checkerboard_color_rotate M c hc, checkerboard_color_rotate M c hc]
  ring

/-- Sector colors alternate in their original port-indexed order. -/
theorem Map4.sectorFaces_color_next (hc : IsCheckerboard M c) (v : Fin n) (p : ZMod 4) :
    c (M.sectorFaces v (p + 1)) = 1 - c (M.sectorFaces v p) := by
  simpa [sectorFaces, rotate] using checkerboard_color_rotate M c hc (v, p + 1)

/-- The two selected-color sectors in clockwise port order, retaining repeated faces. -/
def Map4.coloredSectorFaces (color : ZMod 2) (v : Fin n) : List (Face M) :=
  ((List.finRange 4).map (fun p => M.sectorFaces v (p.val : ZMod 4))).filter
    (fun f => c f = color)

/-- A checkerboard-colored crossing has exactly two sectors of either color. -/
theorem Map4.coloredSectorFaces_length (hc : IsCheckerboard M c) (color : ZMod 2)
    (v : Fin n) : (M.coloredSectorFaces c color v).length = 2 := by
  have finite : ∀ (f : ZMod 4 → ZMod 2),
      (∀ p, f (p + 1) = 1 - f p) → ∀ color,
      (((List.finRange 4).map (fun p => f (p.val : ZMod 4))).filter
        (fun x => x = color)).length = 2 := by decide
  have h := finite (fun p => c (M.sectorFaces v p))
    (fun p => M.sectorFaces_color_next c hc v p) color
  simpa [coloredSectorFaces, List.filter_map, Function.comp_def] using h

/-- The face vertices of the selected Tait graph, retaining isolated vertices. -/
abbrev TaitVertex (color : ZMod 2) := {f : Face M // c f = color}

/-- A colored face-corner incidence; two opposite such darts form each Tait edge. -/
abbrev TaitDart (color : ZMod 2) := {d : Dart n // c (faceIndex M d) = color}

/-- Select the first of the two same-colored opposite corners at each crossing. -/
def taitCorner (color : ZMod 2) (v : Fin n) : Dart n :=
  if c (faceIndex M (v, 0)) = color then (v, 0) else (v, 1)

/-- The selected corner really has the requested color. -/
theorem taitCorner_color (hc : IsCheckerboard M c) (color : ZMod 2) (v : Fin n) :
    c (faceIndex M (taitCorner M c color v)) = color := by
  unfold taitCorner
  split_ifs with h
  · exact h
  · have binary : ∀ a b : ZMod 2, a ≠ b → 1 - a = b := by decide
    have hr := checkerboard_color_rotate M c hc (v, 0)
    change c (faceIndex M (v, 1)) = 1 - c (faceIndex M (v, 0)) at hr
    exact hr.trans (binary _ _ h)

/-- Abstract Tait multigraph. Its edges are original vertex labels, not primal edges. -/
def taitGraph (hc : IsCheckerboard M c) (color : ZMod 2) :
    Neuna.GraphTheory.EndpointGraph (TaitVertex M c color) (Fin n) where
  tail := fun v => ⟨faceIndex M (taitCorner M c color v), taitCorner_color M c hc color v⟩
  head := fun v => ⟨faceIndex M (opposite (taitCorner M c color v)), by
    rw [checkerboard_color_opposite M c hc]
    exact taitCorner_color M c hc color v⟩

/-- The abstract construction has precisely one edge per crossing, regardless of loops. -/
theorem taitGraph_edge_count : Fintype.card (Fin n) = n := Fintype.card_fin n

/-- Embedded Tait map on colored corner darts, with positive face-boundary rotation. -/
def taitMap (hc : IsCheckerboard M c) (color : ZMod 2) : RotationMap (TaitDart M c color) where
  edge :=
    { toFun := fun d => ⟨opposite d.val, by
        rw [checkerboard_color_opposite M c hc]; exact d.property⟩
      invFun := fun d => ⟨opposite d.val, by
        rw [checkerboard_color_opposite M c hc]; exact d.property⟩
      left_inv := fun d => Subtype.ext (opposite_involutive d.val)
      right_inv := fun d => Subtype.ext (opposite_involutive d.val) }
  edge_involutive := fun d => Subtype.ext (opposite_involutive d.val)
  edge_no_fixed := fun d h => opposite_no_fixed d.val (congrArg Subtype.val h)
  rotation :=
    { toFun := fun d => ⟨facePerm M d.val, by rw [faceIndex_facePerm]; exact d.property⟩
      invFun := fun d => ⟨(facePerm M).symm d.val, by
        have h := faceIndex_facePerm M ((facePerm M).symm d.val)
        simp only [Equiv.apply_symm_apply] at h
        rw [← h]; exact d.property⟩
      left_inv := fun d => Subtype.ext ((facePerm M).left_inv d.val)
      right_inv := fun d => Subtype.ext ((facePerm M).right_inv d.val) }

/-- Tait rotation follows the ordered original face boundary, without renumbering darts. -/
@[simp] theorem taitMap_rotation (hc : IsCheckerboard M c) (color : ZMod 2)
    (d : TaitDart M c color) :
    ((taitMap M c hc color).rotation d).val = facePerm M d.val := rfl

/-- Tait edges join the two opposite corners of their original crossing. -/
@[simp] theorem taitMap_edge (hc : IsCheckerboard M c) (color : ZMod 2)
    (d : TaitDart M c color) :
    ((taitMap M c hc color).edge d).val = opposite d.val := rfl

/-- Label a Tait dart by its original crossing; traversing its edge preserves this label. -/
theorem taitMap_edge_crossing (hc : IsCheckerboard M c) (color : ZMod 2)
    (d : TaitDart M c color) :
    ((taitMap M c hc color).edge d).val.1 = d.val.1 := rfl

/-- Every colored corner is one of the selected crossing's two opposite incidences. -/
theorem taitDart_cases (hc : IsCheckerboard M c) (color : ZMod 2)
    (d : TaitDart M c color) :
    d.val = taitCorner M c color d.val.1 ∨
      d.val = opposite (taitCorner M c color d.val.1) := by
  have finite : ∀ (f : ZMod 4 → ZMod 2),
      (∀ p, f (p + 1) = 1 - f p) → ∀ color p, f p = color →
      p = (if f 0 = color then 0 else 1) ∨
        p = (if f 0 = color then 0 else 1) + 2 := by decide
  have h := finite (fun p => c (faceIndex M (d.val.1, p)))
    (fun p => checkerboard_color_rotate M c hc (d.val.1, p)) color d.val.2 d.property
  by_cases hf : c (faceIndex M (d.val.1, 0)) = color
  · simpa [taitCorner, opposite, Prod.ext_iff, hf] using h
  · simpa [taitCorner, opposite, Prod.ext_iff, hf] using h

/-- A stable colored incidence at a specified original crossing. -/
def taitSelectedDart (hc : IsCheckerboard M c) (color : ZMod 2) (v : Fin n) :
    TaitDart M c color := ⟨taitCorner M c color v, taitCorner_color M c hc color v⟩

/-- Selected incidences retain the original crossing label. -/
@[simp] theorem taitSelectedDart_crossing (hc : IsCheckerboard M c) (color : ZMod 2)
    (v : Fin n) : (taitSelectedDart M c hc color v).val.1 = v := by
  unfold taitSelectedDart taitCorner
  split_ifs <;> rfl

/-- The edge associated to a crossing, retaining loops and parallel-edge identities. -/
def taitCrossingEdge (hc : IsCheckerboard M c) (color : ZMod 2) (v : Fin n) :
    (taitMap M c hc color).Edge :=
  ⟨(taitMap M c hc color).edgeOf (taitSelectedDart M c hc color v),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Each Tait dart lies on the edge of exactly its original crossing. -/
theorem taitMap_edgeOf_crossing (hc : IsCheckerboard M c) (color : ZMod 2)
    (d : TaitDart M c color) :
    (taitMap M c hc color).edgeOf d =
      (taitMap M c hc color).edgeOf (taitSelectedDart M c hc color d.val.1) := by
  rcases taitDart_cases M c hc color d with h | h
  · have hd : d = taitSelectedDart M c hc color d.val.1 := Subtype.ext h
    conv_lhs => rw [hd]
  · have hd : d = (taitMap M c hc color).edge
        (taitSelectedDart M c hc color d.val.1) := Subtype.ext h
    conv_lhs => rw [hd]
    unfold RotationMap.edgeOf
    rw [(taitMap M c hc color).edge_involutive]
    exact Finset.pair_comm _ _

/-- Original crossings are in bijection with embedded Tait edges. -/
noncomputable def taitEdgeEquiv (hc : IsCheckerboard M c) (color : ZMod 2) :
    Fin n ≃ (taitMap M c hc color).Edge :=
  Equiv.ofBijective (taitCrossingEdge M c hc color) (by
    constructor
    · intro v w h
      have hm : taitSelectedDart M c hc color v ∈
          (taitMap M c hc color).edgeOf (taitSelectedDart M c hc color w) := by
        rw [← show (taitMap M c hc color).edgeOf (taitSelectedDart M c hc color v) =
          (taitMap M c hc color).edgeOf (taitSelectedDart M c hc color w) from
          congrArg Subtype.val h]
        simp [RotationMap.edgeOf]
      simp only [RotationMap.edgeOf, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · simpa [opposite] using congrArg (fun d : TaitDart M c color => d.val.1) h
      · simpa [opposite] using congrArg (fun d : TaitDart M c color => d.val.1) h
    · rintro ⟨edge, he⟩
      obtain ⟨d, _, hd⟩ := Finset.mem_image.mp he
      refine ⟨d.val.1, Subtype.ext ?_⟩
      change (taitMap M c hc color).edgeOf (taitSelectedDart M c hc color d.val.1) = edge
      rw [← hd]
      exact (taitMap_edgeOf_crossing M c hc color d).symm)

/-- Embedded Tait maps have exactly one dart-labeled edge per original crossing. -/
theorem taitMap_edgeCount (hc : IsCheckerboard M c) (color : ZMod 2) :
    (taitMap M c hc color).edgeCount = n := by
  have h := Fintype.card_congr (taitEdgeEquiv M c hc color)
  simpa [RotationMap.edgeCount, RotationMap.Edge] using h.symm

/-- Every power of Tait rotation follows the corresponding original face traversal. -/
theorem taitMap_rotation_pow (hc : IsCheckerboard M c) (color : ZMod 2)
    (k : ℕ) (d : TaitDart M c color) :
    (((taitMap M c hc color).rotation ^ k) d).val = (facePerm M ^ k) d.val := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    simpa [pow_succ, Equiv.Perm.mul_apply] using ih ((taitMap M c hc color).rotation d)

/-- Embedded Tait vertices are exactly the original colored face orbits. -/
theorem taitMap_sameVertex (hc : IsCheckerboard M c) (color : ZMod 2)
    (d e : TaitDart M c color) :
    (taitMap M c hc color).rotation.SameCycle d e ↔
      (facePerm M).SameCycle d.val e.val := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hv := congrArg Subtype.val hk
    rw [taitMap_rotation_pow] at hv
    rw [← hv]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have he : ((taitMap M c hc color).rotation ^ k) d = e := by
      apply Subtype.ext
      rw [taitMap_rotation_pow, hk]
    rw [← he]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right

/-- The original incident face is constant along embedded Tait vertex rotation. -/
theorem taitMap_incidentFace (hc : IsCheckerboard M c) (color : ZMod 2)
    (d : TaitDart M c color) :
    faceIndex M (((taitMap M c hc color).rotation d).val) = faceIndex M d.val :=
  faceIndex_facePerm M d.val

/-- Equality of incident face objects is precisely positive face-cycle membership. -/
theorem faceIndex_eq_iff_sameCycle (d e : Dart n) :
    faceIndex M d = faceIndex M e ↔ (facePerm M).SameCycle d e := by
  constructor
  · intro h
    exact (M.toRotationMap.dual.vertexOf_eq_iff d e).mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact (M.toRotationMap.dual.vertexOf_eq_iff d e).mpr h

/-- Choose an anchor only to identify an abstract face with its embedded vertex orbit. -/
noncomputable def taitFaceDart (color : ZMod 2) (f : TaitVertex M c color) :
    TaitDart M c color :=
  ⟨Classical.choose (faceIndex_surjective M f.val), by
    rw [Classical.choose_spec (faceIndex_surjective M f.val)]
    exact f.property⟩

/-- The specification-only anchor belongs to its requested colored face. -/
theorem taitFaceDart_face (color : ZMod 2) (f : TaitVertex M c color) :
    faceIndex M (taitFaceDart M c color f).val = f.val :=
  Classical.choose_spec (faceIndex_surjective M f.val)

/-- Colored original faces correspond exactly to embedded Tait vertex orbits. -/
noncomputable def taitVertexEquiv (hc : IsCheckerboard M c) (color : ZMod 2) :
    TaitVertex M c color ≃ (taitMap M c hc color).Vertex :=
  Equiv.ofBijective (fun f =>
    ⟨(taitMap M c hc color).vertexOf (taitFaceDart M c color f),
      (taitMap M c hc color).vertexOf_mem_vertices _⟩) (by
    constructor
    · intro f g h
      have hs := (taitMap M c hc color).vertexOf_eq_iff _ _ |>.mp (congrArg Subtype.val h)
      have hf := (faceIndex_eq_iff_sameCycle M _ _).mpr
        ((taitMap_sameVertex M c hc color _ _).mp hs)
      rw [taitFaceDart_face, taitFaceDart_face] at hf
      exact Subtype.ext hf
    · rintro ⟨orbit, ho⟩
      obtain ⟨d, _, hd⟩ := Finset.mem_image.mp ho
      let f : TaitVertex M c color := ⟨faceIndex M d.val, d.property⟩
      refine ⟨f, Subtype.ext ?_⟩
      change (taitMap M c hc color).vertexOf (taitFaceDart M c color f) = orbit
      rw [← hd]
      apply (taitMap M c hc color).vertexOf_eq_iff _ _ |>.mpr
      apply (taitMap_sameVertex M c hc color _ _).mpr
      exact (faceIndex_eq_iff_sameCycle M _ _).mp (taitFaceDart_face M c color f))

/-- The embedded vertex count includes every original face of the chosen color. -/
theorem taitMap_vertexCount (hc : IsCheckerboard M c) (color : ZMod 2) :
    (taitMap M c hc color).vertexCount = Fintype.card (TaitVertex M c color) := by
  have h := Fintype.card_congr (taitVertexEquiv M c hc color)
  simpa [RotationMap.vertexCount, RotationMap.Vertex] using h.symm

/-- The abstract tail is exactly the face at the selected embedded corner. -/
theorem taitGraph_tail_incidence (hc : IsCheckerboard M c) (color : ZMod 2) (v : Fin n) :
    ((taitGraph M c hc color).tail v).val =
      faceIndex M (taitSelectedDart M c hc color v).val := rfl

/-- The abstract head is exactly the face at the paired opposite embedded corner. -/
theorem taitGraph_head_incidence (hc : IsCheckerboard M c) (color : ZMod 2) (v : Fin n) :
    ((taitGraph M c hc color).head v).val =
      faceIndex M (((taitMap M c hc color).edge (taitSelectedDart M c hc color v)).val) := rfl

/-- Moving back one port also exchanges face colors. -/
theorem checkerboard_color_rotateBack (hc : IsCheckerboard M c) (d : Dart n) :
    c (faceIndex M (rotateBack d)) = 1 - c (faceIndex M d) := by
  have h := checkerboard_color_rotate M c hc (rotateBack d)
  have hr : rotate (rotateBack d) = d := by
    rcases d with ⟨v, p⟩
    simp [rotate, rotateBack]
  rw [hr] at h
  linear_combination h

/-- The canonical corner correspondence between the two Tait colors. -/
def taitColorChange (hc : IsCheckerboard M c) (color : ZMod 2) :
    TaitDart M c color ≃ TaitDart M c (1 - color) where
  toFun := fun d => ⟨rotateBack d.val, by
    rw [checkerboard_color_rotateBack M c hc, d.property]⟩
  invFun := fun d => ⟨rotate d.val, by
    rw [checkerboard_color_rotate M c hc, d.property]; ring⟩
  left_inv := fun d => Subtype.ext (by rcases d with ⟨⟨v, p⟩, h⟩; simp [rotate, rotateBack])
  right_inv := fun d => Subtype.ext (by rcases d with ⟨⟨v, p⟩, h⟩; simp [rotate, rotateBack])

/-- Changing corner color preserves Tait edge pairing. -/
theorem taitColorChange_edge (hc : IsCheckerboard M c) (color : ZMod 2)
    (d : TaitDart M c color) :
    taitColorChange M c hc color ((taitMap M c hc color).dual.edge d) =
      (taitMap M c hc (1 - color)).edge (taitColorChange M c hc color d) := by
  apply Subtype.ext
  change rotateBack (opposite d.val) = opposite (rotateBack d.val)
  rcases d.val with ⟨v, p⟩
  simp only [rotateBack, opposite, Prod.mk.injEq, true_and]
  ring

/-- Dual rotation matches reversed opposite-color boundary rotation.
Both positive-boundary Tait maps use the same original face direction. With the
established same-dart dual convention, one side must reverse its vertex rotations.
This is an explicit embedded correspondence, not merely equality of counts. -/
theorem taitColorChange_dual_rotation (hc : IsCheckerboard M c) (color : ZMod 2)
    (d : TaitDart M c color) :
    taitColorChange M c hc color ((taitMap M c hc color).dual.rotation d) =
      (taitMap M c hc (1 - color)).rotation.symm (taitColorChange M c hc color d) := by
  apply Subtype.ext
  change rotateBack (facePerm M (opposite d.val)) =
    (facePerm M).symm (rotateBack d.val)
  have hr : rotateBack (rotateBack d.val) = opposite d.val := by
    rcases d.val with ⟨v, p⟩
    change (v, p - 1 - 1) = (v, p + 2)
    congr 1
    calc
      p - 1 - 1 = p + (-1 - 1) := by ring
      _ = p + 2 := by congr 1
  have he : M.edge.symm = M.edge := by
    apply Equiv.ext
    intro x
    apply M.edge.injective
    rw [Equiv.apply_symm_apply]
    exact (M.edge_involutive x).symm
  change rotateBack (rotate (M.edge (opposite d.val))) =
    M.edge.symm (rotateBack (rotateBack d.val))
  rw [he, hr]
  rcases M.edge (opposite d.val) with ⟨v, p⟩
  simp [rotate, rotateBack]

/-- The two positive-boundary Tait maps are embedded duals after explicitly reversing
one side's vertex rotations. The dart correspondence is clockwise predecessor.
No connectedness or planarity assumption is needed for this combinatorial identity. -/
def taitDualIso (hc : IsCheckerboard M c) (color : ZMod 2) :
    (taitMap M c hc color).dual.Iso (taitMap M c hc (1 - color)).reverseRotation where
  darts := taitColorChange M c hc color
  edge_comm := taitColorChange_edge M c hc color
  rotation_comm := taitColorChange_dual_rotation M c hc color

/-- Black means color one, using the supplied fixed coloring. -/
def Map4.blackTaitGraph (hc : IsCheckerboard M c) :
    Neuna.GraphTheory.EndpointGraph (TaitVertex M c 1) (Fin n) := taitGraph M c hc 1

/-- White means color zero, using the supplied fixed coloring. -/
def Map4.whiteTaitGraph (hc : IsCheckerboard M c) :
    Neuna.GraphTheory.EndpointGraph (TaitVertex M c 0) (Fin n) := taitGraph M c hc 0

/-- Embedded black Tait map with positive original-face boundary order. -/
def Map4.blackTaitMap (hc : IsCheckerboard M c) : RotationMap (TaitDart M c 1) :=
  taitMap M c hc 1

/-- Embedded white Tait map with positive original-face boundary order. -/
def Map4.whiteTaitMap (hc : IsCheckerboard M c) : RotationMap (TaitDart M c 0) :=
  taitMap M c hc 0

end Neuna.CombinatorialMaps
