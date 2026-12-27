/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.Link
public import Neuna.Representations.Sense
public import Neuna.Representations.Trace.CollisionAccounting
public import Neuna.CombinatorialMaps.RotationMapSearch
public import Neuna.CombinatorialMaps.Map4Adapter

/-!
# Components of link traces

Strand connectivity uses only edge and local pairing steps. Underlying graph
connectivity allows all ports at unsmoothed crossings, but only the prescribed
pairing at smoothing joints. Both retain original darts. Free circles are
counted separately and remain individually indexed in the immutable source.
The component search is executable and proved against equivalence closure.
-/

@[expose] public section
namespace Neuna.Representations.LinkTrace
open Neuna.CombinatorialMaps
variable {n : ℕ} {S : TraceSource n}

/-- A pairing graph whose occupied components are the trace's strand components. -/
def strandMap (T : LinkTrace S) : RotationMap (Dart n) where
  edge := S.map.edge
  edge_involutive := S.map.edge_involutive
  edge_no_fixed := S.map.edge_no_fixed
  rotation := T.localPerm

/-- Underlying graph rotation allows a full turn at unsmoothed crossings only. -/
def graphRotation (T : LinkTrace S) : Equiv.Perm (Dart n) where
  toFun := fun d => match T.choice d.1 with
    | none => rotate d
    | some .adjacentA => adjacentA d
    | some .adjacentB => adjacentB d
  invFun := fun d => match T.choice d.1 with
    | none => rotateBack d
    | some .adjacentA => adjacentA d
    | some .adjacentB => adjacentB d
  left_inv := by
    intro d
    cases h : T.choice d.1 with
    | none => simp [h, rotate, rotateBack]
    | some s => cases s <;> simp [h, adjacentA, adjacentB]
  right_inv := by
    intro d
    cases h : T.choice d.1 with
    | none => simp [h, rotate, rotateBack]
    | some s => cases s <;> simp [h, adjacentA, adjacentB]

/-- The occupied underlying graph; no new darts are inserted at smoothing joints. -/
def graphMap (T : LinkTrace S) : RotationMap (Dart n) where
  edge := S.map.edge
  edge_involutive := S.map.edge_involutive
  edge_no_fixed := S.map.edge_no_fixed
  rotation := T.graphRotation

/-- Unoriented dart-bearing strand components computed by certified finite saturation. -/
def strandDartComponents (T : LinkTrace S) : Finset (Finset (Dart n)) :=
  RotationMap.Search.components T.strandMap

/-- Underlying occupied graph components; free circles are recorded separately. -/
def graphDartComponents (T : LinkTrace S) : Finset (Finset (Dart n)) :=
  RotationMap.Search.components T.graphMap

/-- Strand count includes every original dart-free circle exactly once. -/
def strandComponentCount (T : LinkTrace S) : ℕ :=
  T.strandDartComponents.card + S.freeCircles

/-- Graph count includes every original dart-free circle exactly once. -/
def graphComponentCount (T : LinkTrace S) : ℕ :=
  T.graphDartComponents.card + S.freeCircles

/-- Generated collision joints per strand. Original dart-free circles contribute zeros,
regardless of the collision words they inherit. This preserves the original distribution. -/
def collisionMultiset (T : LinkTrace S) : Multiset Nat :=
  CollisionAccounting.componentCounts T.strandDartComponents T.collisionJoints id +
    Multiset.replicate S.freeCircles 0

/-- All collision occurrences per strand: occupied components count their generated joints,
while each original circle contributes its inherited word length instead of a zero. -/
def totalCollisionMultiset (T : LinkTrace S) : Multiset Nat :=
  CollisionAccounting.componentCounts T.strandDartComponents T.collisionJoints id +
    Neuna.Clean.Circle.collisionMultiset S.circles

/-- The old distribution has one entry per strand, including original circles with zero joints. -/
theorem collision_multiset_card (T : LinkTrace S) :
    T.collisionMultiset.card = T.strandComponentCount := by
  simp [collisionMultiset, strandComponentCount]

/-- Combined accounting changes the entries for original circles, never the component count. -/
theorem total_collision_multiset_card (T : LinkTrace S) :
    T.totalCollisionMultiset.card = T.strandComponentCount := by
  simp [totalCollisionMultiset, strandComponentCount, TraceSource.freeCircles,
    Neuna.Clean.Circle.count]

/-- Every generated joint is charged to exactly one strand, including on partial traces.
This uses only the certified component partition, not planarity or arrow compatibility. -/
theorem collision_multiset_sum (T : LinkTrace S) :
    T.collisionMultiset.sum = T.collisionCount := by
  have hcounts := CollisionAccounting.componentCounts_sum T.strandMap T.collisionJoints
    (id) T.localPairing (by
      intro joint hj
      change joint ∈ T.collisionDarts.image (fun d => {d, T.localPairing d}) at hj
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨d, rfl⟩) (by
      intro d
      exact .rel _ _ (Or.inr rfl))
  change _ = T.collisionJoints.card
  simpa [collisionMultiset, strandDartComponents] using hcounts

/-- The combined per-component entries sum to generated plus inherited collision occurrences.
An original circle is counted once even when its inherited word has several letters. -/
theorem total_collision_multiset_sum (T : LinkTrace S) :
    T.totalCollisionMultiset.sum = T.totalCollisionCount := by
  have hgenerated :
      (CollisionAccounting.componentCounts T.strandDartComponents T.collisionJoints
        (id)).sum = T.collisionCount := by
    simpa [collisionMultiset] using T.collision_multiset_sum
  simpa [totalCollisionMultiset, totalCollisionCount, inheritedCollisionCount,
    TraceSource.inheritedCollisionCount, Neuna.Clean.Circle.collisionSum]
    using congrArg (fun k => k + Neuna.Clean.Circle.collisionSum S.circles) hgenerated

/-- A directed traversal orbit on the original dart set. -/
def pathOf (T : LinkTrace S) (d : Dart n) : Finset (Dart n) :=
  Finset.univ.filter (T.traversal.SameCycle d)

/-- The union of the two traversal directions of one dart-bearing strand. -/
def componentOf (T : LinkTrace S) (d : Dart n) : Finset (Dart n) :=
  T.pathOf d ∪ T.pathOf (S.map.edge d)

/-- Membership in a directed traversal is membership in its permutation orbit. -/
@[simp] theorem mem_pathOf (T : LinkTrace S) (d e : Dart n) :
    e ∈ T.pathOf d ↔ T.traversal.SameCycle d e := by simp [pathOf]

/-- Reversing an edge conjugates traversal to its inverse, even at collision joints. -/
theorem edge_conj_traversal (T : LinkTrace S) :
    S.map.edge * T.traversal * S.map.edge⁻¹ = T.traversal⁻¹ := by
  ext d : 1
  apply T.traversal.injective
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  change T.localPairing (S.map.edge (S.map.edge
    (T.localPairing (S.map.edge (S.map.edge⁻¹ d))))) = d
  rw [S.map.edge_involutive, T.localPairing_involutive,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Directed cycle membership is respected by reversal of original edge incidences. -/
theorem sameCycle_edge (T : LinkTrace S) {d e : Dart n}
    (h : T.traversal.SameCycle d e) : T.traversal.SameCycle (S.map.edge d) (S.map.edge e) := by
  have hr := h.conj (g := S.map.edge)
  rw [T.edge_conj_traversal] at hr
  exact hr.of_inv

/-- A directed cycle cannot contain both directions of the same original edge.
Two fixed-point-free involutions rule out the midpoint of such a reversal. -/
theorem not_sameCycle_edge (T : LinkTrace S) (d : Dart n) :
    ¬ T.traversal.SameCycle d (S.map.edge d) := by
  intro h
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  clear h
  induction k using Nat.twoStepInduction generalizing d with
  | zero => exact S.map.edge_no_fixed d hk.symm
  | one =>
    rw [pow_one] at hk
    exact T.localPairing_no_fixed (S.map.edge d) hk
  | more k ih _ =>
    have hs : (T.traversal ^ k) (T.traversal d) = S.map.edge (T.traversal d) := by
      apply T.traversal.injective
      rw [pow_succ', pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hk
      rw [hk]
      change S.map.edge d = T.localPairing
        (S.map.edge (S.map.edge (T.localPairing (S.map.edge d))))
      rw [S.map.edge_involutive, T.localPairing_involutive]
    exact ih _ hs

/-- The two directed cycles of a strand are disjoint dart sets. -/
theorem component_cycles_disjoint (T : LinkTrace S) (d : Dart n) :
    Disjoint (T.pathOf d) (T.pathOf (S.map.edge d)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact T.not_sameCycle_edge d ((T.mem_pathOf d x).mp hx |>.trans
    ((T.mem_pathOf (S.map.edge d) x).mp hy).symm)

/-- The two-cycle component is closed under original edge traversal. -/
theorem componentOf_edge_closed (T : LinkTrace S) {d x : Dart n}
    (h : x ∈ T.componentOf d) : S.map.edge x ∈ T.componentOf d := by
  rcases Finset.mem_union.mp h with hx | hx
  · exact Finset.mem_union_right _ ((T.mem_pathOf _ _).mpr
      (T.sameCycle_edge ((T.mem_pathOf _ _).mp hx)))
  · have hs := T.sameCycle_edge ((T.mem_pathOf _ _).mp hx)
    rw [S.map.edge_involutive] at hs
    exact Finset.mem_union_left _ ((T.mem_pathOf _ _).mpr hs)

/-- The two-cycle component is closed under local strand pairing, regardless of collisions. -/
theorem componentOf_local_closed (T : LinkTrace S) {d x : Dart n}
    (h : x ∈ T.componentOf d) : T.localPairing x ∈ T.componentOf d := by
  have he := T.componentOf_edge_closed h
  have step : T.traversal.SameCycle (S.map.edge x) (T.localPairing x) := by
    have hh := (Equiv.Perm.SameCycle.refl T.traversal (S.map.edge x)).apply_right
    change T.traversal.SameCycle (S.map.edge x)
      (T.localPairing (S.map.edge (S.map.edge x))) at hh
    rw [S.map.edge_involutive] at hh
    exact hh
  rcases Finset.mem_union.mp he with hx | hx
  · exact Finset.mem_union_left _ ((T.mem_pathOf _ _).mpr
      (((T.mem_pathOf _ _).mp hx).trans step))
  · exact Finset.mem_union_right _ ((T.mem_pathOf _ _).mpr
      (((T.mem_pathOf _ _).mp hx).trans step))

/-- Directed traversal is a path in the strand pairing graph. -/
theorem sameCycle_strand_connected (T : LinkTrace S) {d e : Dart n}
    (h : T.traversal.SameCycle d e) : T.strandMap.sameGraphComponent d e := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  have step (x : Dart n) : T.strandMap.sameGraphComponent x (T.traversal x) :=
    .trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl))
  induction k with
  | zero => exact .refl _
  | succ k ih => simpa [pow_succ', Equiv.Perm.mul_apply, RotationMap.sameGraphComponent] using
      Relation.EqvGen.trans _ _ _ ih (step ((T.traversal ^ k) d))

/-- Exact two-cycle decomposition of a strand's certified graph-search component. -/
theorem strand_close_eq_componentOf (T : LinkTrace S) (d : Dart n) :
    RotationMap.Search.close T.strandMap {d} = T.componentOf d := by
  ext e
  rw [RotationMap.Search.mem_close]
  constructor
  · intro h
    have transfer {a b} (hab : T.strandMap.sameGraphComponent a b) :
        a ∈ T.componentOf d ↔ b ∈ T.componentOf d := by
      induction hab with
      | rel x y h =>
        rcases h with rfl | rfl
        · constructor
          · exact T.componentOf_edge_closed
          · intro hx
            change S.map.edge x ∈ T.componentOf d at hx
            have hh := T.componentOf_edge_closed hx
            rwa [S.map.edge_involutive] at hh
        · constructor
          · exact T.componentOf_local_closed
          · intro hx
            change T.localPairing x ∈ T.componentOf d at hx
            have hh := T.componentOf_local_closed hx
            rwa [T.localPairing_involutive] at hh
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ij => exact ih.trans ij
    exact (transfer h).mp (Finset.mem_union_left _ ((T.mem_pathOf d d).mpr (.refl _ _)))
  · intro h
    rcases Finset.mem_union.mp h with hd | he
    · exact T.sameCycle_strand_connected ((T.mem_pathOf _ _).mp hd)
    · exact .trans _ _ _ (.rel _ _ (Or.inl rfl))
        (T.sameCycle_strand_connected ((T.mem_pathOf _ _).mp he))

/-- Each dart-bearing component is exactly two disjoint nonempty directed cycles.
This is valid for partial traces too; completeness is not needed for strand traversal. -/
theorem component_two_cycles (T : LinkTrace S) (d : Dart n) :
    RotationMap.Search.close T.strandMap {d} = T.pathOf d ∪ T.pathOf (S.map.edge d) ∧
      Disjoint (T.pathOf d) (T.pathOf (S.map.edge d)) ∧
      d ∈ T.pathOf d ∧ S.map.edge d ∈ T.pathOf (S.map.edge d) :=
  ⟨T.strand_close_eq_componentOf d, T.component_cycles_disjoint d,
    (T.mem_pathOf d d).mpr (.refl _ _), (T.mem_pathOf _ _).mpr (.refl _ _)⟩

/-- In complete traces graph and strand rotations coincide. -/
theorem graphRotation_eq_localPerm_of_complete (T : LinkTrace S) (h : T.Complete) :
    T.graphRotation = T.localPerm := by
  apply Equiv.ext
  intro d
  change (match T.choice d.1 with
    | none => rotate d
    | some .adjacentA => adjacentA d
    | some .adjacentB => adjacentB d) = T.localPairing d
  cases hc : T.choice d.1 with
  | none => exact False.elim (h d.1 hc)
  | some s => cases s <;> simp [localPairing, TraceCore.pairing, hc]

/-- Complete graph and strand counts coincide, including free circles. -/
theorem counts_eq_of_complete (T : LinkTrace S) (h : T.Complete) :
    T.graphComponentCount = T.strandComponentCount := by
  have he : T.graphMap = T.strandMap := by
    unfold graphMap strandMap
    rw [T.graphRotation_eq_localPerm_of_complete h]
  simp only [graphComponentCount, strandComponentCount, graphDartComponents,
    strandDartComponents, he]

/-- The new strand count agrees with the existing component API at the original root. -/
theorem root_strandComponentCount (S : TraceSource n) :
    (root S).strandComponentCount =
      Neuna.CombinatorialMaps.componentCount S.map + S.freeCircles := by
  have he : (root S).strandDartComponents = Neuna.CombinatorialMaps.components S.map := by
    unfold strandDartComponents RotationMap.Search.components Neuna.CombinatorialMaps.components
    congr 1
    funext d
    exact (root S).strand_close_eq_componentOf d
  rw [strandComponentCount, he, card_components]

/-
## The orientation of one strand

The count and the case analysis come from `Sense`; this layer supplies the two inputs
it needs, the strand's dart set and the arrow at the dart its traversal is reported from.
-/

/--
The orientation of the strand through `d`, reported from `d`.

The traversal reported from `d` leaves `d` along its own original edge, so the strand's arrows run
with that traversal exactly when the arrow at `d` points out of its crossing, that is when
`S.incoming d` is false. Every collided joint the strand walks through is kept, in traversal order,
and a strand with one has no sense to report.

This is a statement about one strand's agreement with the source's orientation. It does not claim
the strand realizes a circle, and it does not decide anything about the plane.
-/
def senseAt (T : LinkTrace S) (d : Dart n) : Sense :=
  Sense.ofWord (T.visitWord d) (!S.incoming d)

/-- The strand through `d` is directed exactly when its walk meets no collided joint. -/
theorem senseAt_isDirected_iff (T : LinkTrace S) (d : Dart n) :
    (T.senseAt d).IsDirected ↔ T.visitWord d = [] :=
  Sense.ofWord_isDirected _ _

/-- A collided strand reports the joints it walked through, in traversal order. -/
theorem senseAt_collisionWord (T : LinkTrace S) (d : Dart n) :
    (T.senseAt d).collisionWord = if (T.visitWord d).isEmpty then [] else T.visitWord d := by
  unfold senseAt Sense.ofWord senseOf
  split <;> simp_all

/-- A collided strand reports the number of collided joints lying on it. -/
theorem senseAt_collisionCount (T : LinkTrace S) (d : Dart n) :
    (T.senseAt d).collisionCount =
      if (T.visitWord d).isEmpty then 0 else (T.visitWord d).length := by
  unfold senseAt Sense.ofWord senseOf
  split <;> simp_all

/--
The count a strand reports is one of the per-strand counts the trace keeps in
`collisionMultiset`.

So the strand sense and the multiset cannot disagree about whether a strand is damaged: the
multiset lists a count for every strand of the partition, and the sense of the strand through
`d` reports the entry belonging to that strand. Reaching the same number two ways is what
makes the count trustworthy as a record rather than a convention.
-/
theorem collisionCountOn_componentOf_mem_collisionMultiset (T : LinkTrace S) (d : Dart n) :
    collisionCountOn T.collisionJoints (T.componentOf d) ∈ T.collisionMultiset := by
  have hmem : T.componentOf d ∈ T.strandDartComponents.val := by
    rw [Finset.mem_val]
    unfold strandDartComponents RotationMap.Search.components
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, T.strand_close_eq_componentOf d⟩
  unfold collisionMultiset CollisionAccounting.componentCounts collisionCountOn
  refine Multiset.mem_add.mpr (Or.inl ?_)
  exact Multiset.mem_map.mpr ⟨T.componentOf d, hmem, by simp⟩

/-- No strand of an oriented trace is reported as unoriented: that value belongs to sources
that carry no arrows at all. -/
theorem senseAt_ne_unoriented (T : LinkTrace S) (d : Dart n) :
    T.senseAt d ≠ .unoriented :=
  senseOf_ne_unoriented (T.visitWord d) (!S.incoming d)

end Neuna.Representations.LinkTrace
