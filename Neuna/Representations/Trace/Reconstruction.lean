module

public import Neuna.Representations.Trace.Counts
public import Neuna.CombinatorialMaps.GroupTheory.Traversal

/-!
# Reconstruction from cyclic joint visits

Recovering original diagram edges from the cyclically
ordered joints of generated free circles.
-/

@[expose] public section

namespace Neuna.Representations.LinkTrace

open Neuna.CombinatorialMaps
open Neuna.Representations.TraceCore

variable {n : ℕ} {S : TraceSource n}

/-- Walking from a joint to the next joint follows
the inverse of the trace traversal permutation. -/
theorem strandStep_eq_inv_traversal
    (T : LinkTrace S) (d : Dart n) :
    T.strandStep d = T.traversal⁻¹ d := by
  apply T.traversal.injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  change T.localPairing
    (S.map.edge (S.map.edge (T.localPairing d))) = d
  rw [S.map.edge_involutive, T.localPairing_involutive]

/-- The two darts of a local joint belong to
opposite directed traversal cycles. -/
theorem not_sameCycle_localPairing
    (T : LinkTrace S) (d : Dart n) :
    ¬ T.traversal.SameCycle d (T.localPairing d) := by
  intro h
  apply T.not_sameCycle_edge d
  have hh :=
    (Equiv.Perm.SameCycle.refl
      T.traversal (S.map.edge d)).apply_right
  change T.traversal.SameCycle (S.map.edge d)
    (T.localPairing (S.map.edge (S.map.edge d))) at hh
  rw [S.map.edge_involutive] at hh
  exact h.trans hh.symm

/-- Along the directed cycle of the starting dart,
the executable joint traversal agrees with bounded
permutation traversal. -/
theorem visitDarts_eq_bounded
    (T : LinkTrace S) (start : Dart n)
    (fuel : ℕ) (d : Dart n)
    (h : (T.traversal⁻¹).SameCycle start d) :
    T.visitDarts start fuel d =
      Traversal.bounded T.traversal⁻¹ start fuel d := by
  induction fuel generalizing d with
  | zero => rfl
  | succ k ih =>
    have hnext := h.apply_right
    have hne :
        T.traversal⁻¹ d ≠ T.localPairing start := by
      intro he
      rw [he] at hnext
      exact T.not_sameCycle_localPairing start hnext.of_inv
    rw [visitDarts, Traversal.bounded]
    simp only [strandStep_eq_inv_traversal, hne, or_false]
    by_cases hr : T.traversal⁻¹ d = start
    case pos =>
      simp only [ite_eq_left hr]
    case neg =>
      simp only [ite_eq_right hr, ih _ hnext]

/-- A directed strand traversal has period at most
the total number of original darts. -/
theorem strandStep_period_le
    (T : LinkTrace S) (start : Dart n) :
        Function.minimalPeriod
      (T.traversal⁻¹ : Equiv.Perm (Dart n)) start ≤ 4 * n := by
  have h := Traversal.period_le_length T.traversal⁻¹
    (xs := (Finset.univ : Finset (Dart n)).toList)
    (fun x _ => by simp)
    (x := start)
    (by simp)
  simpa [Dart, ZMod.card, Nat.mul_comm] using h

/-- The executable strand traversal enumerates exactly
one complete mathematical permutation cycle. -/
theorem strandVisits_eq_cycle
    (T : LinkTrace S) (start : Dart n) :
    T.strandVisits start =
      Traversal.cycle T.traversal⁻¹ start := by
  unfold strandVisits
  rw [visitDarts_eq_bounded T start (4 * n) start
    (Equiv.Perm.SameCycle.refl _ _)]
  exact Traversal.bounded_eq_cycle T.traversal⁻¹
    start (4 * n) (T.strandStep_period_le start)

/-- Advancing every strand visit by one step rotates
the complete visit list by one position, including
the wraparound from the last visit to the first. -/
theorem map_strandStep_strandVisits
    (T : LinkTrace S) (start : Dart n) :
    (T.strandVisits start).map T.strandStep =
      (T.strandVisits start).rotate 1 := by
  have hstep :
      T.strandStep =
        ⇑(T.traversal⁻¹ : Equiv.Perm (Dart n)) :=
    funext T.strandStep_eq_inv_traversal
  rw [strandVisits_eq_cycle, hstep]
  exact Traversal.map_cycle T.traversal⁻¹ start

/-- Every edge reconstructed from the cyclic joint
visits of a generated free circle is an original
edge of the source diagram. -/
theorem mem_edgesOfJointVisits
    (T : LinkTrace S)
    (start : Dart n)
    (h : T.componentOf start ∈ freeCircleComponents T)
    (a b : Dart n)
    (he : (a, b) ∈
      edgesOfJointVisits
        (T.freeCircleJointVisits start h)) :
    S.map.edge a = b := by
  have hentries :
      (T.freeCircleJointVisits start h).map Prod.fst =
        T.strandVisits start := by
    simp [freeCircleJointVisits, Function.comp_def]
  rw [edgesOfJointVisits, List.map_rotate, hentries,
    ← T.map_strandStep_strandVisits start] at he
  simp only [freeCircleJointVisits, List.map_map,
    Function.comp_def] at he
  obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.mp he
  simp only [List.getElem_zip, List.getElem_map,
    Prod.mk.injEq] at hi'
  rw [← hi'.1, ← hi'.2]
  rfl

/-- A strand traversal visits no dart twice. -/
theorem strandVisits_nodup
    (T : LinkTrace S) (start : Dart n) :
    (T.strandVisits start).Nodup := by
  rw [strandVisits_eq_cycle]
  exact Traversal.nodup_cycle T.traversal⁻¹ start

/-- The terminal dart of every recovered edge belongs
to the directed traversal cycle of the starting dart. -/
theorem mem_edgesOfJointVisits_sameCycle
    (T : LinkTrace S)
    (start : Dart n)
    (h : T.componentOf start ∈ freeCircleComponents T)
    (a b : Dart n)
    (he : (a, b) ∈
      edgesOfJointVisits
        (T.freeCircleJointVisits start h)) :
    T.traversal.SameCycle start b := by
  have hb :
      b ∈ (edgesOfJointVisits
        (T.freeCircleJointVisits start h)).map Prod.snd :=
    List.mem_map.mpr ⟨(a, b), he, rfl⟩
  unfold edgesOfJointVisits at hb
  rw [List.map_snd_zip (by simp),
    List.map_rotate] at hb
  have hentries :
      (T.freeCircleJointVisits start h).map Prod.fst =
        T.strandVisits start := by
    simp [freeCircleJointVisits, Function.comp_def]
  rw [hentries, List.mem_rotate, strandVisits_eq_cycle,
    Traversal.mem_cycle] at hb
  exact hb.of_inv

/-- No ordered edge is recovered twice during
the traversal of a generated free circle. -/
theorem edgesOfJointVisits_nodup
    (T : LinkTrace S)
    (start : Dart n)
    (h : T.componentOf start ∈ freeCircleComponents T) :
    (edgesOfJointVisits
      (T.freeCircleJointVisits start h)).Nodup := by
  apply List.Nodup.of_map Prod.snd
  unfold edgesOfJointVisits
  rw [List.map_snd_zip (by simp), List.map_rotate]
  have hentries :
      (T.freeCircleJointVisits start h).map Prod.fst =
        T.strandVisits start := by
    simp [freeCircleJointVisits, Function.comp_def]
  rw [hentries]
  exact (List.rotate_perm _ 1).nodup_iff.mpr
    (T.strandVisits_nodup start)

/-- No undirected original edge is recovered twice
during traversal of a generated free circle. -/
theorem edgeMultisetOfJointVisits_nodup
    (T : LinkTrace S)
    (start : Dart n)
    (h : T.componentOf start ∈ freeCircleComponents T) :
    (edgeMultisetOfJointVisits
      (T.freeCircleJointVisits start h)).Nodup := by
  unfold edgeMultisetOfJointVisits
  apply Multiset.coe_nodup.mpr
  apply List.Nodup.map_on _
    (T.edgesOfJointVisits_nodup start h)
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
  have hab' := T.mem_edgesOfJointVisits start h a b hab
  have hcd' := T.mem_edgesOfJointVisits start h c d hcd
  have hb : b ∈ unorderedEdge (c, d) := by
    rw [← heq]
    simp [unorderedEdge]
  simp only [unorderedEdge, Finset.mem_insert,
    Finset.mem_singleton] at hb
  rcases hb with hbc | hbd
  · have h₁ :=
      T.mem_edgesOfJointVisits_sameCycle start h a b hab
    have h₂ :=
      T.mem_edgesOfJointVisits_sameCycle start h c d hcd
    subst c
    exfalso
    apply T.not_sameCycle_edge b
    rw [hcd']
    exact h₁.symm.trans h₂
  · have hac : a = c := by
      apply S.map.edge.injective
      rw [hab', hcd', hbd]
    exact Prod.ext hac hbd

/-- Two strand components sharing a dart are equal. -/
theorem componentOf_eq_of_common_dart
    (T : LinkTrace S) {s t d : Dart n}
    (hs : d ∈ T.componentOf s)
    (ht : d ∈ T.componentOf t) :
    T.componentOf s = T.componentOf t := by
  rw [← T.strand_close_eq_componentOf s,
    RotationMap.Search.mem_close] at hs
  rw [← T.strand_close_eq_componentOf t,
    RotationMap.Search.mem_close] at ht
  rw [← T.strand_close_eq_componentOf s,
    ← T.strand_close_eq_componentOf t]
  ext x
  rw [RotationMap.Search.mem_close,
    RotationMap.Search.mem_close]
  constructor
  · intro hx
    exact .trans _ _ _ ht
      (.trans _ _ _ (.symm _ _ hs) hx)
  · intro hx
    exact .trans _ _ _ hs
      (.trans _ _ _ (.symm _ _ ht) hx)

/-- Every recovered undirected edge is nonempty and
both its endpoints belong to the originating strand
component. -/
theorem recoveredEdge_subset_componentOf
    (T : LinkTrace S)
    (start : Dart n)
    (h : T.componentOf start ∈ freeCircleComponents T)
    (e : Finset (Dart n))
    (he : e ∈ edgeMultisetOfJointVisits
      (T.freeCircleJointVisits start h)) :
    e.Nonempty ∧ e ⊆ T.componentOf start := by
  unfold edgeMultisetOfJointVisits at he
  rw [Multiset.mem_coe, List.mem_map] at he
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
  have hedge :=
    T.mem_edgesOfJointVisits start h a b hab
  have hcycle :=
    T.mem_edgesOfJointVisits_sameCycle start h a b hab
  have hb : b ∈ T.componentOf start :=
    Finset.mem_union_left _
      ((T.mem_pathOf start b).mpr hcycle)
  have ha : a ∈ T.componentOf start := by
    have hh := T.componentOf_edge_closed hb
    rw [← hedge, S.map.edge_involutive] at hh
    exact hh
  constructor
  · exact ⟨a, by simp [unorderedEdge]⟩
  · intro x hx
    simp only [unorderedEdge, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb

/-- Distinct generated free circles recover disjoint
multisets of original undirected edges. -/
theorem edgeMultisetOfJointVisits_disjoint
    (T : LinkTrace S)
    (s t : Dart n)
    (hs : T.componentOf s ∈ freeCircleComponents T)
    (ht : T.componentOf t ∈ freeCircleComponents T)
    (hne : T.componentOf s ≠ T.componentOf t) :
    Disjoint
      (edgeMultisetOfJointVisits
        (T.freeCircleJointVisits s hs))
      (edgeMultisetOfJointVisits
        (T.freeCircleJointVisits t ht)) := by
  rw [Multiset.disjoint_left]
  intro e hes het
  obtain ⟨⟨d, hd⟩, hsub⟩ :=
    T.recoveredEdge_subset_componentOf s hs e hes
  obtain ⟨_, htub⟩ :=
    T.recoveredEdge_subset_componentOf t ht e het
  exact hne
    (T.componentOf_eq_of_common_dart
      (hsub hd) (htub hd))

/-- The darts enumerated by a strand traversal are
exactly the darts of its directed cycle. -/
theorem strandVisits_toFinset
    (T : LinkTrace S) (d : Dart n) :
    (T.strandVisits d).toFinset = T.pathOf d := by
  ext x
  rw [List.mem_toFinset, strandVisits_eq_cycle,
    Traversal.mem_cycle, mem_pathOf]
  exact Equiv.Perm.sameCycle_inv

/-- The number of visits equals the cardinality
of the directed traversal cycle. -/
theorem strandVisits_length_eq_pathOf_card
    (T : LinkTrace S) (d : Dart n) :
    (T.strandVisits d).length = (T.pathOf d).card := by
  rw [← T.strandVisits_toFinset d]
  exact (List.toFinset_card_of_nodup
    (T.strandVisits_nodup d)).symm

/-- Crossing each original edge exchanges the two
directed traversal cycles of a strand. -/
theorem pathOf_image_edge
    (T : LinkTrace S) (d : Dart n) :
    (T.pathOf d).image S.map.edge =
      T.pathOf (S.map.edge d) := by
  ext x
  rw [Finset.mem_image, mem_pathOf]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact T.sameCycle_edge ((T.mem_pathOf d y).mp hy)
  · intro hx
    refine ⟨S.map.edge x, ?_, S.map.edge_involutive x⟩
    rw [mem_pathOf]
    have hh := T.sameCycle_edge hx
    rwa [S.map.edge_involutive] at hh

/-- The two traversal directions of a strand
have equal cardinality. -/
theorem pathOf_edge_card
    (T : LinkTrace S) (d : Dart n) :
    (T.pathOf (S.map.edge d)).card =
      (T.pathOf d).card := by
  rw [← T.pathOf_image_edge d]
  exact Finset.card_image_of_injective _
    S.map.edge.injective

/-- A strand component contains exactly two darts
for every visit in either directed traversal. -/
theorem componentOf_card_eq_two_mul_visits
    (T : LinkTrace S) (d : Dart n) :
    (T.componentOf d).card =
      2 * (T.strandVisits d).length := by
  unfold componentOf
  rw [Finset.card_union_of_disjoint
    (T.component_cycles_disjoint d)]
  rw [T.pathOf_edge_card d,
    T.strandVisits_length_eq_pathOf_card d,
    two_mul]

/-- In a complete smoothing, every dart-bearing strand
component is a generated free circle. -/
theorem freeCircleComponents_eq_of_complete
    (T : LinkTrace S) (h : T.Complete) :
    freeCircleComponents T = T.strandDartComponents := by
  ext C
  rw [mem_freeCircleComponents]
  constructor
  · exact fun hc => hc.1
  · intro hc
    refine ⟨hc, ?_⟩
    intro d hd
    cases he : T.choice d.1 with
    | none => exact (h d.1 he).elim
    | some s => rfl

/-- At a complete smoothing leaf, the strand component
of every dart is a generated free circle. -/
theorem componentOf_mem_freeCircleComponents
    (T : LinkTrace S) (h : T.Complete)
    (d : Dart n) :
    T.componentOf d ∈ freeCircleComponents T := by
  rw [T.freeCircleComponents_eq_of_complete h]
  unfold strandDartComponents RotationMap.Search.components
  exact Finset.mem_image.mpr
    ⟨d, Finset.mem_univ _, T.strand_close_eq_componentOf d⟩

/-- Every generated free circle is the strand
component of some original dart. -/
theorem exists_componentOf_of_mem_freeCircleComponents
    (T : LinkTrace S) {C : Finset (Dart n)}
    (hC : C ∈ freeCircleComponents T) :
    ∃ d : Dart n, T.componentOf d = C := by
  have hc := ((mem_freeCircleComponents T).mp hC).1
  unfold strandDartComponents RotationMap.Search.components at hc
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hc
  exact ⟨d, (T.strand_close_eq_componentOf d).symm.trans hd⟩

/-- Every generated free circle contains
at least one original dart. -/
theorem freeCircleComponent_nonempty
    (T : LinkTrace S) {C : Finset (Dart n)}
    (hC : C ∈ freeCircleComponents T) :
    C.Nonempty := by
  obtain ⟨d, rfl⟩ :=
    T.exists_componentOf_of_mem_freeCircleComponents hC
  exact ⟨d, Finset.mem_union_left _
    ((T.mem_pathOf d d).mpr (.refl _ _))⟩

/-- Distinct generated free circles have
disjoint sets of original darts. -/
theorem freeCircleComponents_pairwiseDisjoint
    (T : LinkTrace S) :
    (↑(freeCircleComponents T) :
      Set (Finset (Dart n))).PairwiseDisjoint id := by
  intro C hC D hD hne
  obtain ⟨s, rfl⟩ :=
    T.exists_componentOf_of_mem_freeCircleComponents hC
  obtain ⟨t, rfl⟩ :=
    T.exists_componentOf_of_mem_freeCircleComponents hD
  -- rw [Finset.disjoint_left]
  change Disjoint (T.componentOf s) (T.componentOf t)
  rw [Finset.disjoint_left]
  intro d hs ht
  exact hne (T.componentOf_eq_of_common_dart hs ht)

theorem freeCircleComponents_biUnion
    (T : LinkTrace S) (h : T.Complete) :
    (freeCircleComponents T).biUnion id =
      Finset.univ := by
  ext d
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact ⟨T.componentOf d,
    T.componentOf_mem_freeCircleComponents h d,
    Finset.mem_union_left _
      ((T.mem_pathOf d d).mpr (.refl _ _))⟩

/-- At a complete smoothing leaf, the generated
free circles partition all four darts per crossing. -/
theorem freeCircleComponents_card_sum
    (T : LinkTrace S) (h : T.Complete) :
    (∑ C ∈ freeCircleComponents T, C.card) = 4 * n := by
  calc
    _ = ((freeCircleComponents T).biUnion id).card :=
      (Finset.card_biUnion
        T.freeCircleComponents_pairwiseDisjoint).symm
    _ = (Finset.univ : Finset (Dart n)).card := by
      rw [T.freeCircleComponents_biUnion h]
    _ = 4 * n := by
      simp [Dart, ZMod.card, Nat.mul_comm]

/-- Every generated free circle contains an even
number of original darts. -/
theorem freeCircleComponent_card_even
    (T : LinkTrace S) {C : Finset (Dart n)}
    (hC : C ∈ freeCircleComponents T) :
    Even C.card := by
  obtain ⟨d, rfl⟩ :=
    T.exists_componentOf_of_mem_freeCircleComponents hC
  rw [T.componentOf_card_eq_two_mul_visits d]
  exact even_two_mul _

/-- A complete smoothing leaf contains exactly
two generated joints per original crossing,
distributed across its generated free circles. -/
theorem freeCircleComponents_jointCount
    (T : LinkTrace S) (h : T.Complete) :
    (∑ C ∈ freeCircleComponents T, C.card / 2) =
      2 * n := by
  have hsum :
      2 * (∑ C ∈ freeCircleComponents T, C.card / 2) =
        4 * n := by
    rw [Finset.mul_sum]
    rw [← T.freeCircleComponents_card_sum h]
    apply Finset.sum_congr rfl
    intro C hC
    obtain ⟨k, hk⟩ := T.freeCircleComponent_card_even hC
    omega
  omega

/-- The executable joint list of a generated free
circle has exactly half as many entries as the
component has darts. -/
theorem freeCircleJointVisits_length
    (T : LinkTrace S) (d : Dart n)
    (hd : T.componentOf d ∈ freeCircleComponents T) :
    (T.freeCircleJointVisits d hd).length =
      (T.componentOf d).card / 2 := by
  unfold freeCircleJointVisits
  rw [List.length_map,
    T.componentOf_card_eq_two_mul_visits d]
  omega

/-- Choosing any representative dart for each generated
free circle yields exactly 2n joint visits in total. -/
theorem freeCircleJointVisits_length_sum
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val) :
    (∑ C ∈ (freeCircleComponents T).attach,
      (T.freeCircleJointVisits (start C)
        (by rw [hstart C]; exact C.property)).length) =
      2 * n := by
  calc
    _ = ∑ C ∈ (freeCircleComponents T).attach,
        C.val.card / 2 := by
      apply Finset.sum_congr rfl
      intro C _
      rw [T.freeCircleJointVisits_length, hstart C]
    _ = ∑ C ∈ freeCircleComponents T,
        C.card / 2 :=
      Finset.sum_attach (freeCircleComponents T)
      (fun C : Finset (Dart n) => C.card / 2)
      -- Finset.sum_attach _ (fun C => C.card / 2)
    _ = 2 * n :=
      T.freeCircleComponents_jointCount h

/-- Every undirected edge recovered from a generated
free circle is an edge of the original map. -/
theorem recoveredEdge_mem_edges
    (T : LinkTrace S)
    (d : Dart n)
    (hd : T.componentOf d ∈ freeCircleComponents T)
    (e : Finset (Dart n))
    (he : e ∈ edgeMultisetOfJointVisits
      (T.freeCircleJointVisits d hd)) :
    e ∈ edges S.map := by
  unfold edgeMultisetOfJointVisits at he
  rw [Multiset.mem_coe, List.mem_map] at he
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
  have hedge :=
    T.mem_edgesOfJointVisits d hd a b hab
  unfold edges
  apply Finset.mem_image.mpr
  refine ⟨a, Finset.mem_univ _, ?_⟩
  simp [edgeOf, unorderedEdge, hedge]

/-- The recovered edge multiset of a generated free
circle, using a chosen representative dart. -/
def circleEdges
    (T : LinkTrace S)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val)
    (C : ↥(freeCircleComponents T)) :
    Multiset (Finset (Dart n)) :=
  edgeMultisetOfJointVisits
    (T.freeCircleJointVisits (start C)
      (by rw [hstart C]; exact C.property))

/-- Distinct generated circles have disjoint
sets of recovered original edges. -/
theorem circleEdges_pairwiseDisjoint
    (T : LinkTrace S)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val) :
    (↑(freeCircleComponents T).attach :
      Set ↥(freeCircleComponents T)).PairwiseDisjoint
        (fun C => (T.circleEdges start hstart C).toFinset) := by
  intro C _ D _ hne
  change Disjoint
    (T.circleEdges start hstart C).toFinset
    (T.circleEdges start hstart D).toFinset
  have hcd :
      T.componentOf (start C) ≠
        T.componentOf (start D) := by
    rw [hstart C, hstart D]
    exact fun he => hne (Subtype.ext he)
  have hd :
      Disjoint (T.circleEdges start hstart C)
        (T.circleEdges start hstart D) := by
    unfold circleEdges
    exact T.edgeMultisetOfJointVisits_disjoint
      _ _ _ _ hcd
  rw [Finset.disjoint_left]
  intro e heC heD
  exact Multiset.disjoint_left.mp hd
    (Multiset.mem_toFinset.mp heC)
    (Multiset.mem_toFinset.mp heD)

/-- Exactly 2n distinct original edges are recovered
from the generated free circles of a complete leaf. -/
theorem recoveredEdges_card
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val) :
    ((freeCircleComponents T).attach.biUnion
      (fun C =>
        (T.circleEdges start hstart C).toFinset)).card =
      2 * n := by
  rw [Finset.card_biUnion
    (T.circleEdges_pairwiseDisjoint start hstart)]
  rw [← T.freeCircleJointVisits_length_sum h start hstart]
  apply Finset.sum_congr rfl
  intro C _
  have hnd :
      (T.circleEdges start hstart C).Nodup := by
    unfold circleEdges
    exact T.edgeMultisetOfJointVisits_nodup _ _
  rw [Multiset.toFinset_card_of_nodup hnd]
  unfold circleEdges
  rw [edgeMultisetOfJointVisits_card]

/-- The generated free circles of any complete
smoothing leaf recover precisely the original
edge set of the underlying map. -/
theorem recoveredEdges_eq_edges
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val) :
    (freeCircleComponents T).attach.biUnion
      (fun C =>
        (T.circleEdges start hstart C).toFinset) =
      edges S.map := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
    exact T.recoveredEdge_mem_edges
      (start C) _ e (Multiset.mem_toFinset.mp heC)
  · rw [T.recoveredEdges_card h start hstart]
    exact le_of_eq (edgeCount_eq S.map)

/-- Every original edge occurs exactly once across
all generated free-circle joint traversals of a
complete smoothing leaf. -/
theorem originalEdge_recovered_exactly_once
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val)
    (e : Finset (Dart n))
    (he : e ∈ edges S.map) :
    (∑ C ∈ (freeCircleComponents T).attach,
      (T.circleEdges start hstart C).count e) = 1 := by
  rw [← T.recoveredEdges_eq_edges h start hstart] at he
  obtain ⟨C, hC, heC⟩ := Finset.mem_biUnion.mp he
  rw [Finset.sum_eq_single_of_mem C hC]
  · apply Multiset.count_eq_one_of_mem
    · unfold circleEdges
      exact T.edgeMultisetOfJointVisits_nodup _ _
    · exact Multiset.mem_toFinset.mp heC
  · intro D hD hne
    apply Multiset.count_eq_zero_of_notMem
    intro heD
    have hd :=
      T.circleEdges_pairwiseDisjoint start hstart hD hC hne
    change Disjoint
      (T.circleEdges start hstart D).toFinset
      (T.circleEdges start hstart C).toFinset at hd
    exact Finset.disjoint_left.mp hd
      (Multiset.mem_toFinset.mpr heD) heC

/-- The possible partners of a dart according to
a supplied collection of undirected edges. -/
def edgePartners
    (E : Finset (Finset (Dart n)))
    (d : Dart n) : Finset (Dart n) :=
  (E.filter fun e => d ∈ e).biUnion
    (fun e => e.erase d)

/-- In the edge set of a four-valent map, every
dart has exactly its original edge partner. -/
theorem edgePartners_edges
    (M : Map4 n) (d : Dart n) :
    edgePartners (edges M) d = {M.edge d} := by
  ext x
  simp only [edgePartners, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_erase,
    Finset.mem_singleton]
  constructor
  · rintro ⟨e, ⟨he, hd⟩, hne, hx⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    have heq := edgeOf_eq_of_mem M a d hd
    rw [← heq] at hx
    simp only [edgeOf, Finset.mem_insert,
      Finset.mem_singleton] at hx
    exact hx.resolve_left hne
  · intro hx
    subst x
    refine ⟨edgeOf M d, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Finset.mem_image.mpr
        ⟨d, Finset.mem_univ _, rfl⟩
    · simp [edgeOf]
    · exact M.edge_no_fixed d
    · simp [edgeOf]

/-- Recover the edge partner of a dart from an
undirected edge set. Return the input dart if
no partner exists. -/
def recoverEdge
    (E : Finset (Finset (Dart n)))
    (d : Dart n) : Dart n :=
  (repDart (edgePartners E d)).getD d



-- Selecting a representative from a singleton
-- dart set returns its unique member.
-- theorem repDart_singleton
--     (d : Dart n) :
--     repDart {d} = some d := by
--   simp [repDart]
--   sorry

/-- Every dart occurs in the canonical dart enumeration. -/
theorem mem_allDarts (d : Dart n) :
    d ∈ allDarts n := by
  obtain ⟨v, p⟩ := d
  unfold allDarts
  apply List.mem_flatMap.mpr
  refine ⟨v, by simp, ?_⟩
  apply List.mem_map.mpr
  refine ⟨p.val, ?_, ?_⟩
  · have hp : p.val < 4 := ZMod.val_lt p
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · simp

/-- Selecting a representative from a singleton
dart set returns its unique member. -/
@[simp]
theorem repDart_singleton
    (d : Dart n) :
    repDart {d} = some d := by
  have hd := mem_allDarts d
  unfold repDart
  generalize allDarts n = xs at hd ⊢
  induction xs with
  | nil => simp at hd
  | cons a xs ih =>
    by_cases h : a = d
    case pos =>
      subst a
      simp
    case neg =>
      have hmem : d ∈ xs := by
        simpa [Ne.symm h] using hd
      simpa [List.find?, h] using ih hmem

/-- Recovering an edge partner from the original
edge set returns the original edge involution. -/
@[simp]
theorem recoverEdge_edges
    (M : Map4 n) (d : Dart n) :
    recoverEdge (edges M) d = M.edge d := by
  simp [recoverEdge, edgePartners_edges]


/-- The cyclic joint lists of a complete smoothing
leaf recover the original edge involution. -/
theorem recoverEdge_of_complete
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val) :
    recoverEdge
      ((freeCircleComponents T).attach.biUnion
        (fun C =>
          (T.circleEdges start hstart C).toFinset)) =
      ⇑S.map.edge := by
  rw [T.recoveredEdges_eq_edges h start hstart]
  funext d
  exact recoverEdge_edges S.map d

/-- Construct a four-valent combinatorial map from
a fixed-point-free involution on its darts. -/
def mapOfInvolution
    (f : Dart n → Dart n)
    (hinv : Function.Involutive f)
    (hfix : ∀ d, f d ≠ d) :
    Map4 n where
  edge := {
    toFun := f
    invFun := f
    left_inv := hinv
    right_inv := hinv
  }
  edge_involutive := hinv
  edge_no_fixed := hfix

/-- A four-valent combinatorial map is completely
determined by its edge pairing. -/
theorem map4_eq_of_edge_eq
    (M N : Map4 n)
    (h : ∀ d, M.edge d = N.edge d) :
    M = N := by
  cases M with
  | mk e hi hf =>
    cases N with
    | mk e' hi' hf' =>
      have he : e = e' := Equiv.ext h
      cases he
      rfl

/-- The set of undirected edges recovered from the
cyclic joint lists of all generated free circles. -/
def recoveredEdges
    (T : LinkTrace S)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val) :
    Finset (Finset (Dart n)) :=
  (freeCircleComponents T).attach.biUnion
    (fun C => (T.circleEdges start hstart C).toFinset)

/-- Reconstruct the underlying four-valent map from
the generated free circles of a complete leaf. -/
def recoveredMap
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val) :
    Map4 n := by
  refine mapOfInvolution
    (recoverEdge (T.recoveredEdges start hstart)) ?_ ?_
  · unfold recoveredEdges
    rw [T.recoverEdge_of_complete h start hstart]
    exact S.map.edge_involutive
  · unfold recoveredEdges
    rw [T.recoverEdge_of_complete h start hstart]
    exact S.map.edge_no_fixed

/-- Every complete smoothing leaf, retaining the
cyclically ordered entry and exit darts of its
generated joints, reconstructs the original
four-valent combinatorial map exactly. -/
theorem recoveredMap_eq_original
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val) :
    T.recoveredMap h start hstart = S.map := by
  apply map4_eq_of_edge_eq
  intro d
  change recoverEdge (T.recoveredEdges start hstart) d =
    S.map.edge d
  unfold recoveredEdges
  rw [T.recoverEdge_of_complete h start hstart]

/- Theorem (Reconstruction of the universe from a smoothing state).

Let \(U\) be a four-valent combinatorial map, and let \(L\) be any complete
smoothing of \(U\). Suppose that each generated circle retains the cyclically
ordered pairs of original entry and exit darts at its joints. Then \(L\)
determines \(U\) uniquely, independently of the starting dart chosen on each circle.

In symbols,
\[
\boxed{\operatorname{Reconstruct}(\operatorname{Smooth}_s(U))=U.}
\] -/

/-- Every dart-bearing strand component contains
an original incoming dart, even after collisions
have been introduced by smoothing. -/
theorem exists_incoming_of_componentOf
    (T : LinkTrace S) (d : Dart n) :
    ∃ x ∈ T.componentOf d, S.incoming x = true := by
  have hd : d ∈ T.componentOf d :=
    Finset.mem_union_left _
      ((T.mem_pathOf d d).mpr (.refl _ _))
  cases h : S.incoming d with
  | false =>
    refine ⟨S.map.edge d, T.componentOf_edge_closed hd, ?_⟩
    rw [T.incoming_edge, h]
    rfl
  | true =>
    exact ⟨d, hd, h⟩

/-- Recover the exit arrow of a joint from its
entry arrow and collision status. -/
def recoverExitIncoming
    (entryIncoming collided : Bool) : Bool :=
  if collided then entryIncoming else !entryIncoming

/-- Advance the incoming-arrow status through a
joint and its following original edge. -/
def nextIncoming
    (entryIncoming collided : Bool) : Bool :=
  if collided then !entryIncoming else entryIncoming

/-- Compatible visits preserve the incoming-arrow
status of traversal, while collisions reverse it. -/
theorem nextIncoming_eq
    (T : LinkTrace S) (d : Dart n) :
    nextIncoming (S.incoming d) (T.visitCollides d) =
      S.incoming (T.strandStep d) := by
  unfold strandStep
  rw [T.incoming_edge]
  unfold nextIncoming visitCollides
  cases S.incoming d <;>
    cases S.incoming (T.localPairing d) <;> rfl

/-- A detached visit to a smoothing joint, retaining
the ordered original darts and any collision colour.
No source diagram or trace is retained. -/
structure DecoratedJoint (n : ℕ) where
  /-- The dart through which traversal enters the joint. -/
  entry : Dart n
  /-- The dart through which traversal leaves the joint. -/
  exit : Dart n
  /-- The collision colour, or none for a compatible joint. -/
  hole : Option Hole
  deriving DecidableEq, Repr

namespace DecoratedJoint

/-- The original crossing at which this joint was formed. -/
def crossing (j : DecoratedJoint n) : Fin n :=
  j.entry.1

/-- Whether this joint records an orientation collision. -/
def collided (j : DecoratedJoint n) : Bool :=
  j.hole.isSome

/-- Whether the entry dart originally belonged
to the overpass. -/
def entryOver (j : DecoratedJoint n) : Bool :=
  TraceCore.overDart j.entry

/-- Whether the exit dart originally belonged
to the overpass. -/
def exitOver (j : DecoratedJoint n) : Bool :=
  TraceCore.overDart j.exit

/-- Forget the collision decoration, retaining the
ordered dart pair used for universe reconstruction. -/
def darts (j : DecoratedJoint n) : Dart n × Dart n :=
  (j.entry, j.exit)

end DecoratedJoint

/-- Extract a detached decorated joint at a visit
of a generated free circle. -/
def decoratedJointAt
    (T : LinkTrace S) (d : Dart n) :
    DecoratedJoint n where
  entry := d
  exit := T.localPairing d
  hole := T.visitHole d

/-- The cyclically ordered decorated joints of
a generated free circle. -/
def decoratedJointVisits
    (T : LinkTrace S)
    (start : Dart n)
    (_h : T.componentOf start ∈ freeCircleComponents T) :
    List (DecoratedJoint n) :=
  (T.strandVisits start).map T.decoratedJointAt

/-- Forgetting collision decorations recovers exactly
the ordered joint visits used in universe reconstruction. -/
theorem decoratedJointVisits_darts
    (T : LinkTrace S)
    (start : Dart n)
    (h : T.componentOf start ∈ freeCircleComponents T) :
    (T.decoratedJointVisits start h).map
      DecoratedJoint.darts =
        T.freeCircleJointVisits start h := by
  simp only [decoratedJointVisits, freeCircleJointVisits,
    List.map_map, Function.comp_def,
    decoratedJointAt, DecoratedJoint.darts]

/-- Recover the incoming-arrow assignment of both
darts at every decorated joint, propagating the
initial traversal phase through the joint list. -/
def recoverArrows :
    Bool → List (DecoratedJoint n) →
      List (Dart n × Bool)
  | _, [] => []
  | incoming, j :: js =>
      (j.entry, incoming) ::
      (j.exit, recoverExitIncoming incoming j.collided) ::
      recoverArrows (nextIncoming incoming j.collided) js

/-- Arrow reconstruction produces exactly two
dart assignments per decorated joint. -/
@[simp]
theorem recoverArrows_length
    (incoming : Bool)
    (visits : List (DecoratedJoint n)) :
    (recoverArrows incoming visits).length =
      2 * visits.length := by
  induction visits generalizing incoming with
  | nil => rfl
  | cons j js ih =>
    simp only [recoverArrows, List.length_cons, ih]
    omega

/-- The traversal phase remaining after passing
through a list of decorated joints. -/
def finalPhase :
    Bool → List (DecoratedJoint n) → Bool
  | incoming, [] => incoming
  | incoming, j :: js =>
      finalPhase (nextIncoming incoming j.collided) js

/-- Propagating phase through consecutive joint
lists agrees with propagating through their concatenation. -/
theorem finalPhase_append
    (incoming : Bool)
    (xs ys : List (DecoratedJoint n)) :
    finalPhase incoming (xs ++ ys) =
      finalPhase (finalPhase incoming xs) ys := by
  induction xs generalizing incoming with
  | nil => rfl
  | cons j js ih =>
    simp only [List.cons_append, finalPhase, ih]

/-- Arrow reconstruction on consecutive joint lists
uses the final phase of the first list as the initial
phase of the second. -/
theorem recoverArrows_append
    (incoming : Bool)
    (xs ys : List (DecoratedJoint n)) :
    recoverArrows incoming (xs ++ ys) =
      recoverArrows incoming xs ++
        recoverArrows (finalPhase incoming xs) ys := by
  induction xs generalizing incoming with
  | nil => rfl
  | cons j js ih =>
    simp only [List.cons_append, recoverArrows,
      finalPhase, ih]

/-- The collision indicator of a detached joint agrees
with the original trace's collision indicator. -/
theorem decoratedJointAt_collided
    (T : LinkTrace S) (d : Dart n) :
    (T.decoratedJointAt d).collided =
      T.visitCollides d := by
  change (T.visitHole d).isSome = T.visitCollides d
  unfold visitHole TraceCore.collisionHole
    TraceCore.CollisionAt visitCollides localPairing
  by_cases h : T.choice d.1 = none
  case pos =>
    have hopp : S.incoming (opposite d) =
        !S.incoming d := S.consistent.2 d
    rw [TraceCore.pairing_of_none _ _ h, hopp]
    cases S.incoming d <;> simp [h]
  case neg =>
    cases S.incoming d <;>
      cases S.incoming (TraceCore.pairing T.choice d) <;>
      simp [h]

/-- The original incoming-arrow assignments at both
darts of a visit, read directly from the source. -/
def originalVisitArrows
    (T : LinkTrace S) (d : Dart n) :
    List (Dart n × Bool) :=
  [(d, S.incoming d),
   (T.localPairing d, S.incoming (T.localPairing d))]

theorem recoverExitIncoming_eq
    (T : LinkTrace S) (d : Dart n) :
    recoverExitIncoming
      (S.incoming d) (T.visitCollides d) =
        S.incoming (T.localPairing d) := by
  unfold recoverExitIncoming visitCollides
  cases S.incoming d <;>
    cases S.incoming (T.localPairing d) <;> rfl

/-- Starting with the correct incoming-arrow status,
recursive phase propagation recovers every original
arrow along a traversal of arbitrary length. -/
theorem recoverArrows_walk
    (T : LinkTrace S) (k : ℕ) (d : Dart n) :
    recoverArrows (S.incoming d)
      ((Traversal.walk T.traversal⁻¹ k d).map
        T.decoratedJointAt) =
    (Traversal.walk T.traversal⁻¹ k d).flatMap
      T.originalVisitArrows := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Traversal.walk_succ]
    simp only [List.map_cons, recoverArrows,
      List.flatMap_cons, decoratedJointAt_collided]
    have hexit := T.recoverExitIncoming_eq d
    have hnext := T.nextIncoming_eq d
    have hstep := T.strandStep_eq_inv_traversal d
    simp only [hexit, hnext, hstep, ih]
    rfl

/-- Recursive phase propagation recovers every
original incoming-arrow assignment recorded along
a generated free circle. -/
theorem recoverArrows_decoratedJointVisits
    (T : LinkTrace S)
    (start : Dart n)
    (h : T.componentOf start ∈ freeCircleComponents T) :
    recoverArrows (S.incoming start)
      (T.decoratedJointVisits start h) =
    (T.strandVisits start).flatMap
      T.originalVisitArrows := by
  unfold decoratedJointVisits
  rw [T.strandVisits_eq_cycle]
  unfold Traversal.cycle
  exact T.recoverArrows_walk _ start

/-- When traversal begins at an incoming dart,
the detached decorated joint list recovers every
original arrow without an additional orientation bit. -/
theorem recoverArrows_of_incoming_start
    (T : LinkTrace S)
    (start : Dart n)
    (h : T.componentOf start ∈ freeCircleComponents T)
    (hin : S.incoming start = true) :
    recoverArrows true
      (T.decoratedJointVisits start h) =
    (T.strandVisits start).flatMap
      T.originalVisitArrows := by
  rw [← hin]
  exact T.recoverArrows_decoratedJointVisits start h

/-- The original arrow assignments along a strand
contain exactly the darts of its component, each
with its original incoming status. -/
theorem mem_originalVisitArrows_flatMap
    (T : LinkTrace S) (start d : Dart n) (b : Bool) :
    (d, b) ∈
      (T.strandVisits start).flatMap T.originalVisitArrows ↔
    d ∈ T.componentOf start ∧ b = S.incoming d := by
  have hmem (x : Dart n) :
      x ∈ T.strandVisits start ↔ x ∈ T.pathOf start := by
    rw [← List.mem_toFinset, T.strandVisits_toFinset]
  simp only [List.mem_flatMap, originalVisitArrows,
    List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, hmem]
  constructor
  · rintro ⟨x, hx, h | h⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨Finset.mem_union_left _ hx, rfl⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨T.componentOf_local_closed
        (Finset.mem_union_left _ hx), rfl⟩
  · rintro ⟨hd, rfl⟩
    rcases Finset.mem_union.mp hd with h₁ | h₂
    · exact ⟨d, h₁, Or.inl ⟨rfl, rfl⟩⟩
    · have he :=
        T.sameCycle_edge
          ((T.mem_pathOf _ _).mp h₂)
      rw [S.map.edge_involutive] at he
      have hp := he.apply_right
      change T.traversal.SameCycle start
        (T.localPairing (S.map.edge (S.map.edge d))) at hp
      rw [S.map.edge_involutive] at hp
      refine ⟨T.localPairing d,
        (T.mem_pathOf _ _).mpr hp, Or.inr ?_⟩
      rw [T.localPairing_involutive]
      exact ⟨rfl, rfl⟩

/-- Starting at an incoming dart, the detached joint
list recovers precisely the original arrow assignments
of its entire strand component. -/
theorem mem_recoverArrows_decoratedJointVisits
    (T : LinkTrace S)
    (start : Dart n)
    (h : T.componentOf start ∈ freeCircleComponents T)
    (hin : S.incoming start = true)
    (d : Dart n) (b : Bool) :
    (d, b) ∈ recoverArrows true
      (T.decoratedJointVisits start h) ↔
    d ∈ T.componentOf start ∧ b = S.incoming d := by
  rw [T.recoverArrows_of_incoming_start start h hin]
  exact T.mem_originalVisitArrows_flatMap start d b

/-- Collect the recovered incoming-arrow assignments
from the decorated joint lists of all generated
free circles. -/
def recoveredArrowSet
    (T : LinkTrace S)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val) :
    Finset (Dart n × Bool) :=
  (freeCircleComponents T).attach.biUnion fun C =>
    (recoverArrows true
      (T.decoratedJointVisits (start C)
        (by rw [hstart C]; exact C.property))).toFinset

/-- At a complete smoothing leaf, choosing an incoming
representative for each generated circle recovers
exactly the original arrow assignment of every dart. -/
theorem mem_recoveredArrowSet
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val)
    (hin : ∀ C, S.incoming (start C) = true)
    (d : Dart n) (b : Bool) :
    (d, b) ∈ T.recoveredArrowSet start hstart ↔
      b = S.incoming d := by
  unfold recoveredArrowSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨C, _, hC⟩
    rw [List.mem_toFinset] at hC
    exact ((T.mem_recoverArrows_decoratedJointVisits
      (start C) _ (hin C) d b).mp hC).2
  · intro hb
    let C : ↥(freeCircleComponents T) :=
      ⟨T.componentOf d,
        T.componentOf_mem_freeCircleComponents h d⟩
    refine ⟨C, Finset.mem_attach _ _, ?_⟩
    rw [List.mem_toFinset]
    apply (T.mem_recoverArrows_decoratedJointVisits
      (start C) _ (hin C) d b).mpr
    refine ⟨?_, hb⟩
    rw [hstart C]
    exact Finset.mem_union_left _
      ((T.mem_pathOf d d).mpr (.refl _ _))

/-- Recover the incoming-arrow function from a
detached collection of dart assignments. -/
def recoverIncoming
    (arrows : Finset (Dart n × Bool))
    (d : Dart n) : Bool :=
  decide ((d, true) ∈ arrows)

/-- The decorated joint lists of a complete smoothing
leaf, traversed from incoming representatives,
recover the original incoming-arrow function. -/
theorem recoverIncoming_of_complete
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val)
    (hin : ∀ C, S.incoming (start C) = true) :
    recoverIncoming
      (T.recoveredArrowSet start hstart) =
        S.incoming := by
  funext d
  unfold recoverIncoming
  have hm :=
    T.mem_recoveredArrowSet h start hstart hin d true
  cases hd : S.incoming d <;> simp [hm, hd]

/-- The reconstructed incoming arrows constitute
a valid orientation of the reconstructed map. -/
theorem recoveredIncoming_consistent
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val)
    (hin : ∀ C, S.incoming (start C) = true) :
    IsOrientation
      (T.recoveredMap h start hstart)
      (recoverIncoming
        (T.recoveredArrowSet start hstart)) := by
  rw [T.recoveredMap_eq_original h start hstart,
    T.recoverIncoming_of_complete h start hstart hin]
  exact S.consistent

/-- Reconstruct an oriented diagram from the generated
free circles of a complete smoothing leaf, preserving
inherited dart-free circles and the exterior dart. -/
def recoveredOrientedDiagram
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val)
    (hin : ∀ C, S.incoming (start C) = true) :
    Neuna.Clean.OrientedDiagram n where
  toMap4 := T.recoveredMap h start hstart
  incoming :=
    recoverIncoming (T.recoveredArrowSet start hstart)
  consistent :=
    T.recoveredIncoming_consistent h start hstart hin
  circles := S.circles
  exteriorDart := S.diagram.exteriorDart

/-- An oriented diagram is determined by its map,
incoming arrows, inherited circles and exterior dart. -/
theorem orientedDiagram_eq_of_fields
    (D E : Neuna.Clean.OrientedDiagram n)
    (hm : D.toMap4 = E.toMap4)
    (hi : D.incoming = E.incoming)
    (hc : D.circles = E.circles)
    (he : D.exteriorDart = E.exteriorDart) :
    D = E := by
  cases D
  cases E
  dsimp only at hm hi hc he
  subst_vars
  rfl

/-- Every complete smoothing leaf, retaining cyclically
ordered decorated joints traversed from incoming darts,
together with inherited circles and the original exterior
dart, reconstructs the original oriented diagram exactly. -/
theorem recoveredOrientedDiagram_eq_original
    (T : LinkTrace S) (h : T.Complete)
    (start : ↥(freeCircleComponents T) → Dart n)
    (hstart : ∀ C, T.componentOf (start C) = C.val)
    (hin : ∀ C, S.incoming (start C) = true) :
    T.recoveredOrientedDiagram h start hstart hin =
      S.diagram := by
  apply orientedDiagram_eq_of_fields
  · exact T.recoveredMap_eq_original h start hstart
  · exact T.recoverIncoming_of_complete h start hstart hin
  · rfl
  · rfl

/-- A detached complete smoothing leaf containing
all information required for diagram reconstruction,
without retaining the original diagram or trace. -/
structure DetachedLeaf (n : ℕ) where
  /-- Generated circles, each traversed cyclically
  from an originally incoming dart. -/
  generated : Multiset (List (DecoratedJoint n))
  /-- Original crossing-free circles, preserved
  with their labels, senses and ordering. -/
  inherited : List Neuna.Clean.Circle
  /-- The original distinguished exterior dart,
  when one exists. -/
  exteriorDart : Option (Dart n)

/-- Every generated free circle contains an
originally incoming dart. -/
theorem exists_incoming_of_freeCircle
    (T : LinkTrace S)
    (C : ↥(freeCircleComponents T)) :
    ∃ d ∈ C.val, S.incoming d = true := by
  obtain ⟨x, hx⟩ :=
    T.exists_componentOf_of_mem_freeCircleComponents
      C.property
  rw [← hx]
  exact T.exists_incoming_of_componentOf x

/-- Select the first originally incoming dart of
a generated free circle in canonical dart order,
certifying membership and incoming status. -/
def incomingStart
    (T : LinkTrace S)
    (C : ↥(freeCircleComponents T)) :
    {d : Dart n // d ∈ C.val ∧ S.incoming d = true} := by
  let p : Dart n → Bool :=
    fun d => decide (d ∈ C.val) && S.incoming d
  match hfind : (allDarts n).find? p with
  | some d =>
    refine ⟨d, ?_⟩
    have hp := List.find?_some hfind
    simpa [p] using hp
  | none =>
    exfalso
    obtain ⟨d, hd, hin⟩ :=
      T.exists_incoming_of_freeCircle C
    have hn := List.find?_eq_none.mp hfind
    exact hn d (mem_allDarts d) (by simp [p, hd, hin])

/-- The selected incoming representative belongs
to precisely the requested strand component. -/
theorem incomingStart_componentOf
    (T : LinkTrace S)
    (C : ↥(freeCircleComponents T)) :
    T.componentOf (T.incomingStart C).val = C.val := by
  obtain ⟨x, hx⟩ :=
    T.exists_componentOf_of_mem_freeCircleComponents
      C.property
  refine Eq.trans ?_ hx
  apply T.componentOf_eq_of_common_dart
    (d := (T.incomingStart C).val)
  · exact Finset.mem_union_left _
      ((T.mem_pathOf _ _).mpr (.refl _ _))
  · rw [hx]
    exact (T.incomingStart C).property.1

/-- The selected representative is originally incoming. -/
theorem incomingStart_incoming
    (T : LinkTrace S)
    (C : ↥(freeCircleComponents T)) :
    S.incoming (T.incomingStart C).val = true :=
  (T.incomingStart C).property.2

/-- Extract a detached decorated joint list from
a generated circle, beginning at an incoming dart. -/
def detachCircle
    (T : LinkTrace S)
    (C : ↥(freeCircleComponents T)) :
    List (DecoratedJoint n) :=
  T.decoratedJointVisits (T.incomingStart C).val
    (by
      rw [T.incomingStart_componentOf C]
      exact C.property)

/-- Detach a complete smoothing leaf from its source,
retaining generated joint lists, inherited circles
and the original exterior dart. -/
def detach
    (T : LinkTrace S) (_h : T.Complete) :
    DetachedLeaf n where
  generated :=
    (freeCircleComponents T).attach.val.map
      (fun C => T.detachCircle C)
  inherited := S.circles
  exteriorDart := S.diagram.exteriorDart

namespace DetachedLeaf

/-- Recover the original undirected edge set using
only the cyclic adjacency of detached joint visits. -/
def recoveredEdges (L : DetachedLeaf n) :
    Finset (Finset (Dart n)) :=
  L.generated.toFinset.biUnion fun visits =>
    (edgeMultisetOfJointVisits
      (visits.map DecoratedJoint.darts)).toFinset

/-- Recover the original incoming-arrow assignments
using only the detached joints and the incoming-start
traversal convention. -/
def recoveredArrows (L : DetachedLeaf n) :
    Finset (Dart n × Bool) :=
  L.generated.toFinset.biUnion fun visits =>
    (recoverArrows true visits).toFinset

/-- Recover the edge function from a detached leaf. -/
def edge (L : DetachedLeaf n) : Dart n → Dart n :=
  recoverEdge L.recoveredEdges

/-- Recover the incoming-arrow function from
a detached leaf. -/
def incoming (L : DetachedLeaf n) : Dart n → Bool :=
  recoverIncoming L.recoveredArrows

end DetachedLeaf

/-- Taking the union of a function over detached
circles agrees with taking the union over the
original generated-circle representatives. -/
theorem detach_biUnion
    {α : Type*} [DecidableEq α]
    (T : LinkTrace S) (h : T.Complete)
    (f : List (DecoratedJoint n) → Finset α) :
    (T.detach h).generated.toFinset.biUnion f =
      (freeCircleComponents T).attach.biUnion
        (fun C => f (T.detachCircle C)) := by
  ext x
  simp only [detach, Finset.mem_biUnion,
    Multiset.mem_toFinset, Multiset.mem_map]
  constructor
  · rintro ⟨visits, ⟨C, hC, rfl⟩, hx⟩
    exact ⟨C, hC, hx⟩
  · rintro ⟨C, hC, hx⟩
    exact ⟨T.detachCircle C, ⟨C, hC, rfl⟩, hx⟩



end Neuna.Representations.LinkTrace
