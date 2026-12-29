module

public import Neuna.Representations.Trace.LinkComponents
/-! Shared finite-partition accounting for generated joints. The embedding accommodates
interior darts of tangles without assigning inherited circle decorations to fictitious darts. -/

@[expose] public section

namespace Neuna.Representations.LinkTrace

open Neuna.CombinatorialMaps

variable {n : ℕ} {S : TraceSource n}


/-- The incoming darts of the strand component through d. -/
def incomingDarts (T : LinkTrace S) (d : Dart n) :
    Finset (Dart n) :=
  (T.componentOf d).filter fun x => S.incoming x = true

/-- The outgoing darts of the strand component through d. -/
def outgoingDarts (T : LinkTrace S) (d : Dart n) :
    Finset (Dart n) :=
  (T.componentOf d).filter fun x => S.incoming x = false

/-- Every strand component has equally many incoming
and outgoing darts, paired by the edge involution. -/
theorem incomingDarts_card_eq_outgoingDarts_card
    (T : LinkTrace S) (d : Dart n) :
    (T.incomingDarts d).card = (T.outgoingDarts d).card := by
  apply Finset.card_bij (fun x _ => S.map.edge x)
  · intro x hx
    obtain ⟨hc, hi⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨T.componentOf_edge_closed hc, ?_⟩
    rw [T.incoming_edge, hi]
    rfl
  · intro x _ y _ h
    exact S.map.edge.injective h
  · intro y hy
    obtain ⟨hc, ho⟩ := Finset.mem_filter.mp hy
    refine ⟨S.map.edge y, ?_, S.map.edge_involutive y⟩
    apply Finset.mem_filter.mpr
    refine ⟨T.componentOf_edge_closed hc, ?_⟩
    rw [T.incoming_edge, ho]
    rfl

/-- Incoming darts whose local partners are outgoing. -/
def ordinaryIncomingDarts (T : LinkTrace S) (d : Dart n) :
    Finset (Dart n) :=
  (T.incomingDarts d).filter fun x =>
    S.incoming (T.localPairing x) = false

/-- Outgoing darts whose local partners are incoming. -/
def ordinaryOutgoingDarts (T : LinkTrace S) (d : Dart n) :
    Finset (Dart n) :=
  (T.outgoingDarts d).filter fun x =>
    S.incoming (T.localPairing x) = true

/-- Every strand component has equally many ordinary
incoming and ordinary outgoing darts, paired by the
local pairing involution. -/
theorem ordinaryIncomingDarts_card_eq_ordinaryOutgoingDarts_card
    (T : LinkTrace S) (d : Dart n) :
    (T.ordinaryIncomingDarts d).card =
    (T.ordinaryOutgoingDarts d).card := by
  apply Finset.card_bij (fun x _ => T.localPairing x)
  · intro x hx
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hx
    obtain ⟨hc, hor⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_filter.mpr
        ⟨T.componentOf_local_closed hc, hp⟩
    · rw [T.localPairing_involutive x]
      exact hor
  · intro x _ y _ h
    exact T.localPairing_involutive.injective h
  · intro y hy
    obtain ⟨ho, hp⟩ := Finset.mem_filter.mp hy
    obtain ⟨hc, hor⟩ := Finset.mem_filter.mp ho
    refine ⟨T.localPairing y, ?_, T.localPairing_involutive y⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_filter.mpr
        ⟨T.componentOf_local_closed hc, hp⟩
    · rw [T.localPairing_involutive y]
      exact hor

/-- Incoming darts whose local partners are also incoming. -/
def blackCollisionDarts (T : LinkTrace S) (d : Dart n) :
    Finset (Dart n) :=
  (T.incomingDarts d).filter fun x =>
    S.incoming (T.localPairing x) = true

/-- Outgoing darts whose local partners are also outgoing. -/
def whiteCollisionDarts (T : LinkTrace S) (d : Dart n) :
    Finset (Dart n) :=
  (T.outgoingDarts d).filter fun x =>
    S.incoming (T.localPairing x) = false

/-- Incoming darts partition into black collision darts
and ordinary incoming darts. -/
theorem incomingDarts_partition
    (T : LinkTrace S) (d : Dart n) :
    T.incomingDarts d =
      T.blackCollisionDarts d ∪ T.ordinaryIncomingDarts d := by
  ext x
  cases h : S.incoming (T.localPairing x) <;>
    simp [blackCollisionDarts, ordinaryIncomingDarts, h]

theorem incomingDarts_disjoint
    (T : LinkTrace S) (d : Dart n) :
    Disjoint (T.blackCollisionDarts d)
      (T.ordinaryIncomingDarts d) := by
  rw [Finset.disjoint_left]
  intro x hb ho
  have h₁ := (Finset.mem_filter.mp hb).2
  have h₂ := (Finset.mem_filter.mp ho).2
  simp_all

/-- Outgoing darts partition into white collision darts
and ordinary outgoing darts. -/
theorem outgoingDarts_partition
    (T : LinkTrace S) (d : Dart n) :
    T.outgoingDarts d =
      T.whiteCollisionDarts d ∪ T.ordinaryOutgoingDarts d := by
  ext x
  cases h : S.incoming (T.localPairing x) <;>
    simp [whiteCollisionDarts, ordinaryOutgoingDarts, h]

theorem outgoingDarts_disjoint
    (T : LinkTrace S) (d : Dart n) :
    Disjoint (T.whiteCollisionDarts d)
      (T.ordinaryOutgoingDarts d) := by
  rw [Finset.disjoint_left]
  intro x hw ho
  have h₁ := (Finset.mem_filter.mp hw).2
  have h₂ := (Finset.mem_filter.mp ho).2
  simp_all

theorem incomingDarts_card
    (T : LinkTrace S) (d : Dart n) :
    (T.incomingDarts d).card =
      (T.blackCollisionDarts d).card +
      (T.ordinaryIncomingDarts d).card := by
  rw [T.incomingDarts_partition d,
      Finset.card_union_of_disjoint (T.incomingDarts_disjoint d)]

theorem outgoingDarts_card
    (T : LinkTrace S) (d : Dart n) :
    (T.outgoingDarts d).card =
      (T.whiteCollisionDarts d).card +
      (T.ordinaryOutgoingDarts d).card := by
  rw [T.outgoingDarts_partition d,
      Finset.card_union_of_disjoint (T.outgoingDarts_disjoint d)]

/-- Every strand component has equally many black
and white collision darts. -/
theorem blackCollisionDarts_card_eq_whiteCollisionDarts_card
    (T : LinkTrace S) (d : Dart n) :
    (T.blackCollisionDarts d).card =
      (T.whiteCollisionDarts d).card := by
  have h₁ := T.incomingDarts_card_eq_outgoingDarts_card d
  have h₂ :=
    T.ordinaryIncomingDarts_card_eq_ordinaryOutgoingDarts_card d
  rw [T.incomingDarts_card d, T.outgoingDarts_card d] at h₁
  omega

/-- A collision occurs precisely when locally paired
darts have the same incoming status. An unresolved
crossing cannot satisfy this condition. -/
theorem collisionAt_iff_same_incoming
    (T : LinkTrace S) (x : Dart n) :
    T.CollisionAt x ↔
      S.incoming (T.localPairing x) = S.incoming x := by
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    intro hn
    have hp : T.localPairing x = opposite x := by
      simp [localPairing, TraceCore.pairing, hn]
    rw [hp] at h
    have ho : S.incoming (opposite x) = !S.incoming x :=
      S.consistent.2 x
    rw [ho] at h
    cases hx : S.incoming x <;> simp [hx] at h

/-- A black collision dart belongs to the component,
is a collision dart, and is incoming. -/
theorem mem_blackCollisionDarts_iff
    (T : LinkTrace S) (d x : Dart n) :
    x ∈ T.blackCollisionDarts d ↔
      x ∈ T.componentOf d ∧
      T.CollisionAt x ∧
      S.incoming x = true := by
  simp only [blackCollisionDarts, incomingDarts,
    Finset.mem_filter, T.collisionAt_iff_same_incoming]
  cases hx : S.incoming x <;> simp

/-- A white collision dart belongs to the component,
is a collision dart, and is outgoing. -/
theorem mem_whiteCollisionDarts_iff
    (T : LinkTrace S) (d x : Dart n) :
    x ∈ T.whiteCollisionDarts d ↔
      x ∈ T.componentOf d ∧
      T.CollisionAt x ∧
      S.incoming x = false := by
  simp only [whiteCollisionDarts, outgoingDarts,
    Finset.mem_filter, T.collisionAt_iff_same_incoming]
  cases hx : S.incoming x <;> simp

theorem mem_blackCollisionDarts_iff_visitHole
    (T : LinkTrace S) (d x : Dart n) :
    x ∈ T.blackCollisionDarts d ↔
      x ∈ T.componentOf d ∧
      T.visitHole x = some .black := by
  rw [T.mem_blackCollisionDarts_iff,
      T.visitHole_eq_black_iff]

theorem mem_whiteCollisionDarts_iff_visitHole
    (T : LinkTrace S) (d x : Dart n) :
    x ∈ T.whiteCollisionDarts d ↔
      x ∈ T.componentOf d ∧
      T.visitHole x = some .white := by
  rw [T.mem_whiteCollisionDarts_iff,
      T.visitHole_eq_white_iff]

/-- The local partner of a collision dart is itself
a collision dart. -/
theorem collisionAt_localPairing
    (T : LinkTrace S) (x : Dart n)
    (h : T.CollisionAt x) :
    T.CollisionAt (T.localPairing x) := by
  rw [T.collisionAt_iff_same_incoming] at h ⊢
  rw [T.localPairing_involutive x]
  exact h.symm

/-- Every collision joint consists of exactly two
distinct darts. -/
theorem collisionJoint_card
    (T : LinkTrace S) (J : Finset (Dart n))
    (hJ : J ∈ T.collisionJoints) :
    J.card = 2 := by
  change J ∈ T.collisionDarts.image
    (fun x => ({x, T.localPairing x} : Finset (Dart n))) at hJ
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hJ
  exact Finset.card_pair (Ne.symm (T.localPairing_no_fixed x))

/-- Every collision joint consists entirely of black
collision darts or entirely of white collision darts. -/
theorem collisionJoint_monochromatic
    (T : LinkTrace S) (J : Finset (Dart n))
    (hJ : J ∈ T.collisionJoints) :
    (∀ x ∈ J, T.visitHole x = some .black) ∨
    (∀ x ∈ J, T.visitHole x = some .white) := by
  change J ∈ T.collisionDarts.image
    (fun x => ({x, T.localPairing x} : Finset (Dart n))) at hJ
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hJ
  have hc : T.CollisionAt x :=
    (Finset.mem_filter.mp hx).2
  have hp := T.collisionAt_localPairing x hc
  have he := (T.collisionAt_iff_same_incoming x).mp hc
  cases hi : S.incoming x with
  | false =>
    right
    intro y hy
    rw [T.visitHole_eq_white_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨hc, hi⟩
    · exact ⟨hp, he.trans hi⟩
  | true =>
    left
    intro y hy
    rw [T.visitHole_eq_black_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨hc, hi⟩
    · exact ⟨hp, he.trans hi⟩

/-- Either dart of a collision joint uniquely
determines the entire joint. -/
theorem collisionJoint_eq_of_mem
    (T : LinkTrace S) (J : Finset (Dart n))
    (hJ : J ∈ T.collisionJoints)
    (x : Dart n) (hx : x ∈ J) :
    J = {x, T.localPairing x} := by
  change J ∈ T.collisionDarts.image
    (fun y => ({y, T.localPairing y} : Finset (Dart n))) at hJ
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hJ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · rfl
  · rw [T.localPairing_involutive y]
    exact Finset.pair_comm _ _

/-- Distinct collision joints share no darts. -/
theorem collisionJoints_disjoint
    (T : LinkTrace S)
    {J K : Finset (Dart n)}
    (hJ : J ∈ T.collisionJoints)
    (hK : K ∈ T.collisionJoints)
    (hne : J ≠ K) :
    Disjoint J K := by
  rw [Finset.disjoint_left]
  intro x hx hy
  apply hne
  exact (T.collisionJoint_eq_of_mem J hJ x hx).trans
    (T.collisionJoint_eq_of_mem K hK x hy).symm

/-- The family of collision joints is pairwise disjoint. -/
theorem collisionJoints_pairwiseDisjoint
    (T : LinkTrace S) :
    (↑T.collisionJoints : Set (Finset (Dart n))).PairwiseDisjoint
      id := by
  intro J hJ K hK hne
  exact T.collisionJoints_disjoint hJ hK hne

/-- Black collision joints belonging to the strand
component through d. -/
def blackCollisionJoints (T : LinkTrace S) (d : Dart n) :
    Finset (Finset (Dart n)) :=
  T.collisionJoints.filter fun J =>
    J ⊆ T.blackCollisionDarts d

/-- White collision joints belonging to the strand
component through d. -/
def whiteCollisionJoints (T : LinkTrace S) (d : Dart n) :
    Finset (Finset (Dart n)) :=
  T.collisionJoints.filter fun J =>
    J ⊆ T.whiteCollisionDarts d

/-- The collision joints of a strand component are exactly its black and white joints;
monochromaticity ensures that every retained joint belongs to one of these families. -/
theorem collisionJoints_componentOf_eq_union
    (T : LinkTrace S) (d : Dart n) :
    (T.collisionJoints.filter (fun J => J ⊆ T.componentOf d)) =
      T.blackCollisionJoints d ∪ T.whiteCollisionJoints d := by
  ext J
  simp only [blackCollisionJoints, whiteCollisionJoints,
    Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hJ, hcomponent⟩
    rcases T.collisionJoint_monochromatic J hJ with hblack | hwhite
    · exact Or.inl ⟨hJ, fun x hx =>
        (T.mem_blackCollisionDarts_iff_visitHole d x).mpr
          ⟨hcomponent hx, hblack x hx⟩⟩
    · exact Or.inr ⟨hJ, fun x hx =>
        (T.mem_whiteCollisionDarts_iff_visitHole d x).mpr
          ⟨hcomponent hx, hwhite x hx⟩⟩
  · rintro (⟨hJ, hblack⟩ | ⟨hJ, hwhite⟩)
    · exact ⟨hJ, fun x hx =>
        ((T.mem_blackCollisionDarts_iff_visitHole d x).mp (hblack hx)).1⟩
    · exact ⟨hJ, fun x hx =>
        ((T.mem_whiteCollisionDarts_iff_visitHole d x).mp (hwhite hx)).1⟩

theorem blackCollisionDarts_local_closed
    (T : LinkTrace S) (d x : Dart n)
    (hx : x ∈ T.blackCollisionDarts d) :
    T.localPairing x ∈ T.blackCollisionDarts d := by
  rw [T.mem_blackCollisionDarts_iff] at hx ⊢
  obtain ⟨hc, hcol, hi⟩ := hx
  refine ⟨T.componentOf_local_closed hc,
    T.collisionAt_localPairing x hcol, ?_⟩
  exact ((T.collisionAt_iff_same_incoming x).mp hcol).trans hi

theorem whiteCollisionDarts_local_closed
    (T : LinkTrace S) (d x : Dart n)
    (hx : x ∈ T.whiteCollisionDarts d) :
    T.localPairing x ∈ T.whiteCollisionDarts d := by
  rw [T.mem_whiteCollisionDarts_iff] at hx ⊢
  obtain ⟨hc, hcol, hi⟩ := hx
  refine ⟨T.componentOf_local_closed hc,
    T.collisionAt_localPairing x hcol, ?_⟩
  exact ((T.collisionAt_iff_same_incoming x).mp hcol).trans hi

/-- Every collision dart determines a collision joint. -/
theorem pair_mem_collisionJoints
    (T : LinkTrace S) (x : Dart n)
    (hx : T.CollisionAt x) :
    ({x, T.localPairing x} : Finset (Dart n)) ∈
      T.collisionJoints := by
  change _ ∈ T.collisionDarts.image
    (fun y => ({y, T.localPairing y} : Finset (Dart n)))
  apply Finset.mem_image.mpr
  exact ⟨x, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hx⟩, rfl⟩

/-- The union of the black collision joints of a
component is exactly its set of black collision darts. -/
theorem blackCollisionDarts_eq_biUnion
    (T : LinkTrace S) (d : Dart n) :
    T.blackCollisionDarts d =
      (T.blackCollisionJoints d).biUnion id := by
  ext x
  constructor
  · intro hx
    have hc :=
      ((T.mem_blackCollisionDarts_iff d x).mp hx).2.1
    have hp := T.blackCollisionDarts_local_closed d x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨{x, T.localPairing x}, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨T.pair_mem_collisionJoints x hc, ?_⟩
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hx
      · exact hp
    · simp
  · intro hx
    obtain ⟨J, hJ, hxJ⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hJ).2 hxJ

/-- The union of the white collision joints of a
component is exactly its set of white collision darts. -/
theorem whiteCollisionDarts_eq_biUnion
    (T : LinkTrace S) (d : Dart n) :
    T.whiteCollisionDarts d =
      (T.whiteCollisionJoints d).biUnion id := by
  ext x
  constructor
  · intro hx
    have hc :=
      ((T.mem_whiteCollisionDarts_iff d x).mp hx).2.1
    have hp := T.whiteCollisionDarts_local_closed d x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨{x, T.localPairing x}, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨T.pair_mem_collisionJoints x hc, ?_⟩
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hx
      · exact hp
    · simp
  · intro hx
    obtain ⟨J, hJ, hxJ⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hJ).2 hxJ

/-- The union of any collection of collision joints
contains exactly twice as many darts as joints. -/
theorem collisionJoints_biUnion_card
    (T : LinkTrace S)
    (Js : Finset (Finset (Dart n)))
    (hJs : Js ⊆ T.collisionJoints) :
    (Js.biUnion id).card = 2 * Js.card := by
  rw [Finset.card_biUnion]
  · calc
      _ = ∑ _J ∈ Js, 2 := by
        apply Finset.sum_congr rfl
        intro J hJ
        exact T.collisionJoint_card J (hJs hJ)
      _ = _ := by simp [mul_comm]
  · intro J hJ K hK hne
    exact T.collisionJoints_disjoint (hJs hJ) (hJs hK) hne

/-- Each black collision joint accounts for exactly
two black collision darts. -/
theorem blackCollisionDarts_card
    (T : LinkTrace S) (d : Dart n) :
    (T.blackCollisionDarts d).card =
      2 * (T.blackCollisionJoints d).card := by
  rw [T.blackCollisionDarts_eq_biUnion d]
  apply T.collisionJoints_biUnion_card
  exact Finset.filter_subset _ _

/-- Each white collision joint accounts for exactly
two white collision darts. -/
theorem whiteCollisionDarts_card
    (T : LinkTrace S) (d : Dart n) :
    (T.whiteCollisionDarts d).card =
      2 * (T.whiteCollisionJoints d).card := by
  rw [T.whiteCollisionDarts_eq_biUnion d]
  apply T.collisionJoints_biUnion_card
  exact Finset.filter_subset _ _

/-- Every dart-bearing strand component of a link trace
contains equally many black and white collision joints.

This holds for partially smoothed traces as well as
complete smoothing states. No planarity assumption
is required. -/
theorem blackCollisionJoints_card_eq_whiteCollisionJoints_card
    (T : LinkTrace S) (d : Dart n) :
    (T.blackCollisionJoints d).card =
      (T.whiteCollisionJoints d).card := by
  have h :=
    T.blackCollisionDarts_card_eq_whiteCollisionDarts_card d
  rw [T.blackCollisionDarts_card d,
      T.whiteCollisionDarts_card d] at h
  omega

/-- A collision joint cannot belong to both colour families: its two darts cannot
be simultaneously incoming and outgoing. -/
theorem blackCollisionJoints_disjoint_whiteCollisionJoints
    (T : LinkTrace S) (d : Dart n) :
    Disjoint (T.blackCollisionJoints d) (T.whiteCollisionJoints d) := by
  rw [Finset.disjoint_left]
  intro J hblack hwhite
  obtain ⟨hJ, hblack⟩ := Finset.mem_filter.mp hblack
  have hwhite := (Finset.mem_filter.mp hwhite).2
  have hcard := T.collisionJoint_card J hJ
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  have hb := ((T.mem_blackCollisionDarts_iff d x).mp (hblack hx)).2.2
  have hw := ((T.mem_whiteCollisionDarts_iff d x).mp (hwhite hx)).2.2
  exact Bool.noConfusion (hb.symm.trans hw)

/-- The generated collision count on a strand component is twice its black-joint count,
because its black and white joint families are disjoint and have equal cardinalities. -/
theorem collisionCountOn_eq_two_mul_black
    (T : LinkTrace S) (d : Dart n) :
    collisionCountOn T.collisionJoints (T.componentOf d) =
      2 * (T.blackCollisionJoints d).card := by
  unfold collisionCountOn
  rw [T.collisionJoints_componentOf_eq_union d,
    Finset.card_union_of_disjoint (T.blackCollisionJoints_disjoint_whiteCollisionJoints d),
    ← T.blackCollisionJoints_card_eq_whiteCollisionJoints_card d]
  omega

/-- Every dart-bearing strand component of a link trace
contains an even number of generated collision joints. -/
theorem collisionCountOn_even
    (T : LinkTrace S) (d : Dart n) :
    Even (collisionCountOn T.collisionJoints (T.componentOf d)) := by
  rw [T.collisionCountOn_eq_two_mul_black d]
  exact ⟨(T.blackCollisionJoints d).card, by rw [two_mul]⟩

/-- Every dart-bearing strand component is the component
of some representative dart. -/
theorem exists_componentOf_of_mem_strandDartComponents
    (T : LinkTrace S) {C : Finset (Dart n)}
    (hC : C ∈ T.strandDartComponents) :
    ∃ d : Dart n, T.componentOf d = C := by
  unfold strandDartComponents RotationMap.Search.components at hC
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hC
  exact ⟨d, (T.strand_close_eq_componentOf d).symm.trans hd⟩

/-- Every member of the dart-bearing strand partition
has an even generated collision count. -/
theorem collisionCountOn_even_of_mem_strandDartComponents
    (T : LinkTrace S) {C : Finset (Dart n)}
    (hC : C ∈ T.strandDartComponents) :
    Even (collisionCountOn T.collisionJoints C) := by
  obtain ⟨d, rfl⟩ :=
    T.exists_componentOf_of_mem_strandDartComponents hC
  exact T.collisionCountOn_even d

/-- Every entry of the generated collision multiset
of a link trace is even. Original dart-free circles
contribute zero generated collisions. -/
theorem even_of_mem_collisionMultiset
    (T : LinkTrace S) {k : ℕ}
    (hk : k ∈ T.collisionMultiset) :
    Even k := by
  unfold collisionMultiset at hk
  rcases Multiset.mem_add.mp hk with hc | hz
  · unfold CollisionAccounting.componentCounts at hc
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hc
    rw [Finset.mem_val] at hC
    have he :=
      T.collisionCountOn_even_of_mem_strandDartComponents hC
    simpa [collisionCountOn] using he
  · have hzero : k = 0 := Multiset.eq_of_mem_replicate hz
    rw [hzero]
    exact ⟨0, rfl⟩

end Neuna.Representations.LinkTrace
