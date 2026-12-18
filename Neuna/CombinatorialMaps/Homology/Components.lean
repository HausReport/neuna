module

public import Neuna.CombinatorialMaps.Homology.Boundary
public import Neuna.CombinatorialMaps.Homology.EulerExactness
public import Neuna.CombinatorialMaps.Component
public import Neuna.CombinatorialMaps.GroupTheory.Traversal

/-!
# Cellular cycles associated with strand components
-/

@[expose] public section

namespace Neuna.CombinatorialMaps.Homology

open scoped BigOperators

private theorem sum_zmod4_eq_zero {f : ZMod 4 → ZMod 2}
    (h : ∀ i, f (i + 2) = f i) : ∑ i : ZMod 4, f i = 0 := by
  let e := ZMod.finEquiv 4
  let g : Fin 4 → ZMod 2 := fun i => f (e i)
  have hsum : (∑ i : ZMod 4, f i) = ∑ i : Fin 4, g i := by
    symm
    exact Fintype.sum_equiv e g f (by intro i; rfl)
  rw [hsum]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  change g 0 + (g 1 + (g 2 + (g 3 + 0))) = 0
  have h02 : g 2 = g 0 := by
    change f (e 2) = f (e 0)
    have he2 : e 2 = (0 : ZMod 4) + 2 := by decide
    have he0 : e 0 = (0 : ZMod 4) := by decide
    rw [he2, he0]
    exact h 0
  have h13 : g 3 = g 1 := by
    change f (e 3) = f (e 1)
    have he3 : e 3 = (1 : ZMod 4) + 2 := by decide
    have he1 : e 1 = (1 : ZMod 4) := by decide
    rw [he3, he1]
    exact h 1
  rw [h02, h13]
  simp only [add_zero]
  have hdouble (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide
  calc
    g 0 + (g 1 + (g 0 + g 1)) = (g 0 + g 0) + (g 1 + g 1) := by ac_rfl
    _ = 0 := by simp [hdouble]

/-- At a crossing, a dart outside an opposite-closed pair belongs to the
other opposite pair. -/
private theorem rotate_mem_of_disjoint_opposite_closed
    (A B : Finset (Dart n))
    (hA : ∀ x ∈ A, opposite x ∈ A)
    (hB : ∀ x ∈ B, opposite x ∈ B)
    (hdisj : Disjoint A B)
    {a b : Dart n} (ha : a ∈ A) (hb : b ∈ B) (hv : a.1 = b.1) :
    rotate a ∈ B := by
  have hdis := Finset.disjoint_left.mp hdisj
  have hba : b ≠ a := by
    intro heq
    exact hdis ha (heq ▸ hb)
  have hbo : b ≠ opposite a := by
    intro heq
    exact hdis (hA a ha) (heq ▸ hb)
  rcases a with ⟨v, i⟩
  rcases b with ⟨w, j⟩
  dsimp at hv
  subst w
  have hcases : j = i + 1 ∨ j = i + 3 := by
    have hji : j ≠ i := by
      intro h
      apply hba
      cases h
      rfl
    have hjo : j ≠ i + 2 := by
      intro h
      apply hbo
      cases h
      rfl
    have hfour : ∀ i j : ZMod 4, j ≠ i → j ≠ i + 2 →
        j = i + 1 ∨ j = i + 3 := by decide
    exact hfour i j hji hjo
  rcases hcases with h | h
  · have : rotate (v, i) = (v, j) := by
      simp [rotate, h]
    rw [this]
    exact hb
  · have : rotate (v, i) = opposite (v, j) := by
      simp only [rotate, opposite]
      congr 1
      rw [h]
      have hfive : (5 : ZMod 4) = 1 := by decide
      ring_nf
      rw [hfive]
    rw [this]
    exact hB (v, j) hb

/-- The mod-two edge chain carried by a strand component. -/
noncomputable def componentChain (M : Map4 n) (d : Dart n) : C1 M :=
  fun e => if edgeRep M e ∈ componentOf M d then 1 else 0

theorem componentChain_apply (M : Map4 n) (d x : Dart n) :
    componentChain M d (edgeIndex M x) =
      if x ∈ componentOf M d then 1 else 0 := by
  unfold componentChain
  rcases edgeRep_cases M x with h | h
  · rw [h]
  · rw [h]
    have he : M.edge x ∈ componentOf M d ↔ x ∈ componentOf M d := by
      constructor
      · intro hx
        have := componentOf_edge_closed M hx
        have hxx : M.edge (M.edge x) = x := M.edge_involutive x
        simpa only [hxx] using this
      · exact componentOf_edge_closed M
    simp [he]

private theorem rotate_pathPerm_eq_sidePort (M : Map4 n) (d : Dart n) :
      rotate (pathPerm M d) = rotateBack (M.edge d) := by
    rw [pathPerm_apply, pathNext]
    have h (e : Dart n) : rotate (opposite e) = rotateBack e := by
      rcases e with ⟨v, i⟩
      change (v, i + 2 + 1) = (v, i - 1)
      congr 1
      have hthree : (3 : ZMod 4) = -1 := by decide
      ring_nf
      rw [hthree]
    exact h (M.edge d)

theorem componentSideToggle_mem_iff_vertex
    (M : Map4 n) (s t d : Dart n)
    (hd : d ∈ pathOf M s)
    (hdisj : Disjoint (componentOf M s) (componentOf M t)) :
    rotateBack (M.edge d) ∈ componentOf M t ↔
      (pathPerm M d).1 ∈ componentVertices (componentOf M t) := by
    let A := componentOf M s
    let B := componentOf M t
    have hpa : pathPerm M d ∈ A := by
      apply Finset.mem_union_left
      exact (mem_pathOf M).mpr ((mem_pathOf M).mp hd).apply_right
    rw [← rotate_pathPerm_eq_sidePort]
    constructor
    · intro hq
      change (rotate (pathPerm M d)).1 ∈ B.image Prod.fst
      exact Finset.mem_image_of_mem _ hq
    · intro hv
      obtain ⟨x, hx, hxv⟩ := (mem_componentVertices (C := B)).mp hv
      exact rotate_mem_of_disjoint_opposite_closed A B
        (by intro y hy; exact componentOf_opposite_closed M hy)
        (by intro y hy; exact componentOf_opposite_closed M hy)
        hdisj hpa hx hxv.symm

/-- The side-toggle at a dart is exactly the indicator that the next
crossing belongs to the other component. -/
theorem componentSideToggle_eq_vertex_indicator
    (M : Map4 n) (s t d : Dart n)
    (hd : d ∈ pathOf M s)
    (hdisj : Disjoint (componentOf M s) (componentOf M t)) :
    componentChain M t (edgeIndex M (rotateBack (M.edge d))) =
      if (pathPerm M d).1 ∈ componentVertices (componentOf M t) then 1 else 0 := by
  rw [componentChain_apply]
  exact if_congr
    (componentSideToggle_mem_iff_vertex M s t d hd hdisj) rfl rfl

/-- A strand component is a mod-two cycle in the primal cellular complex. -/
theorem boundary1_componentChain (M : Map4 n) (d : Dart n) :
    boundary1 M (componentChain M d) = 0 := by
  funext v
  rw [boundary1_apply]
  let f : ZMod 4 → ZMod 2 :=
    fun i => componentChain M d (edgeIndex M (v, i))
  have hf (i : ZMod 4) : f (i + 2) = f i := by
    have hmem : (v, i + 2) ∈ componentOf M d ↔ (v, i) ∈ componentOf M d := by
      constructor
      · intro hi
        have := componentOf_opposite_closed M hi
        have hOpp : opposite (v, i + 2) = (v, i) := by
          have hh := opposite_involutive (v, i)
          simpa [opposite] using hh
        simpa only [hOpp] using this
      · intro hi
        have := componentOf_opposite_closed M hi
        simpa [opposite] using this
    simp [f, componentChain_apply, hmem]
  change ∑ i : ZMod 4, f i = 0
  exact sum_zmod4_eq_zero hf

/-- In a planar map, the component cycle bounds a mod-two face chain. -/
theorem componentChain_is_boundary (M : Map4 n) (d : Dart n)
    (hp : IsPlanar M) :
    ∃ c : C2 M, boundary2 M c = componentChain M d := by
  have hk : componentChain M d ∈ LinearMap.ker (boundary1 M) := by
    rw [LinearMap.mem_ker]
    exact boundary1_componentChain M d
  rw [← range_boundary2_eq_ker_boundary1 M hp] at hk
  exact LinearMap.mem_range.mp hk

theorem boundary2_sideToggle (M : Map4 n) (c : C2 M) (d : Dart n) :
    boundary2 M c (edgeIndex M (rotateBack (M.edge d))) =
      c (faceIndex M (rotate (pathPerm M d))) +
        c (faceIndex M (rotate d)) := by
  rw [boundary2_apply]
  have hrot := rotate_pathPerm_eq_sidePort M d
  have hr : rotate (rotateBack (M.edge d)) = M.edge d := by
    rcases M.edge d with ⟨v, i⟩
    change (v, i - 1 + 1) = (v, i)
    congr 1
    ring
  rw [← faceIndex_rotate M (rotateBack (M.edge d)), hr,
    ← faceIndex_rotate M d, ← hrot]

/-- Every closed strand walk has even total side-change against a planar
component boundary. -/
theorem componentSideToggle_sum_eq_zero (M : Map4 n) (s t : Dart n)
    (hp : IsPlanar M) :
    ((Neuna.CombinatorialMaps.Traversal.cycle (pathPerm M) s).map fun d =>
      componentChain M t (edgeIndex M (rotateBack (M.edge d)))).sum = 0 := by
  obtain ⟨c, hc⟩ := componentChain_is_boundary M t hp
  have hpoint (d : Dart n) :
      componentChain M t (edgeIndex M (rotateBack (M.edge d))) =
        c (faceIndex M (rotate (pathPerm M d))) +
          c (faceIndex M (rotate d)) := by
    rw [← congrFun hc (edgeIndex M (rotateBack (M.edge d))),
      boundary2_sideToggle]
  have hsum :=
    Neuna.CombinatorialMaps.Traversal.sum_cycle_successor_add
      (pathPerm M) (fun d => c (faceIndex M (rotate d))) s
  have hfun := funext hpoint
  rw [hfun]
  exact hsum

/-- Every vertex in an unoriented component appears in its chosen directed
traversal. -/
private theorem component_vertex_has_path_dart (M : Map4 n) (s : Dart n)
    {v : Fin n} (hv : v ∈ componentVertices (componentOf M s)) :
    ∃ a ∈ pathOf M s, a.1 = v := by
  obtain ⟨x, hx, hxv⟩ := (mem_componentVertices (C := componentOf M s)).mp hv
  rcases Finset.mem_union.mp hx with hx | hx
  · exact ⟨x, hx, hxv⟩
  · have hxrev : x ∈ reversePath M (pathOf M s) := by
      rw [reversePath_pathOf]
      exact hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxrev
    have hpy : pathPerm M y ∈ pathOf M s :=
      (mem_pathOf M).mpr ((mem_pathOf M).mp hy).apply_right
    exact ⟨pathPerm M y, hpy, by simp [pathPerm_apply, pathNext, opposite, hxv]⟩

/-- A directed strand cycle never contains both directions of one edge. -/
private theorem opposite_not_mem_pathOf (M : Map4 n) {s x : Dart n}
    (hx : x ∈ pathOf M s) : opposite x ∉ pathOf M s := by
  intro ho
  have hxo : (pathPerm M).SameCycle x (opposite x) :=
    ((mem_pathOf M).mp hx).symm.trans ((mem_pathOf M).mp ho)
  have hstep : (pathPerm M).SameCycle (M.edge x) (opposite x) := by
    have hh := (Equiv.Perm.SameCycle.refl (pathPerm M) (M.edge x)).apply_right
    rw [pathPerm_apply, pathNext] at hh
    rw [M.edge_involutive] at hh
    exact hh
  have hxe : (pathPerm M).SameCycle x (M.edge x) := hxo.trans hstep.symm
  exact not_sameCycle_edge M x hxe

/-- Two different darts of one component at a vertex occupy all four ports. -/
private theorem all_ports_mem_of_two
    (A : Finset (Dart n)) (hA : ∀ x ∈ A, opposite x ∈ A)
    {a b : Dart n} (ha : a ∈ A) (hb : b ∈ A)
    (hv : a.1 = b.1) (hne : a ≠ b) (hnotopp : b ≠ opposite a) :
    ∀ x, x.1 = a.1 → x ∈ A := by
  rcases a with ⟨v, i⟩
  rcases b with ⟨w, j⟩
  dsimp at hv
  subst w
  have hij : i ≠ j := by
    intro h
    apply hne
    cases h
    rfl
  have hfour : ∀ i j k : ZMod 4, i ≠ j →
      j ≠ i + 2 →
      k = i ∨ k = i + 2 ∨ k = j ∨ k = j + 2 := by decide
  have hAi : (v, i + 2) ∈ A := hA (v, i) ha
  have hAj : (v, j + 2) ∈ A := hA (v, j) hb
  have hnotopp' : j ≠ i + 2 := by
    intro h
    apply hnotopp
    cases h
    rfl
  intro x hxv
  rcases x with ⟨u, k⟩
  dsimp at hxv
  subst u
  rcases hfour i j k hij hnotopp' with h | h | h | h
  · rw [h]
    exact ha
  · rw [h]
    exact hAi
  · rw [h]
    exact hb
  · rw [h]
    exact hAj

/-- Darts whose side toggles against the second component correspond
bijectively to common vertices. -/
def componentSideToggleDarts (M : Map4 n) (s t : Dart n) :
    Finset (Dart n) :=
  (pathOf M s).filter
    (fun d => rotateBack (M.edge d) ∈ componentOf M t)

theorem componentSideToggleDarts_image (M : Map4 n) (s t : Dart n)
    (hdisj : Disjoint (componentOf M s) (componentOf M t)) :
    (componentSideToggleDarts M s t).image (fun d => (pathPerm M d).1) =
      componentIntersection (componentOf M s) (componentOf M t) := by
  let A := componentOf M s
  let B := componentOf M t
  let T := componentSideToggleDarts M s t
  ext v
  constructor
  · intro hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    have hdt := Finset.mem_filter.mp hd
    have hpa : pathPerm M d ∈ A := by
      apply Finset.mem_union_left
      exact (mem_pathOf M).mpr ((mem_pathOf M).mp hdt.1).apply_right
    have hvA : (pathPerm M d).1 ∈ componentVertices A :=
      Finset.mem_image_of_mem _ hpa
    have hvB : (pathPerm M d).1 ∈ componentVertices B :=
      (componentSideToggle_mem_iff_vertex M s t d hdt.1 hdisj).mp hdt.2
    exact Finset.mem_inter.mpr ⟨hvA, hvB⟩
  · intro hv
    have hvA : v ∈ componentVertices A := (Finset.mem_inter.mp hv).1
    have hvB : v ∈ componentVertices B := (Finset.mem_inter.mp hv).2
    obtain ⟨a, ha, hav⟩ := component_vertex_has_path_dart M s hvA
    let d := (pathPerm M).symm a
    have hpred : (pathPerm M).SameCycle a d := by
      apply Equiv.Perm.SameCycle.of_inv
      exact (Equiv.Perm.SameCycle.refl (pathPerm M).symm a).apply_right
    have hd : d ∈ pathOf M s :=
      (mem_pathOf M).mpr (((mem_pathOf M).mp ha).trans hpred)
    have hpd : pathPerm M d = a := Equiv.apply_symm_apply _ _
    have htoggle : rotateBack (M.edge d) ∈ B := by
      exact (componentSideToggle_mem_iff_vertex M s t d hd hdisj).mpr
        (by simpa [hpd, hav] using hvB)
    have hmem : d ∈ T := Finset.mem_filter.mpr ⟨hd, htoggle⟩
    apply Finset.mem_image.mpr
    exact ⟨d, hmem, by simp [hpd, hav]⟩

theorem componentSideToggleDarts_injective (M : Map4 n) (s t : Dart n)
    (hdisj : Disjoint (componentOf M s) (componentOf M t)) :
    Set.InjOn (fun d => (pathPerm M d).1) (componentSideToggleDarts M s t) := by
  intro d hd e he hde
  let A := componentOf M s
  let B := componentOf M t
  have hd' := Finset.mem_filter.mp hd
  have he' := Finset.mem_filter.mp he
  have hpaPath : pathPerm M d ∈ pathOf M s :=
    (mem_pathOf M).mpr ((mem_pathOf M).mp hd'.1).apply_right
  have hpePath : pathPerm M e ∈ pathOf M s :=
    (mem_pathOf M).mpr ((mem_pathOf M).mp he'.1).apply_right
  have hpa : pathPerm M d ∈ A := Finset.mem_union_left _ hpaPath
  have hpe : pathPerm M e ∈ A := Finset.mem_union_left _ hpePath
  by_contra hne
  have hde' : pathPerm M d ≠ pathPerm M e := by
    intro h
    exact hne ((pathPerm M).injective h)
  have hnotopp : pathPerm M e ≠ opposite (pathPerm M d) := by
    intro h
    exact opposite_not_mem_pathOf M hpaPath (h ▸ hpePath)
  have hAll := all_ports_mem_of_two A
    (by intro x hx; exact componentOf_opposite_closed M hx)
    hpa hpe hde hde' hnotopp
  have hqA : rotate (pathPerm M d) ∈ A :=
    hAll (rotate (pathPerm M d)) (by simp [rotate])
  have hqB : rotate (pathPerm M d) ∈ B := by
    have h := hd'.2
    rw [← rotate_pathPerm_eq_sidePort] at h
    exact h
  exact (Finset.disjoint_left.mp hdisj) hqA hqB

theorem componentSideToggleDarts_card (M : Map4 n) (s t : Dart n)
    (hdisj : Disjoint (componentOf M s) (componentOf M t)) :
    (componentSideToggleDarts M s t).card =
      (componentIntersection (componentOf M s) (componentOf M t)).card := by
  rw [← componentSideToggleDarts_image M s t hdisj]
  exact (Finset.card_image_iff.mpr
    (componentSideToggleDarts_injective M s t hdisj)).symm

/-- Distinct planar strand components share an even number of crossings. -/
theorem componentIntersection_even (M : Map4 n) (s t : Dart n)
    (hp : IsPlanar M)
    (hdisj : Disjoint (componentOf M s) (componentOf M t)) :
    Even (componentIntersection (componentOf M s) (componentOf M t)).card := by
  let cycle := Neuna.CombinatorialMaps.Traversal.cycle (pathPerm M) s
  let T := componentSideToggleDarts M s t
  let p : Dart n → Prop := fun d => rotateBack (M.edge d) ∈ componentOf M t
  have hcycleSet : cycle.toFinset = pathOf M s := by
    ext d
    simp [cycle, Neuna.CombinatorialMaps.Traversal.mem_cycle, mem_pathOf]
  have hsumIndicators :
      (cycle.map fun d =>
        componentChain M t (edgeIndex M (rotateBack (M.edge d)))).sum =
        ∑ d ∈ pathOf M s, if (pathPerm M d).1 ∈
          componentVertices (componentOf M t) then (1 : ZMod 2) else 0 := by
    rw [← List.sum_toFinset
      (fun d => componentChain M t (edgeIndex M (rotateBack (M.edge d))))
      (Neuna.CombinatorialMaps.Traversal.nodup_cycle (pathPerm M) s), hcycleSet]
    apply Finset.sum_congr rfl
    intro d hd
    exact componentSideToggle_eq_vertex_indicator M s t d hd hdisj
  have hzero := componentSideToggle_sum_eq_zero M s t hp
  rw [hsumIndicators] at hzero
  have hfiltered :
      (∑ d ∈ pathOf M s, if p d then (1 : ZMod 2) else 0) = 0 := by
    calc
      _ = ∑ d ∈ pathOf M s, if (pathPerm M d).1 ∈
          componentVertices (componentOf M t) then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        exact if_congr
          (componentSideToggle_mem_iff_vertex M s t d hd hdisj) rfl rfl
      _ = 0 := hzero
  rw [← Finset.sum_filter] at hfiltered
  have hcard : (T.card : ZMod 2) = 0 := by
    simpa [T, componentSideToggleDarts, p] using hfiltered
  have hdiv : 2 ∣ T.card :=
    (ZMod.natCast_eq_zero_iff T.card 2).mp hcard
  have hEvenT : Even T.card := even_iff_two_dvd.mpr hdiv
  rw [← componentSideToggleDarts_card M s t hdisj]
  exact hEvenT

end Neuna.CombinatorialMaps.Homology
