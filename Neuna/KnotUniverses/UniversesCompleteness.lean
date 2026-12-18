module

public import Neuna.KnotUniverses.UniversesSoundness
public import Neuna.CombinatorialMaps.Alternating

/-!
# Completeness of universe growth

Choose a vertex whose deletion leaves a connected graph by growing a
connected set one vertex at a time. Resolve at that vertex, keeping all
edges within the retained set. The Euler bound forces the two-edge
insertion to have been cofacial.
-/

@[expose] public section

namespace Neuna.KnotUniverses.UniverseGrowth

open Equiv Neuna.CombinatorialMaps
variable {n : ℕ}

/-- Connectivity inside a vertex set, tested by labels constant on internal edges. -/
def Joined (M : Map4 n) (S : Finset (Fin n)) : Prop :=
  ∀ P : Fin n → Prop, (∀ d, d.1 ∈ S → (M.edge d).1 ∈ S → (P d.1 ↔ P (M.edge d).1)) →
    ∀ a ∈ S, ∀ b ∈ S, P a ↔ P b

private theorem crossing {M : Map4 n} (hc : Connected M) (S : Finset (Fin n))
    (ha : S.Nonempty) (hb : S ≠ Finset.univ) :
    ∃ d : Dart n, d.1 ∈ S ∧ (M.edge d).1 ∉ S := by
  by_contra! h
  have aux (d e : Dart n) : d.1 ∈ S ↔ e.1 ∈ S := by
    induction hc d e with
    | rel x y r =>
      rcases r with rfl | rfl
      · exact ⟨h x, fun hx => M.edge_involutive x ▸ h (M.edge x) hx⟩
      · rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  obtain ⟨v, hv⟩ := ha
  exact hb (Finset.eq_univ_of_forall fun w => (aux (v, 0) (w, 0)).mp hv)

theorem joined_size {M : Map4 n} (hc : Connected M) (k : ℕ) (hk : k < n) :
    ∃ S : Finset (Fin n), S.card = k + 1 ∧ Joined M S := by
  induction k with
  | zero =>
    refine ⟨{⟨0, hk⟩}, by simp, ?_⟩
    simp [Joined]
  | succ k ih =>
    obtain ⟨S, hs, hj⟩ := ih (by omega)
    have hne : S ≠ Finset.univ := by
      intro e
      rw [e, Finset.card_univ, Fintype.card_fin] at hs
      omega
    obtain ⟨d, hd, ho⟩ := crossing hc S (Finset.card_pos.mp (by omega)) hne
    refine ⟨insert (M.edge d).1 S, by rw [Finset.card_insert_of_notMem ho, hs], ?_⟩
    intro P h
    have aux (a : Fin n) (ha : a ∈ insert (M.edge d).1 S) : P d.1 ↔ P a := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact h d (Finset.mem_insert_of_mem hd) (Finset.mem_insert_self _ _)
      · exact hj P (fun x hx hy => h x (Finset.mem_insert_of_mem hx)
          (Finset.mem_insert_of_mem hy)) _ hd _ ha
    exact fun a ha b hb => (aux a ha).symm.trans (aux b hb)

theorem removable {M : Map4 (n + 1)} (hc : Connected M) (hn : 0 < n) :
    ∃ v, Joined M ({v}ᶜ) := by
  obtain ⟨S, hS, hj⟩ := joined_size hc (n - 1) (by omega)
  have h : Sᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
  exact ⟨v, by rw [← hv, compl_compl]; exact hj⟩

theorem no_opposite {M : Map4 n} (hp : IsPlanar M) (d : Dart n) :
    M.edge d ≠ opposite d := by
  obtain ⟨a, ha⟩ := alternating_assignment_exists M hp
  intro h
  have he := ha d
  rw [pathNext, h, opposite_involutive] at he
  exact (show ∀ i : ZMod 2, i ≠ i + 1 by decide) _ he

/-- An isomorphism carries the face permutation to the face permutation. -/
theorem iso_faces {M N : Map4 n} (i : Iso M N) : faceCount M = faceCount N := by
  have step (d : Dart n) : i.f (facePerm M d) = facePerm N (i.f d) := by
    rw [facePerm_apply, faceNext, i.f_rot, i.f_edge]; rfl
  have orbit (d e : Dart n) :
      (facePerm M).SameCycle d e ↔ (facePerm N).SameCycle (i.f d) (i.f e) := by
    have pow (k : ℕ) : i.f ((facePerm M ^ k) d) = (facePerm N ^ k) (i.f d) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, step, ih]
    constructor
    · intro h
      obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
      rw [pow]
      exact (Perm.SameCycle.refl _ _).pow_right
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [← pow, i.f.injective.eq_iff] at hk
      subst e
      exact (Perm.SameCycle.refl _ _).pow_right
  have he (d : Dart n) : (faceOf M d).map i.f.toEmbedding = faceOf N (i.f d) := by
    ext x
    obtain ⟨e, rfl⟩ := i.f.surjective x
    simp [faceOf, ← orbit]
  have hall : (faces M).image (Finset.map i.f.toEmbedding) = faces N := by
    ext s
    simp only [faces, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨_, (he d).symm⟩
    · rintro ⟨d, rfl⟩
      obtain ⟨e, rfl⟩ := i.f.surjective d
      exact ⟨_, ⟨e, rfl⟩, he e⟩
  rw [faceCount, faceCount, ← hall, Finset.card_image_of_injective _ (Finset.map_injective _)]

private theorem flip {m : ℕ} {M : Map4 m} {a b : Dart m} (h : M.edge a = b) :
    M.edge b = a := by rw [← h, M.edge_involutive]

/-- A loop in a planar map occupies consecutive ports. -/
theorem loop_adjacent {M : Map4 n} (hp : IsPlanar M) {v : Fin n} {j k : ZMod 4}
    (he : M.edge (v, j) = (v, k)) : k = j + 1 ∨ j = k + 1 := by
  have cases4 : ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ a = b + 1 := by decide
  rcases cases4 j k with rfl | h | rfl | h
  · exact (M.edge_no_fixed _ he).elim
  · exact .inl h
  · exact (no_opposite hp _ he).elim
  · exact .inr h

/-- Relabel the selected vertex last and rotate the port frame so a
chosen loop (if present) uses ports 2 and 3. -/
private theorem normalize (M : Map4 (n + 1)) (hp : IsPlanar M) (v : Fin (n + 1)) :
    ∃ T : Map4 (n + 1), ∃ i : Iso T M,
      (∀ d, (i.f d).1 = swap (Fin.last n) v d.1) ∧
      (T.edge (new 2) = new 3 ∨ ∀ j k, T.edge (new j) ≠ new k) := by
  have pick : ∃ a : ZMod 4, M.edge (v, a) = (v, a + 1) ∨
      ∀ j k, M.edge (v, j) ≠ (v, k) := by
    by_cases h : ∃ a : ZMod 4, M.edge (v, a) = (v, a + 1)
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, .inl ha⟩
    refine ⟨0, .inr ?_⟩
    intro j k he
    rcases loop_adjacent hp he with e | e
    · exact h ⟨j, by rw [he, e]⟩
    · exact h ⟨k, by rw [flip he, e]⟩
  obtain ⟨a, ha⟩ := pick
  let e := Equiv.prodCongr (swap (Fin.last n) v) (Equiv.addRight (a - 2))
  let f (d : Dart (n + 1)) := e.symm (M.edge (e d))
  have hi : Function.Involutive f := by
    intro d
    simp [f, M.edge_involutive (e d)]
  have hn (d) : f d ≠ d := by
    intro he
    apply M.edge_no_fixed (e d)
    simpa [f] using congrArg e he
  let T := Map4.ofPairing f hi hn
  have edge (d) : e (T.edge d) = M.edge (e d) := e.apply_symm_apply _
  have rot (d) : e (rotate d) = rotate (e d) := by
    refine Prod.ext rfl ?_
    change d.2 + 1 + (a - 2) = d.2 + (a - 2) + 1
    abel
  refine ⟨T, ⟨e, rot, edge⟩, fun _ => rfl, ?_⟩
  have en (k) : e (new k) = (v, k+(a - 2)) := by simp [e, new]
  rcases ha with ha | ha
  · left
    apply e.injective
    rw [edge, en, en, add_sub_cancel, ha]
    congr 1
    ring
  · right
    intro j k he
    have hh := edge (new j)
    rw [he, en, en] at hh
    exact ha _ _ hh.symm

private theorem old_or_pair {T : Map4 (n + 1)} (hl : T.edge (new 2) = new 3) :
    T.edge (new 0) = new 1 ∨
      ∃ a b, T.edge (new 0) = old a ∧ T.edge (new 1) = old b := by
  have aux (j : ZMod 4) (hj : j = 0 ∨ j = 1) (k : ZMod 4)
      (h : T.edge (new j) = new k) : T.edge (new 0) = new 1 := by
    have hne : j ≠ k := by rintro rfl; exact T.edge_no_fixed _ h
    have h3 : k ≠ 3 := by
      rintro rfl
      have e := T.edge.injective (h.trans hl.symm)
      rcases hj with rfl | rfl <;> simp +decide at e
    have h2 : k ≠ 2 := by
      rintro rfl
      have e := T.edge.injective (h.trans (flip hl).symm)
      rcases hj with rfl | rfl <;> simp +decide at e
    rcases port_cases k with rfl | rfl | rfl | rfl
    · rcases hj with rfl | rfl
      · contradiction
      · exact flip h
    · rcases hj with rfl | rfl
      · exact h
      · contradiction
    · contradiction
    · contradiction
  rcases dart_cases (T.edge (new 0)) with ⟨a, ha⟩ | ⟨k, hk⟩
  · rcases dart_cases (T.edge (new 1)) with ⟨b, hb⟩ | ⟨k, hk⟩
    · exact .inr ⟨a, b, ha, hb⟩
    · exact .inl (aux 1 (.inr rfl) k hk)
  · exact .inl (aux 0 (.inl rfl) k hk)

private theorem seed (M : Map4 1) (hp : IsPlanar M) : Nonempty (Iso figureEight M) := by
  obtain ⟨T, i, _, hs⟩ := normalize (n := 0) M hp 0
  have allNew (d : Dart 1) : ∃ k, d = new k :=
    ⟨d.2, Prod.ext (Subsingleton.elim _ _) rfl⟩
  have hl : T.edge (new 2) = new 3 := by
    rcases hs with h | h
    · exact h
    obtain ⟨k, hk⟩ := allNew (T.edge (new 0))
    exact (h _ k hk).elim
  have h0 : T.edge (new 0) = new 1 := by
    rcases old_or_pair hl with h | ⟨a, _⟩
    · exact h
    · exact Fin.elim0 a.1
  refine ⟨Iso.trans (M := figureEight) ⟨rotatePerm 1, fun _ => rfl, ?_⟩ i⟩
  intro d
  obtain ⟨k, rfl⟩ := allNew d
  rcases port_cases k with rfl | rfl | rfl | rfl
  · exact (flip h0).symm
  · exact hl.symm
  · exact (flip hl).symm
  · exact h0.symm

private theorem not_isolated {T M : Map4 (n + 1)} (hn : 0 < n) (hc : Connected M)
    (i : Iso T M) (hl : T.edge (new 2) = new 3) (h0 : T.edge (new 0) = new 1) : False := by
  let P := fun d => (i.f.symm d).1 = Fin.last n
  have closed (d : Dart (n + 1)) (hd : d.1 = Fin.last n) :
      (T.edge d).1 = Fin.last n := by
    have eq : d = new d.2 := Prod.ext hd rfl
    rw [eq]
    rcases port_cases d.2 with h | h | h | h <;> rw [h] <;>
      simp only [hl, h0, flip hl, flip h0] <;> rfl
  have aux (a b : Dart (n + 1)) : P a ↔ P b := by
    induction hc a b with
    | rel x y r =>
      change (i.symm.f x).1 = _ ↔ (i.symm.f y).1 = _
      rcases r with rfl | rfl
      · rw [i.symm.f_edge]
        exact ⟨closed _, fun h => by simpa only [T.edge_involutive _] using closed _ h⟩
      · rw [i.symm.f_rot]; rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  have h := aux (i.f (new 0)) (i.f (old (⟨0, hn⟩, 0)))
  simp [P, new, old, Fin.ext_iff] at h
  omega

/-- Smooth the last vertex across the pairs 0–1 and 2–3. An internal
loop is allowed only when its two ports are already paired this way. -/
def Seam (T : Map4 (n + 1)) (a b : Dart n) : Prop :=
  T.edge (old a) = old b ∨ ∃ k, T.edge (old a) = new k ∧ T.edge (old b) = new (1 - k)

theorem resolve (T : Map4 (n + 1))
    (hl : ∀ j k, T.edge (new j) = new k → k = 1 - j) :
    ∃ R : Map4 n, ∀ a b, R.edge a = b ↔ Seam T a b := by
  have total (a : Dart n) : ∃ b, Seam T a b := by
    rcases dart_cases (T.edge (old a)) with ⟨b, hb⟩ | ⟨j, hj⟩
    · exact ⟨b, .inl hb⟩
    rcases dart_cases (T.edge (new (1 - j))) with ⟨b, hb⟩ | ⟨k, hk⟩
    · exact ⟨b, .inr ⟨j, hj, flip hb⟩⟩
    have h := hl _ _ hk
    rw [sub_sub_cancel] at h
    subst k
    exact (old_ne_new a _ (T.edge.injective (hj.trans hk.symm))).elim
  have unique {a b c : Dart n} (h : Seam T a b) (g : Seam T a c) : b = c := by
    rcases h with h | ⟨j, h, hb⟩ <;> rcases g with g | ⟨k, g, hc⟩
    · exact (old_inj _ _).mp (h.symm.trans g)
    · exact (old_ne_new _ _ (h.symm.trans g)).elim
    · exact (old_ne_new _ _ (g.symm.trans h)).elim
    · have e := (new_inj _ _).mp (h.symm.trans g)
      subst k
      exact (old_inj _ _).mp (T.edge.injective (hb.trans hc.symm))
  choose f hf using total
  have hi : Function.Involutive f := by
    intro a
    apply unique (hf _)
    rcases hf a with h | ⟨j, h, g⟩
    · exact .inl (flip h)
    · exact .inr ⟨_, g, by rw [sub_sub_cancel, h]⟩
  have hn (a) : f a ≠ a := by
    intro he
    have h := hf a
    rw [he] at h
    rcases h with h | ⟨j, h, g⟩
    · exact T.edge_no_fixed _ h
    · exact (show ∀ i : ZMod 4, i ≠ 1 - i by decide) j ((new_inj _ _).mp (h.symm.trans g))
  exact ⟨Map4.ofPairing f hi hn, fun a b =>
    ⟨fun he => (show f a = b from he) ▸ hf a, unique (hf _)⟩⟩

private theorem resolved_connected {T M : Map4 (n + 1)} {v : Fin (n + 1)}
    (i : Iso T M) (hi : ∀ d, (i.f d).1 = swap (Fin.last n) v d.1)
    (hj : Joined M ({v}ᶜ)) (R : Map4 n)
    (keep : ∀ a b, T.edge (old a) = old b → R.edge a = b) : Connected R := by
  intro a b
  let P (w : Fin (n + 1)) := ∃ d : Dart n, (i.f (old d)).1 = w ∧ sameGraphComponent R a d
  have repr (d : Dart (n + 1)) (hd : d.1 ∈ ({v}ᶜ : Finset _)) : ∃ x, d = i.f (old x) := by
    obtain ⟨x, rfl⟩ := i.f.surjective d
    rcases dart_cases x with ⟨x, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨x, rfl⟩
    · simp [hi, new] at hd
  have eq (d : Dart n) : P (i.f (old d)).1 ↔ sameGraphComponent R a d := by
    constructor
    · rintro ⟨e, he, h⟩
      rw [hi, hi, (swap _ _).injective.eq_iff] at he
      have hv : e.1 = d.1 := Fin.castSucc_injective _ he
      have hh := reach_vertex R e d.2
      rw [hv] at hh
      exact h.join hh
    · exact fun h => ⟨d, rfl, h⟩
  have step (d : Dart (n + 1)) (hd : d.1 ∈ ({v}ᶜ : Finset _))
      (he : (M.edge d).1 ∈ ({v}ᶜ : Finset _)) : P d.1 ↔ P (M.edge d).1 := by
    obtain ⟨x, rfl⟩ := repr d hd
    obtain ⟨y, hy⟩ := repr _ he
    rw [hy, eq, eq]
    rw [← i.f_edge, i.f.injective.eq_iff] at hy
    rw [← keep _ _ hy]
    exact ⟨fun h => h.cross, fun h => by
      have hh := h.cross
      rwa [R.edge_involutive] at hh⟩
  have mem (d : Dart n) : (i.f (old d)).1 ∈ ({v}ᶜ : Finset _) := by
    rw [hi, Finset.mem_compl, Finset.mem_singleton]
    intro h
    have he := (swap (Fin.last n) v).injective (h.trans (swap_apply_left _ _).symm)
    exact Fin.castSucc_ne_last d.1 he
  exact (eq b).mp ((hj P step _ (mem a) _ (mem b)).mp ((eq a).mpr (.refl _)))

/-- Candidate last step, before the Euler bound certifies the face condition. -/
inductive Step (A : Map4 n) : Map4 (n + 1) → Prop
  | mono (p) : Step A (monogon A p)
  | cof (p q) (hpq : p ≠ q) (he : A.edge p ≠ q) : Step A (cofacial A p q hpq he)

private theorem extend_iso {A R : Map4 n} {C T : Map4 (n + 1)} (j : Iso A R)
    (fresh : ∀ k, padPerm j.f (C.edge (new k)) = T.edge (new k))
    (keep : ∀ x y, T.edge (old (j.f x)) = old (j.f y) → C.edge (old x) = old y) :
    ∃ i : Iso C T, ∀ k, i.f (new k) = new k := by
  refine ⟨⟨padPerm j.f, ?_, ?_⟩, padPerm_new _⟩
  · intro d
    rcases dart_cases d with ⟨a, rfl⟩ | ⟨k, rfl⟩ <;> simp [j.f_rot]
  · intro d
    rcases dart_cases d with ⟨a, rfl⟩ | ⟨k, rfl⟩
    · rw [padPerm_old]
      rcases dart_cases (T.edge (old (j.f a))) with ⟨b, hb⟩ | ⟨k, hk⟩
      · obtain ⟨y, rfl⟩ := j.f.surjective b
        rw [keep _ _ hb, padPerm_old, hb]
      · have he : C.edge (new k) = old a := by
          apply (padPerm j.f).injective
          rw [fresh, padPerm_old, flip hk]
        rw [flip he, padPerm_new, hk]
    · rw [fresh, padPerm_new]

private theorem reconstruct_loop {T : Map4 (n + 1)} {R A : Map4 n}
    (hr : ∀ a b, R.edge a = b ↔ Seam T a b) (j : Iso A R)
    (hl : T.edge (new 2) = new 3) {a b : Dart n}
    (ha : T.edge (new 0) = old a) (hb : T.edge (new 1) = old b) :
    ∃ p, ∃ i : Iso (monogon A p) T, ∀ k, i.f (new k) = new k := by
  have keep (x y : Dart n) (h : T.edge (old (j.f x)) = old (j.f y)) :
      A.edge x = y := by
    apply j.f.injective
    rw [j.f_edge]
    exact (hr _ _).mpr (.inl h)
  have avoid {x y z : Dart n} {k : ZMod 4}
      (h : T.edge (old (j.f x)) = old (j.f y)) (he : T.edge (new k) = old (j.f z)) :
      x ≠ z := by
    rintro rfl
    exact old_ne_new _ _ (h.symm.trans (flip he))
  obtain ⟨p, rfl⟩ := j.f.surjective a
  have he : j.f (A.edge p) = b := by
    rw [j.f_edge]
    exact (hr _ _).mpr (.inr ⟨0, flip ha, by rw [sub_zero]; exact flip hb⟩)
  rw [← he] at hb
  refine ⟨p, ?_⟩
  apply extend_iso j
  · intro k
    rcases port_cases k with rfl | rfl | rfl | rfl <;>
      simp +decide [monogon, Map4.ofPairing, ha, hb, hl, flip hl]
  · intro x y h
    simp [monogon, Map4.ofPairing, avoid h ha, avoid h hb, keep x y h]

private theorem reconstruct {T : Map4 (n + 1)} {R A : Map4 n}
    (hr : ∀ a b, R.edge a = b ↔ Seam T a b) (j : Iso A R)
    (shape : (T.edge (new 2) = new 3 ∧
      ∃ a b, T.edge (new 0) = old a ∧ T.edge (new 1) = old b) ∨
      ∀ k l, T.edge (new k) ≠ new l) :
    ∃ C, Step A C ∧ Nonempty (Iso C T) := by
  have keep (x y : Dart n) (h : T.edge (old (j.f x)) = old (j.f y)) :
      A.edge x = y := by
    apply j.f.injective
    rw [j.f_edge]
    exact (hr _ _).mpr (.inl h)
  have avoid {x y z : Dart n} {k : ZMod 4}
      (h : T.edge (old (j.f x)) = old (j.f y)) (he : T.edge (new k) = old (j.f z)) :
      x ≠ z := by
    rintro rfl
    exact old_ne_new _ _ (h.symm.trans (flip he))
  rcases shape with ⟨hl, a, b, ha, hb⟩ | hall
  · obtain ⟨p, i, _⟩ := reconstruct_loop hr j hl ha hb
    exact ⟨_, .mono p, ⟨i⟩⟩
  · have ext (k : ZMod 4) : ∃ x, T.edge (new k) = old (j.f x) := by
      rcases dart_cases (T.edge (new k)) with ⟨d, hd⟩ | ⟨l, hl⟩
      · obtain ⟨x, rfl⟩ := j.f.surjective d
        exact ⟨x, hd⟩
      · exact (hall k l hl).elim
    obtain ⟨p, hp⟩ := ext 1
    obtain ⟨q, hq⟩ := ext 3
    have hpq : p ≠ q := by
      rintro rfl
      have h := T.edge.injective (hp.trans hq.symm)
      simp +decide at h
    have h0 : T.edge (new 0) = old (j.f (A.edge p)) := by
      obtain ⟨a, ha⟩ := ext 0
      have he : A.edge p = a := by
        apply j.f.injective
        rw [j.f_edge]
        exact (hr _ _).mpr (.inr ⟨1, flip hp, by rw [sub_self]; exact flip ha⟩)
      rwa [he]
    have h2 : T.edge (new 2) = old (j.f (A.edge q)) := by
      obtain ⟨b, hb⟩ := ext 2
      have he : A.edge q = b := by
        apply j.f.injective
        rw [j.f_edge]
        exact (hr _ _).mpr (.inr ⟨3, flip hq, flip hb⟩)
      rwa [he]
    have he : A.edge p ≠ q := by
      rintro rfl
      have h := T.edge.injective (h0.trans hq.symm)
      simp +decide at h
    refine ⟨_, .cof p q hpq he, ?_⟩
    suffices ∃ i : Iso (cofacial A p q hpq he) T, ∀ k, i.f (new k) = new k from
      ⟨this.choose⟩
    apply extend_iso j
    · intro k
      rcases port_cases k with rfl | rfl | rfl | rfl <;>
        simp +decide [cofacial, Map4.ofPairing, hp, hq, h0, h2]
    · intro x y h
      simp [cofacial, Map4.ofPairing, avoid h hp, avoid h hq, avoid h h0, avoid h h2,
        keep x y h]

/-- A connected reduction of a spherical map must itself be spherical.
In the two-edge case the endpoints must have shared a face, since
joining different faces would violate the Euler bound downstairs. -/
theorem Step.legal {A : Map4 n} {C : Map4 (n + 1)} (s : Step A C)
    (hn : 0 < n) (hc : Connected A) (hf : faceCount C = n + 1 + 2) :
    IsPlanar A ∧ (Grown n A → Grown (n + 1) C) := by
  have bound := eulerChar_le A
  have hg := graphComponentCount_eq_one A hn hc
  rw [eulerChar_eq, hg] at bound
  rw [isPlanar_iff_faceCount, hg]
  cases s with
  | mono p =>
    rw [faceCount_monogon] at hf
    exact ⟨by omega, fun h => .mono p h⟩
  | cof p q hpq he =>
    have h : sameFace A p q := by
      by_contra h
      have := faceCount_noncofacial A p q hpq he h
      omega
    rw [faceCount_cofacial _ _ _ _ _ h] at hf
    exact ⟨by omega, fun g => .cof p q hpq he h g⟩

private theorem loop_internal {T : Map4 (n + 1)} (hl : T.edge (new 2) = new 3)
    {a b : Dart n} (ha : T.edge (new 0) = old a) (hb : T.edge (new 1) = old b)
    (j k : ZMod 4) (h : T.edge (new j) = new k) : k = 1 - j := by
  rcases port_cases j with rfl | rfl | rfl | rfl
  · exact (old_ne_new _ _ (ha.symm.trans h)).elim
  · exact (old_ne_new _ _ (hb.symm.trans h)).elim
  · exact (new_inj _ _).mp (h.symm.trans hl)
  · exact (new_inj _ _).mp (h.symm.trans (flip hl))

/-- Delete a vertex, keeping the remaining graph connected. Any relabeling
of the smaller map can be grown back to a copy of the original. -/
theorem reduction (M : Map4 (n + 1)) (hn : 0 < n) (hc : Connected M) (hp : IsPlanar M) :
    ∃ R : Map4 n, Connected R ∧ IsPlanar R ∧
      ∀ A : Map4 n, Iso A R → Grown n A → ∃ C, Grown (n + 1) C ∧ Nonempty (Iso C M) := by
  obtain ⟨v, hj⟩ := removable hc hn
  obtain ⟨T, i, hi, hs⟩ := normalize M hp v
  have shape : (T.edge (new 2) = new 3 ∧
      ∃ a b, T.edge (new 0) = old a ∧ T.edge (new 1) = old b) ∨
      ∀ k l, T.edge (new k) ≠ new l := by
    rcases hs with hl | h
    · exact .inl ⟨hl, (old_or_pair hl).resolve_left (not_isolated hn hc i hl)⟩
    · exact .inr h
  have internal (j k : ZMod 4) (h : T.edge (new j) = new k) : k = 1 - j := by
    rcases shape with ⟨hl, a, b, ha, hb⟩ | he
    · exact loop_internal hl ha hb j k h
    · exact (he j k h).elim
  obtain ⟨R, hr⟩ := resolve T internal
  have conn := resolved_connected i hi hj R (fun a b h => (hr a b).mpr (.inl h))
  have faces (C : Map4 (n + 1)) (k : Iso C T) : faceCount C = n + 1 + 2 := by
    rw [iso_faces k, iso_faces i, (isPlanar_iff_faceCount M).mp hp,
      graphComponentCount_eq_one M (by omega) hc, mul_one]
  refine ⟨R, conn, ?_, ?_⟩
  · obtain ⟨C, s, ⟨k⟩⟩ := reconstruct hr (Iso.refl R) shape
    exact (s.legal hn conn (faces C k)).1
  · intro A j g
    obtain ⟨C, s, ⟨k⟩⟩ := reconstruct hr j shape
    exact ⟨C, (s.legal hn g.connected (faces C k)).2 g, ⟨k.trans i⟩⟩

/-- Every nonempty connected planar four-valent map is generated from
the two-loop seed up to rotation-preserving isomorphism. -/
theorem completeness : CompletenessStatement := by
  intro n
  induction n with
  | zero => intro M hn; omega
  | succ n ih =>
    intro M _ hc hp
    by_cases hn : n = 0
    · subst n
      exact ⟨figureEight, .base, seed M hp⟩
    obtain ⟨R, hr, hp', lift⟩ := reduction M (by omega) hc hp
    obtain ⟨A, g, ⟨j⟩⟩ := ih R (by omega) hr hp'
    exact lift A j g

private theorem collapse {M : Map4 (n + 1)} {R : Map4 n} {p : Dart n}
    (i : Iso (monogon R p) M) (hc : Connected M) : Connected R := by
  let proj (d : Dart (n + 1)) : Dart n :=
    Fin.lastCases (motive := fun _ => Dart n) p (fun v => (v, d.2)) d.1
  have po (a : Dart n) : proj (old a) = a := by simp [proj, old]
  have pn (k : ZMod 4) : proj (new k) = p := by simp [proj, new]
  have step (d : Dart (n + 1)) :
      sameGraphComponent R (proj d) (proj ((monogon R p).edge d)) := by
    have hp : sameGraphComponent R p (R.edge p) := sameGraphComponent.stay.cross
    rcases dart_cases d with ⟨a, rfl⟩ | ⟨k, rfl⟩
    · by_cases ha : a = p
      · subst a
        simpa [po, pn, monogon, Map4.ofPairing] using (sameGraphComponent.stay (M := R) (d := p))
      by_cases hb : a = R.edge p
      · simpa [po, pn, monogon, Map4.ofPairing, hb, R.edge_no_fixed p] using
          (show sameGraphComponent R (R.edge p) p from .symm _ _ hp)
      · simpa [po, monogon, Map4.ofPairing, ha, hb] using
          (sameGraphComponent.stay (M := R) (d := a)).cross
    · have h := sameGraphComponent.stay (M := R) (d := p)
      rcases port_cases k with rfl | rfl | rfl | rfl
      · simpa +decide [po, pn, monogon, Map4.ofPairing] using h
      · simpa +decide [po, pn, monogon, Map4.ofPairing] using hp
      · simpa +decide [pn, monogon, Map4.ofPairing] using h
      · simpa +decide [pn, monogon, Map4.ofPairing] using h
  have aux (a b : Dart (n + 1)) : sameGraphComponent R (proj (i.symm.f a)) (proj (i.symm.f b)) := by
    induction hc a b with
    | rel x y h =>
      rcases h with rfl | rfl
      · rw [i.symm.f_edge]; exact step _
      · rw [i.symm.f_rot]
        rcases dart_cases (i.symm.f x) with ⟨d, h⟩ | ⟨k, h⟩
        · rw [h, rotate_old]
          simp only [po]
          exact sameGraphComponent.stay.turn
        · rw [h, rotate_new]
          simp only [pn]
          exact .refl _
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij
  intro a b
  simpa [Iso.symm, po] using aux (i.f (old a)) (i.f (old b))

/-- Any specified loop vertex of a nontrivial universe can be removed
by a monogon reduction. The isomorphism sends the added vertex back to v. -/
theorem loop_reduction {M : Map4 (n + 1)} (hn : 0 < n) (hc : Connected M) (hp : IsPlanar M)
    {v : Fin (n + 1)} {j k : ZMod 4} (he : M.edge (v, j) = (v, k)) :
    ∃ R : Map4 n, Connected R ∧ IsPlanar R ∧
      ∃ p, ∃ i : Iso (monogon R p) M, ∀ l, (i.f (new l)).1 = v := by
  obtain ⟨T, i, hi, hs⟩ := normalize M hp v
  have atV (l : ZMod 4) : ∃ a, i.f (new a) = (v, l) := by
    obtain ⟨d, hd⟩ := i.f.surjective (v, l)
    have hv : d.1 = Fin.last n := by
      apply (swap (Fin.last n) v).injective
      rw [← hi, hd, swap_apply_left]
    exact ⟨d.2, by rwa [show new d.2 = d from Prod.ext hv.symm rfl]⟩
  have hl : T.edge (new 2) = new 3 := by
    rcases hs with h | h
    · exact h
    obtain ⟨a, ha⟩ := atV j
    obtain ⟨b, hb⟩ := atV k
    exact (h a b (i.f.injective (by rw [i.f_edge, ha, hb, he]))).elim
  obtain ⟨a, b, ha, hb⟩ := (old_or_pair hl).resolve_left (not_isolated hn hc i hl)
  obtain ⟨R, hr⟩ := resolve T (loop_internal hl ha hb)
  obtain ⟨p, u, hu⟩ := reconstruct_loop hr (Iso.refl R) hl ha hb
  have conn := collapse (u.trans i) hc
  have faces : faceCount (monogon R p) = n + 1 + 2 := by
    rw [iso_faces (u.trans i), (isPlanar_iff_faceCount M).mp hp,
      graphComponentCount_eq_one M (by omega) hc, mul_one]
  refine ⟨R, conn, ((Step.mono p).legal hn conn faces).1, p, u.trans i, ?_⟩
  intro l
  change (i.f (u.f (new l))).1 = v
  rw [hu, hi]
  simp [new]

end Neuna.KnotUniverses.UniverseGrowth
