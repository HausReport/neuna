module

public import Neuna.CombinatorialMaps.GroupTheory.Traversal

/-!
# Rebasing and transporting finite permutation cycles

Two lists of representatives that cover the same points without repetition
describe the same cycles up to order and cyclic choice of starting point.
-/

public section

namespace Neuna.CombinatorialMaps.Traversal

open Function Equiv.Perm

variable {α β : Type*} (p : Equiv.Perm α) (q : Equiv.Perm β)

/-- An injective intertwining map preserves return times, even when its
image only covers some of the target permutation's cycles. -/
theorem cycle_map {f : α → β} (hf : Injective f) (h : Semiconj f p q) (x : α) :
    (cycle p x).map f = cycle q (f x) := by
  have hp : minimalPeriod p x = minimalPeriod q (f x) := by
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro i
    change p^[i] x = x ↔ q^[i] (f x) = f x
    rw [← h.iterate_right i x, hf.eq_iff]
  rw [cycle, cycle, hp]
  generalize minimalPeriod q (f x) = k
  clear hp
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [walk_succ, walk_succ, List.map_cons, ih, h x]

variable [Finite α]

theorem cycle_iterate (x : α) (k : ℕ) :
    cycle p (p^[k] x) = (cycle p x).rotate k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ← cycle_map p p p.injective (fun _ => rfl),
      map_cycle, ih, List.rotate_rotate]

theorem isRotated_iff {x y : α} :
    List.IsRotated (cycle p x) (cycle p y) ↔ p.SameCycle x y := by
  constructor
  · intro h
    exact (mem_cycle p).mp (h.mem_iff.mpr ((mem_cycle p).mpr (.refl _ _)))
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    rw [coe_pow]
    exact ⟨i, (cycle_iterate p x i).symm⟩

theorem distinct_representatives {xs : List α} (h : (xs.flatMap (cycle p)).Nodup) :
    xs.Pairwise (fun a b => ¬p.SameCycle a b) := by
  apply (List.nodup_flatMap.mp h).2.imp
  intro a b hd hab
  exact hd ((mem_cycle p).mpr hab) ((mem_cycle p).mpr (.refl _ _))

theorem unique_rep {xs : List α} (h : (xs.flatMap (cycle p)).Nodup)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hab : p.SameCycle a b) : a = b := by
  have hs := distinct_representatives p h
  have ht : xs.Pairwise (flip (fun a b => ¬p.SameCycle a b)) :=
    hs.imp (fun h' h'' => h' h''.symm)
  by_contra hn
  have hrel := List.Pairwise.forall_of_forall_of_flip
    (R := fun a b => p.SameCycle a b → a = b) (fun _ _ _ => rfl)
    (hs.imp fun h' h'' => (h' h'').elim)
    (ht.imp fun h' h'' => (h' h'').elim) ha hb
  exact hn (hrel hab)

/-- Match representatives in the order of the first list. The output is
a permutation of the second list, with the same orbit at every index. -/
theorem match_cycles {xs ys : List α}
    (hx : (xs.flatMap (cycle p)).Nodup)
    (hp : (xs.flatMap (cycle p)).Perm (ys.flatMap (cycle p))) :
    ∃ zs, zs.Perm ys ∧ List.Forall₂ p.SameCycle xs zs := by
  classical
  have hy := hp.nodup_iff.mp hx
  have hxy : ∀ x ∈ xs, ∃ y ∈ ys, p.SameCycle x y := by
    intro x h
    have hm := hp.mem_iff.mp (List.mem_flatMap.mpr ⟨x, h, (mem_cycle p).mpr (.refl _ _)⟩)
    obtain ⟨y, hy', h'⟩ := List.mem_flatMap.mp hm
    exact ⟨y, hy', ((mem_cycle p).mp h').symm⟩
  choose! f hf he using hxy
  refine ⟨xs.map f, ?_, List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr he)⟩
  have hn : (xs.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (distinct_representatives p hx).imp_of_mem
    intro a b ha hb hne hab
    exact hne ((he a ha).trans (hab.symm ▸ (he b hb).symm))
  have hn' : ys.Nodup :=
    (distinct_representatives p hy).imp (fun h e => h (e.sameCycle _))
  apply (List.perm_ext_iff_of_nodup hn hn').mpr
  intro y
  rw [List.mem_map]
  constructor
  · rintro ⟨x, h, rfl⟩
    exact hf x h
  · intro h
    have hm := hp.mem_iff.mpr (List.mem_flatMap.mpr ⟨y, h, (mem_cycle p).mpr (.refl _ _)⟩)
    obtain ⟨x, hx', h'⟩ := List.mem_flatMap.mp hm
    exact ⟨x, hx', unique_rep p hy (hf x hx') h
      ((he x hx').symm.trans ((mem_cycle p).mp h'))⟩

/-- Reordering a finite invariant seed list only reorders its cycle
representatives, up to choosing a different point in each orbit. -/
theorem starts_match [DecidableEq α] {xs ys : List α} (hn : xs.Nodup)
    (closed : ∀ x ∈ xs, p x ∈ xs) {fuel : ℕ} (hf : xs.length ≤ fuel)
    (hperm : xs.Perm ys) :
    ∃ zs, zs.Perm (starts p fuel [] ys) ∧
      List.Forall₂ p.SameCycle (starts p fuel [] xs) zs := by
  have hclosed : ∀ y ∈ ys, p y ∈ ys := by
    intro y hy
    exact hperm.mem_iff.mp (closed y (hperm.mem_iff.mpr hy))
  have hlen : ys.length ≤ fuel := by rw [← hperm.length_eq]; exact hf
  have hx := flatten_perm p hn closed hf
  have hy := flatten_perm p (hperm.nodup_iff.mp hn) hclosed hlen
  have hflat :
      ((starts p fuel [] xs).flatMap (cycle p)).Perm
        ((starts p fuel [] ys).flatMap (cycle p)) :=
    hx.trans (hperm.trans hy.symm)
  exact match_cycles p (hx.nodup_iff.mpr hn) hflat

omit [Finite α] in
/-- Recover an ordered walk from a list of successors and its endpoint.
This does not require distinct points or an ambient finiteness assumption. -/
theorem walk_of_successors {x z : α} {xs : List α}
    (h : (x :: xs).map p = xs ++ [z]) :
    walk p (xs.length + 1) x = x :: xs ∧ p^[xs.length + 1] x = z := by
  induction xs generalizing x with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1⟩
  | cons a xs ih =>
    rw [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨hw, hz⟩ := ih h.2
    rw [List.length_cons, walk_succ, iterate_succ_apply, h.1, hw, hz]
    exact ⟨rfl, rfl⟩

/-- A nonempty duplicate-free list with the prescribed cyclic successor
relation is exactly the complete cycle at its head. -/
theorem cycle_of_rotate {x : α} {xs : List α} (hn : (x :: xs).Nodup)
    (h : (x :: xs).map p = (x :: xs).rotate 1) : cycle p x = x :: xs := by
  rw [List.rotate_cons_succ, List.rotate_zero] at h
  obtain ⟨hw, hz⟩ := walk_of_successors p h
  have he : minimalPeriod p x = xs.length + 1 := by
    apply le_antisymm (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos _) hz)
    by_contra! hlt
    rw [← hw] at hn
    have hpos := period_pos p x
    have hi : minimalPeriod p x < (walk p (xs.length + 1) x).length := by simpa using hlt
    have hj : 0 < (walk p (xs.length + 1) x).length := by simp
    have hsame : (walk p (xs.length + 1) x)[minimalPeriod p x] =
        (walk p (xs.length + 1) x)[0] := by
      rw [getElem_walk, getElem_walk, iterate_minimalPeriod]
      rfl
    exact hpos.ne' (hn.getElem_inj_iff.mp hsame)
  rw [cycle, he, hw]

end Neuna.CombinatorialMaps.Traversal
