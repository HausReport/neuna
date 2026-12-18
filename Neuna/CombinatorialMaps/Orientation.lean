module

public import Neuna.CombinatorialMaps.Component

/-!
# Orientations of strand components

Choosing the directed traversal whose darts are incoming determines the
orientation. Components without darts are outside this representation.
-/

@[expose] public section

namespace Neuna.CombinatorialMaps

variable {n : ℕ} (M : Map4 n)

/-- Incoming and outgoing ends alternate across edges and opposite ports. -/
def IsOrientation (incoming : Dart n → Bool) : Prop :=
  (∀ d, incoming (M.edge d) = !incoming d) ∧
  (∀ d, incoming (opposite d) = !incoming d)

/-- A directed cycle of this map. -/
abbrev DirectedPath := ↥(paths M)

/-- The other traversal of the same component. -/
def reverse (p : DirectedPath M) : DirectedPath M :=
  ⟨reversePath M p.val, reversePath_mem M p.property⟩

theorem reverse_involutive : Function.Involutive (reverse M) :=
  fun p => Subtype.ext (reversePath_involutive M p.val)

theorem reverse_ne (p : DirectedPath M) : reverse M p ≠ p :=
  fun h => reversePath_ne M p.property (congrArg Subtype.val h)

/-- A Boolean selector chooses exactly one traversal of every component. -/
def PathChoice := {s : DirectedPath M → Bool // ∀ p, s (reverse M p) = !s p}

/-- The directed path passing through a dart. -/
def directedPathOf (d : Dart n) : DirectedPath M :=
  ⟨pathOf M d, pathOf_mem_paths M d⟩

theorem directedPathOf_surjective : Function.Surjective (directedPathOf M) := by
  rintro ⟨p, hp⟩
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨d, rfl⟩

theorem directedPathOf_edge (d : Dart n) :
    directedPathOf M (M.edge d) = reverse M (directedPathOf M d) :=
  Subtype.ext (reversePath_pathOf M d).symm

theorem directedPathOf_next (d : Dart n) :
    directedPathOf M (pathPerm M d) = directedPathOf M d :=
  Subtype.ext ((pathOf_eq_iff M).mpr (.apply_left (.refl _ _)))

theorem orientation_constant {f : Dart n → Bool} (hf : IsOrientation M f)
    {d e} (h : directedPathOf M d = directedPathOf M e) : f d = f e := by
  obtain ⟨k, rfl⟩ := ((pathOf_eq_iff M).mp (congrArg Subtype.val h)).exists_nat_pow_eq
  clear h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pathPerm_apply, pathNext, hf.2, hf.1, Bool.not_not]
    exact ih

/-- Read the selected traversal at every dart. -/
def PathChoice.incoming (s : PathChoice M) (d : Dart n) : Bool :=
  s.val (directedPathOf M d)

theorem PathChoice.consistent (s : PathChoice M) :
    IsOrientation M (PathChoice.incoming M s) := by
  have he (d) : PathChoice.incoming M s (M.edge d) = !PathChoice.incoming M s d := by
    rw [PathChoice.incoming, directedPathOf_edge, s.property]
    rfl
  refine ⟨he, fun d => ?_⟩
  have h := directedPathOf_next M (M.edge d)
  rw [pathPerm_apply, pathNext, M.edge_involutive] at h
  exact (congrArg s.val h).trans (he d)

/-- Consistent incoming labels are equivalent to one choice per reversal pair. -/
noncomputable def pathChoiceEquivOrientation :
    PathChoice M ≃ {f : Dart n → Bool // IsOrientation M f} := by
  refine Equiv.ofBijective (fun s => ⟨PathChoice.incoming M s, PathChoice.consistent M s⟩) ?_
  constructor
  · intro s t h
    apply Subtype.ext
    funext p
    obtain ⟨d, rfl⟩ := directedPathOf_surjective M p
    exact congrFun (congrArg Subtype.val h) d
  · rintro ⟨f, hf⟩
    choose rep hrep using directedPathOf_surjective M
    let s := fun p => f (rep p)
    have hs (d) : s (directedPathOf M d) = f d := orientation_constant M hf (hrep _)
    have flip (p) : s (reverse M p) = !s p := by
      obtain ⟨d, rfl⟩ := directedPathOf_surjective M p
      rw [← directedPathOf_edge, hs, hs, hf.1]
    exact ⟨⟨s, flip⟩, Subtype.ext (funext hs)⟩

/-- Choose the lower numbered traversal in each pair. No planarity is needed. -/
theorem orientation_exists : ∃ f, IsOrientation M f := by
  let idx := Fintype.equivFin (DirectedPath M)
  let s := fun p => decide (idx p < idx (reverse M p))
  have flip (p) : s (reverse M p) = !s p := by
    have hne : idx (reverse M p) ≠ idx p := idx.injective.ne (reverse_ne M p)
    unfold s
    rw [reverse_involutive M p]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, not_lt_of_ge h.le]
    · simp [h, not_lt_of_ge h.le]
  exact ⟨PathChoice.incoming M ⟨s, flip⟩, PathChoice.consistent M ⟨s, flip⟩⟩

end Neuna.CombinatorialMaps
