module

public import Neuna.CombinatorialMaps.Genus

/-!
# Executable graph connectivity and total genus
-/

@[expose] public section

namespace Neuna.CombinatorialMaps

namespace Search

variable {n : ℕ} (M : Map4 n)

def expand (s : Finset (Dart n)) : Finset (Dart n) :=
  s ∪ (s.image M.edge ∪ s.image rotate ∪ s.image rotateBack)

/-- Grow a component until no new darts appear. -/
def close (s : Finset (Dart n)) : Finset (Dart n) :=
  if _h : expand M s = s then s else close (expand M s)
termination_by Fintype.card (Dart n) - s.card
decreasing_by
  have hlt := Finset.card_lt_card (show s ⊂ expand M s from
    ⟨Finset.subset_union_left, fun h' => _h (Finset.Subset.antisymm h' Finset.subset_union_left)⟩)
  have := Finset.card_le_univ (expand M s)
  omega

theorem closed (s : Finset (Dart n)) :
    s ⊆ close M s ∧ expand M (close M s) = close M s := by
  induction s using close.induct M with
  | case1 s h => rw [close, dite_eq_left h]; exact ⟨by rfl, h⟩
  | case2 s h ih =>
    rw [close, dite_eq_right h]
    exact ⟨Finset.subset_union_left.trans ih.1, ih.2⟩

theorem sound (d : Dart n) (s : Finset (Dart n))
    (h : ∀ x ∈ s, sameGraphComponent M d x) :
    ∀ x ∈ close M s, sameGraphComponent M d x := by
  induction s using close.induct M with
  | case1 s he => rw [close, dite_eq_left he]; exact h
  | case2 s he ih =>
    rw [close, dite_eq_right he]
    apply ih
    intro x hx
    simp only [expand, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hx | ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact h x hx
    · exact .trans _ _ _ (h y hy) (.rel _ _ (Or.inl rfl))
    · exact .trans _ _ _ (h y hy) (.rel _ _ (Or.inr rfl))
    · exact .trans _ _ _ (h y hy) (.symm _ _ (.rel _ _ (Or.inr
        ((rotatePerm n).apply_symm_apply y).symm)))

theorem mem_close (d e : Dart n) : e ∈ close M {d} ↔ sameGraphComponent M d e := by
  refine ⟨sound M d {d} (by simp [sameGraphComponent, Relation.EqvGen.refl]) e, ?_⟩
  let s := close M {d}
  have step (x y : Dart n) (h : graphStep M x y) : x ∈ s ↔ y ∈ s := by
    have add (f : Dart n → Dart n) (hf : s.image f ⊆ expand M s) (z : Dart n)
        (hz : z ∈ s) : f z ∈ s := by
      have ha := hf (Finset.mem_image_of_mem f hz)
      rwa [(closed M {d}).2] at ha
    have edge := add M.edge (by unfold expand; exact
      Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right))
    rcases h with rfl | rfl
    · exact ⟨edge x, fun hx => M.edge_involutive x ▸ edge _ hx⟩
    · constructor
      · exact add rotate (Finset.subset_union_right.trans
          (Finset.subset_union_left.trans Finset.subset_union_right)) x
      · intro hx
        have ht := add rotateBack (Finset.subset_union_right.trans Finset.subset_union_right) _ hx
        rwa [show rotateBack (rotate x) = x from (rotatePerm n).symm_apply_apply x] at ht
  intro h
  have transfer {a b} (hab : sameGraphComponent M a b) : a ∈ s ↔ b ∈ s := by
    induction hab with
    | rel x y h => exact step x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  exact (transfer h).mp ((closed M {d}).1 (Finset.mem_singleton_self _))

end Search

def graphCount (M : Map4 n) : ℕ :=
  (Finset.univ.image fun d => Search.close M {d}).card

theorem graphCount_eq (M : Map4 n) : graphCount M = graphComponentCount M := by
  let f : Dart n → Finset (Dart n) := fun d => Search.close M {d}
  have he (a b) : f a = f b ↔ sameGraphComponent M a b := by
    constructor
    · intro h
      apply (Search.mem_close M a b).mp
      change b ∈ f a
      rw [h]
      exact (Search.closed M {b}).1 (Finset.mem_singleton_self _)
    · intro h
      ext x
      simp only [f, Search.mem_close, sameGraphComponent, ← Quot.eq]
      rw [Quot.eq.mpr h]
  let g : GraphComponent M → Finset (Dart n) :=
    Quot.lift f (fun a b h => (he a b).mpr (.rel _ _ h))
  have hi : Function.Injective g := by
    intro a b
    induction a using Quot.inductionOn with
    | _ x =>
      induction b using Quot.inductionOn with
      | _ y => exact fun h => Quot.eq.mpr ((he x y).mp h)
  let := Fintype.ofFinite (GraphComponent M)
  have him : Finset.univ.image f = Finset.univ.image g := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨d, h⟩ => ⟨Quot.mk _ d, h⟩, fun ⟨q, h⟩ =>
      ⟨q.out, (congrArg g q.out_eq).trans h⟩⟩
  change (Finset.univ.image f).card = _
  rw [him, Finset.card_image_of_injective _ hi, Finset.card_univ,
    graphComponentCount, Nat.card_eq_fintype_card]

/-- A connected, nonempty map has exactly one
    graph component. -/
theorem graphCount_eq_one_of_connected
    (M : Map4 n) (hconn : Connected M)
    (hpos : 0 < n) :
    graphCount M = 1 := by
  let d₀ : Dart n := (⟨0, hpos⟩, 0)
  have hclose (d : Dart n) :
      Search.close M {d} = Finset.univ := by
    ext e
    simp only [Search.mem_close, Finset.mem_univ,
      iff_true]
    exact hconn d e
  have himage :
      (Finset.univ.image
        (fun d : Dart n => Search.close M {d})) =
      ({Finset.univ} : Finset (Finset (Dart n))) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨d, hd⟩
      exact hd.symm.trans (hclose d)
    · intro hs
      exact ⟨d₀, (hclose d₀).trans hs.symm⟩
  unfold graphCount
  rw [himage]
  simp

def genus (M : Map4 n) : ℕ := (2 * graphCount M + n - faceCount M) / 2

theorem genus_eq (M : Map4 n) : genus M = totalGenus M := by
  rw [genus, graphCount_eq, totalGenus_eq]

end Neuna.CombinatorialMaps
