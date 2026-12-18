module

public import Neuna.KnotUniverses.Universes

/-!
# Face-cycle surgery for universe growth

Right multiplication by a transposition exchanges two successors.
The two affected points switch between sharing a cycle and belonging
to distinct cycles. All other cycles persist, including singletons.
Both growth operations therefore add one face and preserve planarity.
-/

@[expose] public section

namespace Neuna.KnotUniverses.UniverseGrowth

open Neuna.CombinatorialMaps
variable {n : ℕ}

/-- The cycle containing x, including x even when x is fixed. -/
def cycleBlock {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter (f.SameCycle x)

def cycleBlocks {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) : Finset (Finset α) :=
  Finset.univ.image (cycleBlock f)

def cycleCount {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) : ℕ := (cycleBlocks f).card

theorem faceCount_eq_cycleCount (M : Map4 n) :
    faceCount M = cycleCount (facePerm M) := by
  rfl

/-- Extend a permutation by four new fixed darts. -/
def padPerm (f : Equiv.Perm (Dart n)) : Equiv.Perm (Dart (n+1)) where
  toFun := glue (fun d => old (f d)) new
  invFun := glue (fun d => old (f.symm d)) new
  left_inv := by
    intro x
    rcases dart_cases x with ⟨d, rfl⟩ | ⟨k, rfl⟩ <;> simp
  right_inv := by
    intro x
    rcases dart_cases x with ⟨d, rfl⟩ | ⟨k, rfl⟩ <;> simp

@[simp] theorem padPerm_old (f : Equiv.Perm (Dart n)) (d : Dart n) :
    padPerm f (old d) = old (f d) := by
  change glue (fun d => old (f d)) new (old d) = _
  simp

@[simp] theorem padPerm_new (f : Equiv.Perm (Dart n)) (k : ZMod 4) :
    padPerm f (new k) = new k := by
  change glue (fun d => old (f d)) new (new k) = _
  simp

@[simp] theorem rotate_old (d : Dart n) : rotate (old d) = old (rotate d) := rfl
@[simp] theorem rotate_new (k : ZMod 4) :
    rotate (new (n := n) k) = new (k+1) := rfl

/-- A padded permutation acts on old darts exactly as the original does. -/
theorem padPerm_pow_old (f : Equiv.Perm (Dart n)) (k : ℕ) (d : Dart n) :
    (padPerm f ^ k) (old d) = old ((f ^ k) d) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, ih, padPerm_old]

theorem sameCycle_pad_old (f : Equiv.Perm (Dart n)) (x y : Dart n) :
    (padPerm f).SameCycle (old x) (old y) ↔ f.SameCycle x y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [padPerm_pow_old, old_inj] at hk
    exact ⟨(k : ℤ), by simpa using hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨(k : ℤ), by simp [padPerm_pow_old, hk]⟩

private def oldEmbedding (n : ℕ) : Dart n ↪ Dart (n+1) :=
  ⟨old, fun _ _ h => (old_inj _ _).mp h⟩

private theorem cycleBlock_pad_old
    (f : Equiv.Perm (Dart n)) (x : Dart n) :
    cycleBlock (padPerm f) (old x) =
      (cycleBlock f x).map (oldEmbedding n) := by
  ext z
  rcases dart_cases z with ⟨y, rfl⟩ | ⟨k, rfl⟩
  · simp only [cycleBlock, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_map]
    rw [sameCycle_pad_old]
    change f.SameCycle x y ↔
      ∃ a : Dart n, f.SameCycle x a ∧ old a = old y
    constructor
    · intro h
      exact ⟨y, h, rfl⟩
    · rintro ⟨a, ha, he⟩
      have he' := (old_inj a y).mp he
      subst a
      exact ha
  · have hfix :
        Function.IsFixedPt (⇑(padPerm f))
          (new (n := n) k) :=
      padPerm_new f k
    have hn : ¬ (padPerm f).SameCycle (old x) (new k) := by
      intro h
      exact old_ne_new x k
        (Equiv.Perm.SameCycle.eq_of_right h hfix)
    simp only [cycleBlock, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_map]
    change (padPerm f).SameCycle (old x) (new k) ↔
      ∃ a : Dart n, f.SameCycle x a ∧ old a = new k
    constructor
    · intro h
      exact (hn h).elim
    · rintro ⟨a, _, he⟩
      exact (old_ne_new a k he).elim

private theorem cycleBlock_pad_new (f : Equiv.Perm (Dart n)) (k : ZMod 4) :
    cycleBlock (padPerm f) (new k) = {new k} := by
  ext z
  simp only [cycleBlock, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro h
    exact (h.eq_of_left (padPerm_new f k)).symm
  · intro h
    subst z
    exact Equiv.Perm.SameCycle.refl _ _

/-- Padding adds precisely four singleton cycles. -/
theorem cycleCount_pad (f : Equiv.Perm (Dart n)) :
    cycleCount (padPerm f) = cycleCount f + 4 := by
  let L := (cycleBlocks f).image (fun s => s.map (oldEmbedding n))
  let R := (Finset.univ : Finset (ZMod 4)).image (fun k => ({new (n := n) k} : Finset _))
  have hblocks : cycleBlocks (padPerm f) = L ∪ R := by
    ext s
    constructor
    · intro hs
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
      rcases dart_cases x with ⟨d, rfl⟩ | ⟨k, rfl⟩
      · apply Finset.mem_union.mpr
        left
        exact Finset.mem_image.mpr ⟨cycleBlock f d,
          Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩,
          (cycleBlock_pad_old f d).symm⟩
      · apply Finset.mem_union.mpr
        right
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _,
          (cycleBlock_pad_new f k).symm⟩
    · intro hs
      rcases Finset.mem_union.mp hs with h | h
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_image.mpr ⟨old d, Finset.mem_univ _, cycleBlock_pad_old f d⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨new k, Finset.mem_univ _, cycleBlock_pad_new f k⟩
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro s hl hr
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hr
    have hm : new (n := n) k ∈ t.map (oldEmbedding n) := by
      rw [← hk]
      simp
    obtain ⟨d, _, hd⟩ := Finset.mem_map.mp hm
    exact old_ne_new d k hd
  have hL : L.card = (cycleBlocks f).card := by
    exact Finset.card_image_of_injective _ (Finset.map_injective (oldEmbedding n))
  have hR : R.card = 4 := by
    have hi : Function.Injective (fun k : ZMod 4 => ({new (n := n) k} : Finset _)) := by
      intro i j h
      simpa using h
    dsimp [R]
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, ZMod.card]
  unfold cycleCount
  rw [hblocks, Finset.card_union_of_disjoint hdis, hL, hR]

/-! ## Exact local permutation identities

Multiplication of permutations acts right-to-left. Right multiplication
by a swap interchanges the successors of its two arguments.
-/

theorem facePerm_monogon_swaps (M : Map4 n) (p : Dart n) :
    facePerm (monogon M p) =
      padPerm (facePerm M) * Equiv.swap (old p) (new 1) *
        Equiv.swap (old (M.edge p)) (new 2) * Equiv.swap (new 2) (new 0) := by
  have hp := M.edge_no_fixed p
  apply Equiv.ext
  intro x
  rcases dart_cases x with ⟨d, rfl⟩ | ⟨k, rfl⟩
  · by_cases h1 : d = p
    · subst d
      simp +decide [Equiv.Perm.mul_apply, Equiv.swap_apply_def, facePerm_apply, faceNext, monogon,
        Map4.ofPairing, hp.symm]
    · by_cases h2 : d = M.edge p
      · subst d
        simp +decide [Equiv.Perm.mul_apply, Equiv.swap_apply_def, facePerm_apply, faceNext, monogon,
          Map4.ofPairing, hp]
      · simp +decide [Equiv.Perm.mul_apply, Equiv.swap_apply_def, facePerm_apply,
          faceNext, monogon, Map4.ofPairing, h1, h2]
  · rcases port_cases k with rfl | rfl | rfl | rfl <;>
      simp +decide [Equiv.Perm.mul_apply, Equiv.swap_apply_def, facePerm_apply, faceNext, monogon,
        Map4.ofPairing, hp, M.edge_involutive p]

theorem facePerm_cofacial_swaps (M : Map4 n) (p q : Dart n)
    (hpq : p ≠ q) (he : M.edge p ≠ q) :
    facePerm (cofacial M p q hpq he) =
      padPerm (facePerm M) * Equiv.swap (old p) (old q) *
        Equiv.swap (old p) (new 2) * Equiv.swap (old q) (new 0) *
        Equiv.swap (old (M.edge p)) (new 1) * Equiv.swap (old (M.edge q)) (new 3) := by
  have hp := M.edge_no_fixed p
  have hq := M.edge_no_fixed q
  have he' : M.edge q ≠ p := fun h => he (by rw [← h, M.edge_involutive])
  have hee : M.edge p ≠ M.edge q := fun h => hpq (M.edge.injective h)
  apply Equiv.ext
  intro x
  rcases dart_cases x with ⟨d, rfl⟩ | ⟨k, rfl⟩
  · by_cases h1 : d = M.edge p
    · subst d
      simp +decide [Equiv.Perm.mul_apply, Equiv.swap_apply_def, facePerm_apply, faceNext, cofacial,
        Map4.ofPairing, hee]
    · by_cases h2 : d = p
      · subst d
        simp +decide [Equiv.Perm.mul_apply, Equiv.swap_apply_def, facePerm_apply, faceNext,
          cofacial, Map4.ofPairing, hp.symm, hpq, he'.symm]
      · by_cases h3 : d = M.edge q
        · subst d
          simp +decide [Equiv.Perm.mul_apply, Equiv.swap_apply_def, facePerm_apply, faceNext,
            cofacial, Map4.ofPairing, he', hee.symm]
        · by_cases h4 : d = q
          · subst d
            simp +decide [Equiv.Perm.mul_apply, Equiv.swap_apply_def, facePerm_apply, faceNext,
              cofacial, Map4.ofPairing, hq.symm, hpq.symm, he.symm]
          · simp +decide [Equiv.Perm.mul_apply, Equiv.swap_apply_def, facePerm_apply,
              faceNext, cofacial, Map4.ofPairing, h1, h2, h3, h4]
  · rcases port_cases k with rfl | rfl | rfl | rfl <;>
      simp +decide [Equiv.Perm.mul_apply, Equiv.swap_apply_def, facePerm_apply, faceNext, cofacial,
        Map4.ofPairing, hp, hq, hpq.symm, he, he', hee.symm,
        M.edge_involutive p, M.edge_involutive q]

/-! ## Splitting and joining permutation cycles -/

/-- A successor swap splits a cycle or joins two cycles. The join
direction uses addition instead of
truncated subtraction. -/
def SwapCycleCountStatement : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (f : Equiv.Perm α) (x y : α),
    x ≠ y →
      (f.SameCycle x y → cycleCount (f * Equiv.swap x y) = cycleCount f + 1) ∧
      (¬ f.SameCycle x y → cycleCount (f * Equiv.swap x y) + 1 = cycleCount f)

section Swap

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α] {f : Perm α} {x y z : α}

section Orbits
variable [Finite α]

omit [DecidableEq α] in
/-- A forward-closed predicate on a finite permutation is constant on cycles. -/
private theorem follow {P : α → Prop} (step : ∀ a, P a → P (f a))
    (h : f.SameCycle x y) (hx : P x) : P y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact hx
  | succ k ih => rw [pow_succ', mul_apply]; exact step _ ih

/-- The portion of an orbit ending at y without passing through x. -/
private inductive Arc (f : Perm α) (x y : α) : α → Prop
  | stop : Arc f x y y
  | prev {a} : a ≠ x → Arc f x y (f a) → Arc f x y a

/-- Starting at y after the swap, the traversal follows the old arc
from f x to y. This arc is closed under the new permutation and excludes x. -/
private theorem split_cycle (hne : x ≠ y) (h : f.SameCycle x y) :
    ¬ (f * swap x y).SameCycle x y := by
  have hx : ¬ Arc f x y x := by
    intro ha
    cases ha with
    | stop => exact hne rfl
    | prev hn _ => exact hn rfl
  have first : Arc f x y (f x) := by
    by_contra hn
    have step (a : α) (ha : ¬ Arc f x y a) : ¬ Arc f x y (f a) := by
      by_cases he : a = x
      · exact he.symm ▸ hn
      · exact fun hb => ha (.prev he hb)
    exact follow (P := fun a => ¬ Arc f x y a) step h hx .stop
  have step (a : α) (ha : Arc f x y a) : Arc f x y ((f * swap x y) a) := by
    by_cases hy : a = y
    · subst a
      rwa [mul_apply, swap_apply_right]
    cases ha with
    | stop => exact (hy rfl).elim
    | prev hn hb => rwa [mul_apply, swap_apply_of_ne_of_ne hn hy]
  exact fun hg => hx (follow step hg.symm .stop)

/-- The new orbit of y starts at f x. If it missed x, its intersection
with the old orbit of x would be forward-closed under f and hence contain x. -/
private theorem join_cycles (h : ¬ f.SameCycle x y) :
    (f * swap x y).SameCycle x y := by
  let g := f * swap x y
  by_contra hn
  have start : g.SameCycle y (f x) := by
    have he : g y = f x := by simp [g]
    rw [← he]
    exact (SameCycle.refl _ _).apply_right
  have step (a : α) (ha : f.SameCycle x a ∧ g.SameCycle y a) :
      f.SameCycle x (f a) ∧ g.SameCycle y (f a) := by
    have hx : a ≠ x := fun he => hn (by rw [he] at ha; exact ha.2.symm)
    have hy : a ≠ y := fun he => h (he ▸ ha.1)
    have he : g a = f a := by simp [g, swap_apply_of_ne_of_ne hx hy]
    exact ⟨ha.1.apply_right, he ▸ ha.2.apply_right⟩
  exact hn (follow (P := fun a => f.SameCycle x a ∧ g.SameCycle y a)
    step (SameCycle.refl f x).apply_left ⟨(SameCycle.refl _ _).apply_right, start⟩).2.symm

end Orbits

variable [Fintype α]

private theorem mem_block : y ∈ cycleBlock f x ↔ f.SameCycle x y := by
  simp [cycleBlock]

private theorem block_eq : cycleBlock f x = cycleBlock f y ↔ f.SameCycle x y := by
  constructor
  · intro he
    rw [← mem_block, he, mem_block]
  · intro h
    ext a
    rw [mem_block, mem_block]
    exact ⟨h.symm.trans, h.trans⟩

private theorem unaffected (hx : ¬ f.SameCycle z x) (hy : ¬ f.SameCycle z y) :
    cycleBlock (f * swap x y) z = cycleBlock f z := by
  let g := f * swap x y
  have agree (a : α) (ha : f.SameCycle z a) : g a = f a := by
    have ax : a ≠ x := fun e => hx (e ▸ ha)
    have ay : a ≠ y := fun e => hy (e ▸ ha)
    simp [g, swap_apply_of_ne_of_ne ax ay]
  ext a
  rw [mem_block, mem_block]
  constructor
  · intro h
    refine follow (P := f.SameCycle z) ?_ h .rfl
    intro b hb
    rw [agree b hb]
    exact hb.apply_right
  · intro h
    suffices f.SameCycle z a ∧ g.SameCycle z a from this.2
    refine follow (P := fun b => f.SameCycle z b ∧ g.SameCycle z b) ?_ h ⟨.rfl, .rfl⟩
    intro b hb
    exact ⟨hb.1.apply_right, (agree b hb.1) ▸ hb.2.apply_right⟩

private def outside (f : Perm α) (x y : α) : Finset (Finset α) :=
  (cycleBlocks f).filter fun s => x ∉ s ∧ y ∉ s

private theorem outside_subset (f : Perm α) (x y : α) :
    outside f x y ⊆ outside (f * swap x y) x y := by
  intro s hs
  obtain ⟨hb, hx, hy⟩ := Finset.mem_filter.mp hs
  refine Finset.mem_filter.mpr ⟨?_, hx, hy⟩
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
    unaffected (mt mem_block.mpr hx) (mt mem_block.mpr hy)⟩

private theorem count_parts (f : Perm α) (x y : α) :
    cycleCount f = (outside f x y).card +
      ({cycleBlock f x, cycleBlock f y} : Finset _).card := by
  have pair : (cycleBlocks f).filter (fun s => ¬ (x ∉ s ∧ y ∉ s)) =
      {cycleBlock f x, cycleBlock f y} := by
    ext s
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, h⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
      rw [block_eq, block_eq, ← mem_block, ← mem_block]
      tauto
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
          fun h => h.1 (mem_block.mpr .rfl)⟩
      · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ y),
          fun h => h.2 (mem_block.mpr .rfl)⟩
  rw [← pair, outside, Finset.card_filter_add_card_filter_not, cycleCount]

/-- Swapping two distinct successors splits one cycle or joins two cycles,
counting every fixed point as a singleton cycle. -/
theorem cycleCount_mul_swap (f : Perm α) (x y : α) (hne : x ≠ y) :
    (f.SameCycle x y → cycleCount (f * swap x y) = cycleCount f + 1) ∧
    (¬ f.SameCycle x y → cycleCount (f * swap x y) + 1 = cycleCount f) := by
  have hout : outside (f * swap x y) x y = outside f x y := by
    apply Finset.Subset.antisymm _ (outside_subset f x y)
    simpa [mul_assoc] using outside_subset (f * swap x y) x y
  rw [count_parts f x y, count_parts (f * swap x y) x y, hout]
  constructor
  · intro h
    rw [Finset.card_pair (mt block_eq.mp (split_cycle hne h)), block_eq.mpr h]
    simp
  · intro h
    rw [Finset.card_pair (mt block_eq.mp h), block_eq.mpr (join_cycles h)]
    simp

end Swap

/-- The successor-swap law used by the two local surgeries. -/
theorem swapCycleCount : SwapCycleCountStatement :=
  fun _ _ _ f x y hne => cycleCount_mul_swap f x y hne

/-- Inserting a fixed point into another cycle consumes one singleton. -/
theorem cycleCount_swap_fixed (hs : SwapCycleCountStatement)
    {α : Type} [Fintype α] [DecidableEq α] (f : Equiv.Perm α) (x y : α)
    (hne : x ≠ y) (hy : f y = y) :
    cycleCount (f * Equiv.swap x y) + 1 = cycleCount f :=
  (hs α f x y hne).2 (fun h => hne (h.eq_of_right hy))

/-- The monogon count follows from three insertions of fixed points. -/
theorem faceCount_monogon_of_swap (hs : SwapCycleCountStatement)
    (M : Map4 n) (p : Dart n) :
    faceCount (monogon M p) = faceCount M + 1 := by
  let f := padPerm (facePerm M)
  let g := f * Equiv.swap (old p) (new 1)
  let h := g * Equiv.swap (old (M.edge p)) (new 2)
  have h0 : cycleCount f = faceCount M + 4 := by
    rw [faceCount_eq_cycleCount]
    exact cycleCount_pad _
  have h1 : cycleCount g + 1 = cycleCount f :=
    cycleCount_swap_fixed hs f _ _ (old_ne_new p 1) (padPerm_new _ _)
  have h2 : cycleCount h + 1 = cycleCount g := by
    apply cycleCount_swap_fixed hs g _ _ (old_ne_new _ _)
    simp +decide [g, f, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have h3 : cycleCount (h * Equiv.swap (new 2) (new 0)) + 1 = cycleCount h := by
    apply cycleCount_swap_fixed hs h
    · simp +decide
    · simp +decide [h, g, f, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [faceCount_eq_cycleCount, facePerm_monogon_swaps]
  change cycleCount (h * Equiv.swap (new 2) (new 0)) = faceCount M + 1
  omega

/-- Inserting the four new darts consumes exactly the four singleton cycles
added by padding. Only the initial swap changes the net face count. -/
theorem faceCount_insertion (M : Map4 n) (p q : Dart n) (hpq : p ≠ q)
    (he : M.edge p ≠ q) :
    faceCount (cofacial M p q hpq he) + 4 =
      cycleCount (padPerm (facePerm M) * Equiv.swap (old p) (old q)) := by
  let f := padPerm (facePerm M)
  let g := f * Equiv.swap (old p) (old q)
  let g1 := g * Equiv.swap (old p) (new 2)
  let g2 := g1 * Equiv.swap (old q) (new 0)
  let g3 := g2 * Equiv.swap (old (M.edge p)) (new 1)
  let g4 := g3 * Equiv.swap (old (M.edge q)) (new 3)
  have h2 : cycleCount g1 + 1 = cycleCount g := by
    apply cycleCount_swap_fixed swapCycleCount g _ _ (old_ne_new _ _)
    simp +decide [g, f, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have h3 : cycleCount g2 + 1 = cycleCount g1 := by
    apply cycleCount_swap_fixed swapCycleCount g1 _ _ (old_ne_new _ _)
    simp +decide [g1, g, f, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have h4 : cycleCount g3 + 1 = cycleCount g2 := by
    apply cycleCount_swap_fixed swapCycleCount g2 _ _ (old_ne_new _ _)
    simp +decide [g2, g1, g, f, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have h5 : cycleCount g4 + 1 = cycleCount g3 := by
    apply cycleCount_swap_fixed swapCycleCount g3 _ _ (old_ne_new _ _)
    simp +decide [g3, g2, g1, g, f, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [faceCount_eq_cycleCount, facePerm_cofacial_swaps]
  change cycleCount g4 + 4 = cycleCount g
  omega

/-- The cofacial count follows from one cycle split and four insertions. -/
theorem faceCount_cofacial_of_swap (hs : SwapCycleCountStatement)
    (M : Map4 n) (p q : Dart n) (hpq : p ≠ q) (he : M.edge p ≠ q)
    (hf : sameFace M p q) :
    faceCount (cofacial M p q hpq he) = faceCount M + 1 := by
  let f := padPerm (facePerm M)
  let g := f * Equiv.swap (old p) (old q)
  have h0 : cycleCount f = faceCount M + 4 := by
    rw [faceCount_eq_cycleCount]
    exact cycleCount_pad _
  have h1 : cycleCount g = cycleCount f + 1 :=
    (hs _ f (old p) (old q) (fun h => hpq ((old_inj _ _).mp h))).1
      ((sameCycle_pad_old _ _ _).mpr hf)
  have h := faceCount_insertion M p q hpq he
  change faceCount (cofacial M p q hpq he) + 4 = cycleCount g at h
  omega

/-- Joining two different faces loses a face. -/
theorem faceCount_noncofacial (M : Map4 n) (p q : Dart n) (hpq : p ≠ q)
    (he : M.edge p ≠ q) (hf : ¬ sameFace M p q) :
    faceCount (cofacial M p q hpq he) + 1 = faceCount M := by
  have h := (cycleCount_mul_swap (padPerm (facePerm M)) (old p) (old q)
    (fun e => hpq ((old_inj _ _).mp e))).2 (mt (sameCycle_pad_old _ _ _).mp hf)
  rw [← faceCount_insertion M p q hpq he, cycleCount_pad, ← faceCount_eq_cycleCount] at h
  omega

/-- Planarity of all grown maps, conditional only on the general swap law. -/
theorem soundness_of_swap (hs : SwapCycleCountStatement) : SoundnessStatement := by
  intro n M h
  -- Work with the exact face-count invariant before invoking planarity.
  have hc : faceCount M = n + 2 := by
    induction h with
    | base => decide
    | mono p _ ih => rw [faceCount_monogon_of_swap hs, ih]
    | cof p q hpq he hf _ ih =>
      rw [faceCount_cofacial_of_swap hs _ p q hpq he hf, ih]
  -- A connected nonempty grown map has one graph component.
  have hpos : 0 < n := by
    induction h with
    | base => omega
    | mono => omega
    | cof => omega
  rw [isPlanar_iff_faceCount, graphComponentCount_eq_one M hpos h.connected, hc, mul_one]

/-- Inserting a monogon adds one face. -/
theorem faceCount_monogon (M : Map4 n) (p : Dart n) :
    faceCount (monogon M p) = faceCount M + 1 :=
  faceCount_monogon_of_swap swapCycleCount M p

/-- Inserting a vertex across a common face adds one face. -/
theorem faceCount_cofacial (M : Map4 n) (p q : Dart n) (hpq : p ≠ q)
    (he : M.edge p ≠ q) (hf : sameFace M p q) :
    faceCount (cofacial M p q hpq he) = faceCount M + 1 :=
  faceCount_cofacial_of_swap swapCycleCount M p q hpq he hf

/-- Every map generated from the two-loop seed is planar. -/
theorem soundness : SoundnessStatement := soundness_of_swap swapCycleCount

end Neuna.KnotUniverses.UniverseGrowth
