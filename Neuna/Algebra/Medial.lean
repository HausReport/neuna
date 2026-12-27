module

public import Neuna.Algebra.Basic

/-!
# Mediality and smoothing-order independence

Abstract binary resolutions and their evaluations
in a medial smoothing algebra.
-/

@[expose] public section

namespace Neuna.Algebra

variable {S X : Type*} [SmoothingAlgebra X]

/-- Resolve a state in two ways and combine the
evaluations of the resulting states. -/
def resolve
    (A B : S → S)
    (F : S → X) : S → X :=
  fun s => F (A s) ⋆ F (B s)

/-- Resolution operators commute when their underlying
state transformations commute pairwise across resolutions
and the smoothing algebra is medial. -/
theorem resolve_commute
    (hmed : Medial X)
    {A B C D : S → S}
    (hAC : Function.Commute A C)
    (hAD : Function.Commute A D)
    (hBC : Function.Commute B C)
    (hBD : Function.Commute B D) :
    Function.Commute
      (resolve (X := X) A B)
      (resolve C D) := by
  intro F
  funext s
  simp only [resolve]
  rw [hAC s, hAD s, hBC s, hBD s]
  exact hmed _ _ _ _

/-- Apply a family of operators in the supplied order,
with the first operator outermost. -/
def applyOrder {I Y : Type*}
    (R : I → Y → Y)
    (order : List I)
    (y : Y) : Y :=
  order.foldr R y

/-- The evaluation at `y` is independent of the
ordering of any finite list of operators. -/
def OrderIndependent {I Y : Type*}
    (R : I → Y → Y) (y : Y) : Prop :=
  ∀ (xs ys : List I), xs.Perm ys →
    applyOrder R xs y = applyOrder R ys y

/-- The operators commute on every element of
the orbit generated from `y`. -/
def CommuteOnOrbit {I Y : Type*}
    (R : I → Y → Y) (y : Y) : Prop :=
  ∀ (i j : I) (xs : List I),
    R i (R j (applyOrder R xs y)) =
    R j (R i (applyOrder R xs y))

/-- A composition of pairwise commuting operators
is independent of their ordering. -/
theorem applyOrder_perm
    {I Y : Type*}
    (R : I → Y → Y)
    (hcomm : ∀ i j, Function.Commute (R i) (R j))
    {xs ys : List I}
    (h : xs.Perm ys)
    (y : Y) :
    applyOrder R xs y = applyOrder R ys y := by
  unfold applyOrder
  induction h with
  | nil => rfl
  | cons i _ ih =>
    exact congrArg (R i) ih
  | swap i j l =>
    exact hcomm j i (l.foldr R y)
  | trans _ _ ih₁ ih₂ =>
    exact ih₁.trans ih₂

/-- In a medial smoothing algebra, resolving crossings
in any permutation of the prescribed order produces
the same evaluation, provided smoothings at distinct
crossings commute. -/
theorem resolveOrder_perm
    {I : Type*}
    (hmed : Medial X)
    (A B : I → S → S)
    (hAA : ∀ i j, i ≠ j → Function.Commute (A i) (A j))
    (hAB : ∀ i j, i ≠ j → Function.Commute (A i) (B j))
    (hBB : ∀ i j, i ≠ j → Function.Commute (B i) (B j))
    {xs ys : List I}
    (h : xs.Perm ys)
    (F : S → X) :
    applyOrder (fun i => resolve (A i) (B i)) xs F =
    applyOrder (fun i => resolve (A i) (B i)) ys F := by
  refine applyOrder_perm _ ?_ h F
  intro i j
  by_cases hij : i = j
  · subst j
    intro G
    rfl
  · exact resolve_commute hmed
      (hAA i j hij)
      (hAB i j hij)
      (hAB j i (Ne.symm hij)).symm
      (hBB i j hij)

/-- Order independence at a fixed initial value is
equivalent to pairwise commutativity of the operators
on the orbit generated from that value. -/
theorem orderIndependent_iff_commuteOnOrbit
    {I Y : Type*}
    (R : I → Y → Y) (y : Y) :
    OrderIndependent R y ↔ CommuteOnOrbit R y := by
  constructor
  · intro h i j xs
    exact h _ _ (List.Perm.swap j i xs)
  · intro h xs ys hp
    unfold applyOrder
    induction hp with
    | nil => rfl
    | cons i _ ih =>
      exact congrArg (R i) ih
    | swap i j l =>
      exact h j i l
    | trans _ _ ih₁ ih₂ =>
      exact ih₁.trans ih₂

/-- A left identity and a right identity of a
smoothing algebra necessarily coincide. -/
theorem leftIdentity_eq_rightIdentity
    {eL eR : X}
    (hL : ∀ x : X, eL ⋆ x = x)
    (hR : ∀ x : X, x ⋆ eR = x) :
    eL = eR := by
  calc
    eL = eL ⋆ eR := (hR eL).symm
    _  = eR := hL eR

/-- A medial smoothing algebra with a two-sided
identity is commutative. -/
theorem commutative_of_medial_of_identity
    (hmed : Medial X)
    {e : X}
    (hL : ∀ x : X, e ⋆ x = x)
    (hR : ∀ x : X, x ⋆ e = x) :
    ∀ a b : X, a ⋆ b = b ⋆ a := by
  intro a b
  calc
    a ⋆ b = (e ⋆ a) ⋆ (b ⋆ e) := by rw [hL, hR]
    _ = (e ⋆ b) ⋆ (a ⋆ e) := hmed e a b e
    _ = b ⋆ a := by rw [hL, hR]

/-- A medial smoothing algebra with a two-sided
identity is associative. -/
theorem associative_of_medial_of_identity
    (hmed : Medial X)
    {e : X}
    (hL : ∀ x : X, e ⋆ x = x)
    (hR : ∀ x : X, x ⋆ e = x) :
    ∀ a b c : X, (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c) := by
  intro a b c
  calc
    (a ⋆ b) ⋆ c = (a ⋆ b) ⋆ (e ⋆ c) := by rw [hL]
    _ = (a ⋆ e) ⋆ (b ⋆ c) := hmed a b e c
    _ = a ⋆ (b ⋆ c) := by rw [hR]

variable {I S : Type*}



end Neuna.Algebra
