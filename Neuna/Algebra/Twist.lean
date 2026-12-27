module

public import Mathlib

/-!
# Twist transformations and writhe normalization

An abstract treatment of diagram evaluations whose values
transform under moves according to the change in writhe.
-/

@[expose] public section

namespace Neuna.Algebra

variable {D G X : Type*} [AddCommGroup G] [AddAction G X]

/-- An evaluation satisfies the twist law if every move
acts on its value by the corresponding change in writhe. -/
def TwistLaw
    (Move : D → D → Prop)
    (w : D → G)
    (F : D → X) : Prop :=
  ∀ d e, Move d e → F e = (w e - w d) +ᵥ F d

/-- Remove the contribution of writhe from an evaluation. -/
def normalized (w : D → G) (F : D → X) (d : D) : X :=
  (-w d) +ᵥ F d

/-- Writhe normalization is invariant under a single
move satisfying the twist law. -/
theorem normalized_move
    {Move : D → D → Prop}
    {w : D → G}
    {F : D → X}
    (hF : TwistLaw Move w F)
    {d e : D}
    (h : Move d e) :
    normalized w F e = normalized w F d := by
  unfold normalized
  rw [hF d e h]
  rw [← add_vadd]
  congr 1
  abel


/-- Writhe normalization is invariant under any
finite sequence of moves satisfying the twist law. -/
theorem normalized_invariant
    {Move : D → D → Prop}
    {w : D → G}
    {F : D → X}
    (hF : TwistLaw Move w F)
    {d e : D}
    (h : Relation.ReflTransGen Move d e) :
    normalized w F e = normalized w F d := by
  induction h with
  | refl => rfl
  | tail _ m ih =>
    rw [normalized_move hF m, ih]

/-- The original evaluation can be recovered from
its normalization by restoring the writhe action. -/
theorem denormalize
    (w : D → G)
    (F : D → X)
    (d : D) :
    w d +ᵥ normalized w F d = F d := by
  unfold normalized
  rw [← add_vadd, add_neg_cancel, zero_vadd]

/-- Along a finite sequence of moves, the accumulated
twist depends only on the net change in writhe. -/
theorem accumulated_twist
    {Move : D → D → Prop}
    {w : D → G}
    {F : D → X}
    (hF : TwistLaw Move w F)
    {d e : D}
    (h : Relation.ReflTransGen Move d e) :
    F e = (w e - w d) +ᵥ F d := by
  calc
    F e = w e +ᵥ normalized w F e :=
      (denormalize w F e).symm
    _ = w e +ᵥ normalized w F d := by
      rw [normalized_invariant hF h]
    _ = (w e - w d) +ᵥ F d := by
      unfold normalized
      rw [← add_vadd, sub_eq_add_neg]

/-- Diagrams connected by a finite sequence of moves
and having equal writhe have equal evaluations. -/
theorem equal_writhe_equal_value
    {Move : D → D → Prop}
    {w : D → G}
    {F : D → X}
    (hF : TwistLaw Move w F)
    {d e : D}
    (h : Relation.ReflTransGen Move d e)
    (hw : w d = w e) :
    F d = F e := by
  rw [accumulated_twist hF h, hw, sub_self, zero_vadd]

/-- Apply the writhe action to an evaluation. -/
def twisted (w : D → G) (I : D → X) (d : D) : X :=
  w d +ᵥ I d

/-- Twisting a move-invariant evaluation by writhe
produces an evaluation satisfying the twist law. -/
theorem twisted_twistLaw
    {Move : D → D → Prop}
    {w : D → G}
    {I : D → X}
    (hI : ∀ d e, Move d e → I e = I d) :
    TwistLaw Move w (twisted w I) := by
  intro d e h
  unfold twisted
  rw [hI d e h, ← add_vadd, sub_add_cancel]

/-- Twisting reverses normalization. -/
theorem twisted_normalized
    (w : D → G) (F : D → X) :
    twisted w (normalized w F) = F := by
  funext d
  exact denormalize w F d

/-- Normalization reverses twisting. -/
theorem normalized_twisted
    (w : D → G) (I : D → X) :
    normalized w (twisted w I) = I := by
  funext d
  unfold normalized twisted
  rw [← add_vadd, neg_add_cancel, zero_vadd]

end Neuna.Algebra
