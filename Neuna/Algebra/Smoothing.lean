module

public import Neuna.Algebra.Medial
public import Neuna.Representations.Trace.Core
public import Neuna.Algebra.Tutte

/-!
# Smoothing-order independence

Specialization of medial resolution operators to
the combinatorial smoothing choices shared by
link and tangle traces.
-/

@[expose] public section

namespace Neuna.Algebra

open Neuna.Representations

variable {n : ℕ}

/-- Apply a prescribed smoothing at crossing `v`. -/
def smoothAt (s : TraceSmoothing) (v : Fin n)
    (c : Choice n) : Choice n :=
  TraceCore.smooth c v s

/-- Smoothing operators at distinct crossings commute,
independently of the chosen local smoothings. -/
theorem smoothAt_commute
    (s t : TraceSmoothing)
    {v w : Fin n}
    (hne : v ≠ w) :
    Function.Commute (smoothAt s v) (smoothAt t w) := by
  intro c
  exact (TraceCore.smooth_commute c v w s t hne).symm

variable {X : Type*} [SmoothingAlgebra X]

/-- Evaluate a sequence of binary smoothings using
the prescribed local smoothing assignments and
primitive evaluation. -/
def smoothOrder
    (A B : Fin n → TraceSmoothing)
    (order : List (Fin n))
    (p : Choice n → X) : Choice n → X :=
  applyOrder
    (fun i => resolve (smoothAt (A i) i) (smoothAt (B i) i))
    order p

/-- In a medial smoothing algebra, the evaluation
of a smoothing sequence is independent of the
order of its crossings. -/
theorem smoothOrder_perm
    (hmed : Medial X)
    (A B : Fin n → TraceSmoothing)
    {xs ys : List (Fin n)}
    (h : xs.Perm ys)
    (p : Choice n → X) :
    smoothOrder A B xs p = smoothOrder A B ys p := by
  unfold smoothOrder
  exact resolveOrder_perm hmed
    (fun i => smoothAt (A i) i)
    (fun i => smoothAt (B i) i)
    (fun i j hij => smoothAt_commute (A i) (A j) hij)
    (fun i j hij => smoothAt_commute (A i) (B j) hij)
    (fun i j hij => smoothAt_commute (B i) (B j) hij)
    h p

/-- The medial identity holds on precisely the
quadruples realizable by the prescribed smoothing
assignments and primitive evaluation. -/
def SmoothRestrictedMedial
    (A B : Fin n → TraceSmoothing)
    (p : Choice n → X) : Prop :=
  RestrictedMedial
    (fun i => smoothAt (A i) i)
    (fun i => smoothAt (B i) i)
    p

/-- The smoothing evaluation is independent of
the ordering of any finite list of crossings. -/
def SmoothOrderIndependent
    (A B : Fin n → TraceSmoothing)
    (p : Choice n → X) : Prop :=
  ∀ (xs ys : List (Fin n)), xs.Perm ys →
    smoothOrder A B xs p = smoothOrder A B ys p

/-- Restricted mediality is necessary and sufficient
for order independence of smoothing evaluations. -/
theorem smoothRestrictedMedial_iff_orderIndependent
    (A B : Fin n → TraceSmoothing)
    (p : Choice n → X) :
    SmoothRestrictedMedial A B p ↔
    SmoothOrderIndependent A B p := by
  exact restrictedMedial_iff_orderIndependent
    (fun i => smoothAt (A i) i)
    (fun i => smoothAt (B i) i)
    (fun i j hij => smoothAt_commute (A i) (A j) hij)
    (fun i j hij => smoothAt_commute (A i) (B j) hij)
    (fun i j hij => smoothAt_commute (B i) (B j) hij)
    p

/-- A primitive evaluation realizing an arbitrary
quadruple on the complete two-crossing states.
Incomplete states receive the default value `a`. -/
def twoCrossingEval (a b c d : X) (s : Choice 2) : X :=
  match s 0, s 1 with
  | some .adjacentA, some .adjacentA => a
  | some .adjacentA, some .adjacentB => b
  | some .adjacentB, some .adjacentA => c
  | some .adjacentB, some .adjacentB => d
  | _, _ => a

/-- Resolving crossing zero before crossing one
groups the primitive evaluations by rows. -/
theorem twoCrossingEval_AB (a b c d : X) :
    smoothOrder
      (fun _ => .adjacentA)
      (fun _ => .adjacentB)
      [0, 1]
      (twoCrossingEval a b c d)
      (fun _ => none) =
    (a ⋆ b) ⋆ (c ⋆ d) := by
  rfl

/-- Resolving crossing one before crossing zero
groups the primitive evaluations by columns. -/
theorem twoCrossingEval_BA (a b c d : X) :
    smoothOrder
      (fun _ => .adjacentA)
      (fun _ => .adjacentB)
      [1, 0]
      (twoCrossingEval a b c d)
      (fun _ => none) =
    (a ⋆ c) ⋆ (b ⋆ d) := by
  rfl

/-- Smoothing-order independence for every number
of crossings, every pair of smoothing assignments,
and every primitive evaluation. -/
def UniversalOrderIndependent
    (X : Type*) [SmoothingAlgebra X] : Prop :=
  ∀ (n : ℕ)
    (A B : Fin n → TraceSmoothing)
    (p : Choice n → X),
    SmoothOrderIndependent A B p

/-- Universal smoothing-order independence forces
the smoothing algebra to be medial. Two crossings
suffice to realize every quadruple. -/
theorem medial_of_universalOrderIndependent
    (h : UniversalOrderIndependent X) :
    Medial X := by
  intro a b c d
  unfold MedialAt
  rw [← twoCrossingEval_AB, ← twoCrossingEval_BA]
  have hp := h 2
    (fun _ => .adjacentA)
    (fun _ => .adjacentB)
    (twoCrossingEval a b c d)
    [0, 1] [1, 0]
    (List.Perm.swap 1 0 [])
  exact congrFun hp (fun _ => none)

/-- A smoothing algebra is medial if and only if
smoothing-order independence holds universally. -/
theorem medial_iff_universalOrderIndependent :
    Medial X ↔ UniversalOrderIndependent X := by
  constructor
  · intro hmed n A B p xs ys h
    exact smoothOrder_perm hmed A B h p
  · exact medial_of_universalOrderIndependent


end Neuna.Algebra
