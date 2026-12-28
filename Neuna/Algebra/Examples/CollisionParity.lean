module

public import Neuna.Algebra.Smoothing
public import Neuna.Algebra.Twist
public import Neuna.Metrics.Writhe
public import Neuna.Clean.OrientedDiagram
public import Neuna.Representations.Trace.Link

/-!
# Collision parity

An example of a smoothing algebra whose primitive
evaluation distinguishes collision-bearing circles
from collision-free circles, while its normalized
evaluation is constant.

Each compatible smoothing contributes a factor of
one and each incompatible smoothing contributes
a factor of negative two.
-/

@[expose] public section

namespace Neuna.Algebra.Examples.CollisionParity
open Neuna.CombinatorialMaps
open Neuna.Metrics
open Neuna.Representations
open Neuna.Clean

/-- Combine the evaluations of sibling states
by integer addition. -/
local instance : SmoothingAlgebra ℤ where
  star a b := a + b

/-- Integer addition is medial. -/
theorem addition_medial : Medial ℤ := by
  intro a b c d
  change (a + b) + (c + d) = (a + c) + (b + d)
  abel

/-- The contribution of a single crossing to
the primitive evaluation. -/
def localWeight
    (good : TraceSmoothing)
    (choice : Option TraceSmoothing) : ℤ :=
  match choice with
  | none => 1
  | some s => if s = good then 1 else -2

/-- The two smoothing alternatives have combined
weight negative one, independently of which
smoothing is compatible. -/
theorem localWeight_sum (good : TraceSmoothing) :
    localWeight good (some .adjacentA) +
    localWeight good (some .adjacentB) = -1 := by
  cases good <;> decide

variable {n : ℕ}

/-- The primitive evaluation is the product of
the local crossing weights. -/
def primitive
    (good : Fin n → TraceSmoothing)
    (s : Choice n) : ℤ :=
  ∏ i : Fin n, localWeight (good i) (s i)

/-- The completely unresolved state has weight one. -/
theorem primitive_root
    (good : Fin n → TraceSmoothing) :
    primitive good (fun _ => none) = 1 := by
  simp [primitive, localWeight]

/-- Factor the contribution of a single crossing
out of the primitive evaluation. -/
theorem primitive_factor
    (good : Fin n → TraceSmoothing)
    (s : Choice n)
    (i : Fin n) :
    primitive good s =
      localWeight (good i) (s i) *
        ∏ j ∈ Finset.univ.erase i,
          localWeight (good j) (s j) := by
  unfold primitive
  exact (Finset.mul_prod_erase _
    (fun j => localWeight (good j) (s j))
    (Finset.mem_univ i)).symm

/-- Smoothing an unresolved crossing multiplies
the primitive evaluation by its local weight. -/
theorem primitive_smooth
    (good : Fin n → TraceSmoothing)
    (s : Choice n)
    (i : Fin n)
    (t : TraceSmoothing)
    (hi : s i = none) :
    primitive good (smoothAt t i s) =
      localWeight (good i) (some t) * primitive good s := by
  rw [primitive_factor good (smoothAt t i s) i,
      primitive_factor good s i, hi]
  simp only [smoothAt, TraceCore.smooth,
    Function.update_self]
  rw [show localWeight (good i) none = 1 from rfl,
      one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- The combined evaluations of the two children
of an unresolved crossing negate the evaluation
of their parent. -/
theorem primitive_smooth_sum
    (good : Fin n → TraceSmoothing)
    (s : Choice n)
    (i : Fin n)
    (hi : s i = none) :
    primitive good (smoothAt .adjacentA i s) +
    primitive good (smoothAt .adjacentB i s) =
      -primitive good s := by
  rw [primitive_smooth good s i .adjacentA hi,
      primitive_smooth good s i .adjacentB hi,
      ← add_mul, localWeight_sum, neg_one_mul]

/-- Resolving an unresolved crossing negates
the primitive evaluation at that state. -/
theorem resolve_primitive
    (good : Fin n → TraceSmoothing)
    (s : Choice n)
    (i : Fin n)
    (hi : s i = none) :
    resolve
      (smoothAt .adjacentA i)
      (smoothAt .adjacentB i)
      (primitive good) s =
        -primitive good s := by
  exact primitive_smooth_sum good s i hi

/-- Evaluate the smoothing tree rooted at `s`
using the prescribed crossing order. -/
def treeEval
    (good : Fin n → TraceSmoothing)
    (xs : List (Fin n))
    (s : Choice n) : ℤ :=
  smoothOrder
    (fun _ => .adjacentA)
    (fun _ => .adjacentB)
    xs (primitive good) s

/-- Resolving the first crossing produces two
subtrees evaluated using the remaining crossings. -/
theorem treeEval_cons
    (good : Fin n → TraceSmoothing)
    (i : Fin n)
    (xs : List (Fin n))
    (s : Choice n) :
    treeEval good (i :: xs) s =
      treeEval good xs (smoothAt .adjacentA i s) +
      treeEval good xs (smoothAt .adjacentB i s) := by
  rfl

/-- Smoothing one crossing preserves all other
unresolved crossings in the remaining order. -/
theorem remaining_unresolved
    (s : Choice n)
    (i : Fin n)
    (t : TraceSmoothing)
    (xs : List (Fin n))
    (hi : i ∉ xs)
    (hu : ∀ j ∈ xs, s j = none) :
    ∀ j ∈ xs, smoothAt t i s j = none := by
  intro j hj
  have hne : j ≠ i := by
    intro heq
    subst j
    exact hi hj
  unfold smoothAt TraceCore.smooth
  rw [Function.update_of_ne hne]
  exact hu j hj

/-- Resolving a list of distinct unresolved crossings
negates the primitive evaluation once per crossing. -/
theorem treeEval_eq
    (good : Fin n → TraceSmoothing)
    (xs : List (Fin n))
    (s : Choice n)
    (hnd : xs.Nodup)
    (hu : ∀ i ∈ xs, s i = none) :
    treeEval good xs s =
      (-1 : ℤ) ^ xs.length * primitive good s := by
  induction xs generalizing s with
  | nil =>
    simp [treeEval, smoothOrder, applyOrder]
  | cons i xs ih =>
    obtain ⟨hi, hxs⟩ := List.nodup_cons.mp hnd
    have hiu : s i = none :=
      hu i (by simp)
    have hrest : ∀ j ∈ xs, s j = none :=
      fun j hj => hu j (List.mem_cons_of_mem i hj)
    have hA := remaining_unresolved
      s i .adjacentA xs hi hrest
    have hB := remaining_unresolved
      s i .adjacentB xs hi hrest
    rw [treeEval_cons]
    rw [ih _ hxs hA, ih _ hxs hB]
    rw [← mul_add, primitive_smooth_sum good s i hiu]
    rw [List.length_cons, pow_succ]
    ring

/-- The complete smoothing tree of an n-crossing
diagram evaluates to (-1)^n, independently of the
crossing order and compatible smoothing assignments. -/
theorem treeEval_root
    (good : Fin n → TraceSmoothing)
    (xs : List (Fin n))
    (hnd : xs.Nodup)
    (hlen : xs.length = n) :
    treeEval good xs (fun _ => none) =
      (-1 : ℤ) ^ n := by
  rw [treeEval_eq good xs (fun _ => none) hnd
    (by intros; rfl)]
  rw [primitive_root, hlen, mul_one]

/-- Evaluation in the canonical crossing order
depends only on the parity of the crossing count. -/
theorem treeEval_finRange
    (good : Fin n → TraceSmoothing) :
    treeEval good (List.finRange n) (fun _ => none) =
      (-1 : ℤ) ^ n := by
  apply treeEval_root
  · exact List.nodup_finRange n
  · simp

/-- Every crossing contributes either +1 or -1
to the writhe. -/
theorem crossingSignWeight_eq_one_or_neg_one
    (incoming : Dart n → Bool)
    (v : Fin n) :
    crossingSignWeight incoming v = 1 ∨
    crossingSignWeight incoming v = -1 := by
  unfold crossingSignWeight
  cases crossingSignFrom incoming v <;> decide

/-- The sum of crossing signs has the same
parity as the number of crossings summed. -/
theorem crossingSignSum_parity
    (incoming : Dart n → Bool)
    (xs : List (Fin n)) :
    (xs.map (crossingSignWeight incoming)).sum % 2 =
      (xs.length : ℤ) % 2 := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    rcases crossingSignWeight_eq_one_or_neg_one incoming v
      with h | h
    · omega
    · omega

/-- The writhe of a diagram has the same parity
as its crossing count. -/
theorem writhe_parity
    (incoming : Dart n → Bool) :
    writheOfCrossings incoming % 2 = (n : ℤ) % 2 := by
  unfold writheOfCrossings
  simpa using crossingSignSum_parity incoming (List.finRange n)

/-- An even twist preserves its argument.
An odd twist negates it. -/
def signAct (k x : ℤ) : ℤ :=
  if k % 2 = 0 then x else -x

/-- Zero twists preserve the evaluation. -/
theorem signAct_zero (x : ℤ) :
    signAct 0 x = x := by
  simp [signAct]

/-- Successive twists compose additively. -/
theorem signAct_add (a b x : ℤ) :
    signAct (a + b) x =
      signAct a (signAct b x) := by
  unfold signAct
  split_ifs <;> omega

/-- The additive action of integer twists on
integer evaluations by parity. -/
@[instance_reducible]
def signAction : AddAction ℤ ℤ where
  vadd := signAct
  zero_vadd := signAct_zero
  add_vadd := signAct_add


/-- For natural exponents, the parity action on
one agrees with exponentiation of negative one. -/
theorem signAct_nat (k : ℕ) :
    signAct (k : ℤ) 1 = (-1 : ℤ) ^ k := by
  induction k with
  | zero =>
    simp [signAct]
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k : ℤ) 1,
        signAct_add, ih, pow_succ]
    simp [signAct]

/-- The parity action of writhe on one agrees
with negative one raised to the crossing count. -/
theorem signAct_writhe
    (incoming : Dart n → Bool) :
    signAct (writheOfCrossings incoming) 1 =
      (-1 : ℤ) ^ n := by
  rw [← signAct_nat n]
  unfold signAct
  rw [writhe_parity incoming]

/-- The complete smoothing evaluation is the
writhe twist of the constant evaluation one. -/
theorem treeEval_eq_signAct
    (good : Fin n → TraceSmoothing)
    (incoming : Dart n → Bool) :
    treeEval good (List.finRange n) (fun _ => none) =
      signAct (writheOfCrossings incoming) 1 := by
  rw [treeEval_finRange, signAct_writhe]

/-- Oriented diagrams with arbitrary crossing counts. -/
abbrev ParityDiagram :=
  Σ n : ℕ, OrientedDiagram n

/-- Writhe of an oriented diagram with arbitrary
crossing count. -/
def diagramWrithe (D : ParityDiagram) : ℤ :=
  writheOfCrossings D.2.incoming

/-- The orientation-compatible smoothing assignment
of an oriented diagram. -/
def diagramGood (D : ParityDiagram) :
    Fin D.1 → TraceSmoothing :=
  fun v => TraceSmoothing.compatibleChoice
    (fun p => D.2.incoming (v, p))

/-- Evaluate the complete smoothing tree of an
oriented diagram using collision parity. -/
def diagramEval (D : ParityDiagram) : ℤ :=
  treeEval (diagramGood D)
    (List.finRange D.1) (fun _ => none)

section SignAction
variable {S : TraceSource n}
--local instance : AddAction ℤ ℤ := signAction

/-- Collision parity is the writhe twist of
the constant evaluation one. -/
theorem diagramEval_eq_twisted :
    diagramEval =
      @twisted ParityDiagram ℤ ℤ _ signAction
        diagramWrithe (fun _ => (1 : ℤ)) := by
  funext D
  exact treeEval_eq_signAct
    (diagramGood D) D.2.incoming

/-- Collision parity satisfies the twist law
for every relation on oriented diagrams. -/
theorem diagramEval_twistLaw
    (Move : ParityDiagram → ParityDiagram → Prop) :
    @TwistLaw ParityDiagram ℤ ℤ _ signAction
      Move diagramWrithe diagramEval := by
  rw [diagramEval_eq_twisted]
  exact @twisted_twistLaw ParityDiagram ℤ ℤ _ signAction
    Move diagramWrithe (fun _ => (1 : ℤ))
    (fun _ _ _ => rfl)

/-- Writhe normalization of collision parity
is the constant invariant one. -/
theorem diagramEval_normalized :
    @normalized ParityDiagram ℤ ℤ _ signAction
      diagramWrithe diagramEval =
      fun _ => (1 : ℤ) := by
  rw [diagramEval_eq_twisted]
  exact @normalized_twisted ParityDiagram ℤ ℤ _ signAction
    diagramWrithe (fun _ => (1 : ℤ))

end SignAction

/-- The smoothing-generated collision joints at
a single crossing, expressed in local port coordinates. -/
def localJointCount {n : ℕ} {S : TraceSource n}
    (T : LinkTrace S) (v : Fin n) : ℕ :=
  match T.choice v with
  | none => 0
  | some s =>
    (s.collisionPorts (fun p => S.incoming (v, p))).card

/-- Each crossing contributes either zero or
two smoothing-generated collision joints. -/
theorem localJointCount_zero_or_two
    (T : LinkTrace S) (v : Fin n) :
    localJointCount T v = 0 ∨
    localJointCount T v = 2 := by
  cases hv : T.choice v with
  | none =>
    simp [localJointCount, hv]
  | some s =>
    simp only [localJointCount, hv]
    rw [LinkTrace.local_collision_count (S := S) v s]
    split <;> simp

/-- The local weight is negative two raised to
half the local collision count. -/
theorem localWeight_eq_pow_localJointCount
    (T : LinkTrace S) (v : Fin n) :
    localWeight
      (TraceSmoothing.compatibleChoice
        (fun p => S.incoming (v, p)))
      (T.choice v) =
    (-2 : ℤ) ^ (localJointCount T v / 2) := by
  cases hv : T.choice v with
  | none =>
    simp [localWeight, localJointCount, hv]
  | some s =>
    simp only [localJointCount, hv]
    rw [LinkTrace.local_collision_count (S := S) v s]
    simp only [localWeight]
    split <;> norm_num

/-- Attach a crossing index to every port of
a joint expressed in local coordinates. -/
def liftJoint (v : Fin n) (J : Finset (ZMod 4)) :
    Finset (Dart n) :=
  J.image (fun p => (v, p))

/-- Lifting a local joint preserves its identity. -/
theorem liftJoint_injective (v : Fin n) :
    Function.Injective (liftJoint v) := by
  intro J K h
  have hp := congrArg
    (fun C : Finset (Dart n) => C.image Prod.snd) h
  simpa [liftJoint, Finset.image_image,
    Function.comp_def] using hp

/-- The collision joints at a single crossing,
expressed in global dart coordinates. -/
def jointsAt {n : ℕ} {S : TraceSource n}
    (T : LinkTrace S) (v : Fin n) :
    Finset (Finset (Dart n)) :=
  match T.choice v with
  | none => ∅
  | some s =>
    (s.collisionPorts (fun p => S.incoming (v, p))).image
      (liftJoint v)

/-- Expressing local collision joints in global
dart coordinates preserves their cardinality. -/
theorem jointsAt_card (T : LinkTrace S) (v : Fin n) :
    (jointsAt T v).card = localJointCount T v := by
  unfold jointsAt localJointCount
  cases T.choice v with
  | none => rfl
  | some s =>
    exact Finset.card_image_of_injective _
      (liftJoint_injective v)

/-- Every dart of a lifted joint belongs to
the crossing at which it was lifted. -/
theorem fst_eq_of_mem_liftJoint
    {v : Fin n}
    {J : Finset (ZMod 4)}
    {d : Dart n}
    (hd : d ∈ liftJoint v J) :
    d.1 = v := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd
  rfl

/-- Every dart of a collision joint at crossing
v has crossing index v. -/
theorem fst_eq_of_mem_jointsAt
    (T : LinkTrace S)
    {v : Fin n}
    {J : Finset (Dart n)}
    {d : Dart n}
    (hJ : J ∈ jointsAt T v)
    (hd : d ∈ J) :
    d.1 = v := by
    unfold jointsAt at hJ
    cases hv : T.choice v with
    | none =>
      simp [hv] at hJ
    | some s =>
      rw [hv] at hJ
      obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hJ
      exact fst_eq_of_mem_liftJoint hd

/-- Every collision joint at a crossing contains
at least one dart. -/
theorem nonempty_of_mem_jointsAt
    (T : LinkTrace S)
    {v : Fin n}
    {J : Finset (Dart n)}
    (hJ : J ∈ jointsAt T v) :
    J.Nonempty := by
  unfold jointsAt at hJ
  cases hv : T.choice v with
  | none =>
    simp [hv] at hJ
  | some s =>
    rw [hv] at hJ
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hJ
    unfold TraceSmoothing.collisionPorts at hK
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hK
    exact ⟨(v, p), Finset.mem_image.mpr
      ⟨p, by simp, rfl⟩⟩

/-- Distinct crossings contribute disjoint
sets of collision joints. -/
theorem jointsAt_disjoint
    (T : LinkTrace S)
    {v w : Fin n}
    (hne : v ≠ w) :
    Disjoint (jointsAt T v) (jointsAt T w) := by
  apply Finset.disjoint_left.mpr
  intro J hv hw
  obtain ⟨d, hd⟩ := nonempty_of_mem_jointsAt T hv
  have h₁ := fst_eq_of_mem_jointsAt T hv hd
  have h₂ := fst_eq_of_mem_jointsAt T hw hd
  exact hne (h₁.symm.trans h₂)

/-- A joint belongs to the local collision set
at crossing v exactly when it is generated by
a colliding dart at that crossing. -/
theorem mem_jointsAt_iff
    (T : LinkTrace S)
    (v : Fin n)
    (J : Finset (Dart n)) :
    J ∈ jointsAt T v ↔
      ∃ p : ZMod 4,
        T.CollisionAt (v, p) ∧
        {(v, p), T.localPairing (v, p)} = J := by
  cases hv : T.choice v with
  | none =>
    simp [jointsAt, hv, LinkTrace.CollisionAt,
      TraceCore.CollisionAt]
  | some s =>
    have hp (p : ZMod 4) :=
      T.localPairing_of_smoothed v p s hv
    have hc (p : ZMod 4) :
        T.CollisionAt (v, p) ↔
        S.incoming (v, s.port p) = S.incoming (v, p) := by
      change (T.choice v ≠ none ∧
        S.incoming (T.localPairing (v, p)) =
        S.incoming (v, p)) ↔ _
      simp [hv, hp]
    simp [jointsAt, hv, TraceSmoothing.collisionPorts,
      Finset.image_image, Function.comp_def,
      liftJoint, hc, hp]

/-- The global collision joints are exactly the
union of the collision joints at each crossing. -/
theorem collisionJoints_eq_biUnion (T : LinkTrace S) :
    T.collisionJoints = Finset.univ.biUnion (jointsAt T) := by
  unfold LinkTrace.collisionJoints
  ext J
  constructor
  · intro h
    obtain ⟨⟨v, p⟩, hd, rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_biUnion.mpr
    refine ⟨v, Finset.mem_univ v, ?_⟩
    apply (mem_jointsAt_iff T v _).mpr
    exact ⟨p, (Finset.mem_filter.mp hd).2, rfl⟩
  · intro h
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, hp, rfl⟩ := (mem_jointsAt_iff T v J).mp hv
    apply Finset.mem_image.mpr
    exact ⟨(v, p), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hp⟩, rfl⟩

/-- The total number of generated collision joints
is the sum of the local collision counts. -/
theorem collisionCount_eq_sum
    (T : LinkTrace S) :
    T.collisionCount =
      ∑ v : Fin n, localJointCount T v := by
  change T.collisionJoints.card = _
  rw [collisionJoints_eq_biUnion]
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl
      (fun v _ => jointsAt_card T v)
  · intro v _ w _ hne
    exact jointsAt_disjoint T hne

/-- The number of ghost circles: pairs of generated
collision joints sharing a crossing of origin. -/
def ghostCount {n : ℕ} {S : TraceSource n}
    (T : LinkTrace S) : ℕ :=
  ∑ v : Fin n, localJointCount T v / 2

/-- Each ghost circle accounts for exactly two
generated collision joints. -/
theorem collisionCount_eq_two_mul_ghostCount
    (T : LinkTrace S) :
    T.collisionCount = 2 * ghostCount T := by
  rw [collisionCount_eq_sum, ghostCount, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rcases localJointCount_zero_or_two T v with h | h
  · norm_num [h]
  · norm_num [h]

/-- The generated collision count is always even. -/
theorem collisionCount_even
    (T : LinkTrace S) :
    Even T.collisionCount := by
  exact ⟨ghostCount T, by
    rw [collisionCount_eq_two_mul_ghostCount, two_mul]⟩

/-- The collision parity primitive evaluated on
an actual link trace using its source orientation. -/
def tracePrimitive {n : ℕ} {S : TraceSource n}
    (T : LinkTrace S) : ℤ :=
  primitive (diagramGood ⟨n, S.diagram⟩) T.choice

/-- Each ghost circle contributes a factor of
negative two to the primitive evaluation. -/
theorem tracePrimitive_eq_pow_ghostCount
    {n : ℕ} {S : TraceSource n}
    (T : LinkTrace S) :
    tracePrimitive T = (-2 : ℤ) ^ ghostCount T := by
  unfold tracePrimitive primitive ghostCount
  calc
    _ = ∏ v : Fin n,
        (-2 : ℤ) ^ (localJointCount T v / 2) := by
      apply Finset.prod_congr rfl
      intro v _
      exact localWeight_eq_pow_localJointCount T v
    _ = _ := by
      have aux (s : Finset (Fin n)) :
          (∏ v ∈ s, (-2 : ℤ) ^ (localJointCount T v / 2)) =
          (-2 : ℤ) ^ (∑ v ∈ s, localJointCount T v / 2) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi,
              ih, pow_add]
      exact aux Finset.univ

/-- The ghost count is half the generated
collision count. -/
theorem ghostCount_eq_half_collisionCount
    (T : LinkTrace S) :
    ghostCount T = T.collisionCount / 2 := by
  have h := collisionCount_eq_two_mul_ghostCount T
  omega



/-- The collision parity primitive is negative two
raised to half the actual generated collision count. -/
theorem tracePrimitive_eq_pow_collisionCount
    (T : LinkTrace S) :
    tracePrimitive T =
      (-2 : ℤ) ^ (T.collisionCount / 2) := by
  rw [tracePrimitive_eq_pow_ghostCount,
      ghostCount_eq_half_collisionCount]

/-- A collision-free trace has primitive value one. -/
theorem tracePrimitive_of_zero
    (T : LinkTrace S)
    (h : T.collisionCount = 0) :
    tracePrimitive T = 1 := by
  rw [tracePrimitive_eq_pow_collisionCount, h]
  norm_num
/-- A trace with exactly two generated collisions
has primitive value negative two. -/
theorem tracePrimitive_of_two
    (T : LinkTrace S)
    (h : T.collisionCount = 2) :
    tracePrimitive T = -2 := by
  rw [tracePrimitive_eq_pow_collisionCount, h]
  norm_num

/-- Collision parity distinguishes a two-collision
trace from a collision-free trace, even across
different source diagrams. -/
theorem tracePrimitive_ne_of_two_of_zero
    {m : ℕ} {S' : TraceSource m}
    (T : LinkTrace S)
    (U : LinkTrace S')
    (hT : T.collisionCount = 2)
    (hU : U.collisionCount = 0) :
    tracePrimitive T ≠ tracePrimitive U := by
  rw [tracePrimitive_of_two T hT,
      tracePrimitive_of_zero U hU]
  norm_num


end Neuna.Algebra.Examples.CollisionParity
