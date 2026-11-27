/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Tactic.Ring

/-!
# Executable sparse Laurent polynomials over the integers

Terms are stored in strictly decreasing exponent order, with no zero coefficients.
A proof field enforces this invariant, so structural equality is canonical equality.
Arithmetic uses exact integers and finite lists; the Mathlib interpretation is
noncomputable and used only for specifications/proofs, never runtime evaluation.
The bridge theorems concern arithmetic, independently of knot-theoretic correctness.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna
namespace LaurentInternal

/-- Canonical sparse storage: strictly descending exponents and nonzero coefficients. -/
def Canonical (ts : List (Int × Int)) : Prop :=
  ts.Pairwise (fun a b => b.1 < a.1) ∧ ∀ t ∈ ts, t.2 ≠ 0

/-- Insert a term into canonical storage, merging its coefficient and deleting cancellations. -/
def insertTerm (e c : Int) : List (Int × Int) → List (Int × Int)
  | [] => if c = 0 then [] else [(e, c)]
  | (f, d) :: rest =>
    if c = 0 then (f, d) :: rest
    else if f < e then (e, c) :: (f, d) :: rest
    else if e = f then
      if c + d = 0 then rest else (e, c + d) :: rest
    else (f, d) :: insertTerm e c rest

/-- Insertion introduces no new exponent other than the exponent being inserted. -/
theorem mem_insertTerm {e c : Int} {ts : List (Int × Int)} {t : Int × Int}
    (h : t ∈ insertTerm e c ts) : t.1 = e ∨ t ∈ ts := by
  induction ts with
  | nil =>
    simp only [insertTerm] at h
    split at h
    · simp at h
    · simp only [List.mem_singleton] at h
      exact Or.inl (congrArg Prod.fst h)
  | cons head rest ih =>
    rcases head with ⟨f, d⟩
    simp only [insertTerm] at h
    split at h
    · exact Or.inr h
    · split at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr h
      · split at h
        · split at h
          · exact Or.inr (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inl (congrArg Prod.fst h)
            · exact Or.inr (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr (List.mem_cons.mpr (Or.inl h))
          · rcases ih h with he | hr
            · exact Or.inl he
            · exact Or.inr (List.mem_cons_of_mem _ hr)

/-- Inserting and combining a term preserves descending order and absence of zero terms. -/
theorem canonical_insertTerm (e c : Int) {ts : List (Int × Int)}
    (h : Canonical ts) : Canonical (insertTerm e c ts) := by
  induction ts with
  | nil =>
    simp only [insertTerm]
    split <;> simp_all [Canonical]
  | cons head rest ih =>
    rcases head with ⟨f, d⟩
    rcases h with ⟨hp, hz⟩
    rcases List.pairwise_cons.mp hp with ⟨hlt, hrest⟩
    have hd : d ≠ 0 := hz _ (List.mem_cons_self)
    have hr : Canonical rest := ⟨hrest, fun t ht => hz t (List.mem_cons_of_mem _ ht)⟩
    simp only [insertTerm]
    split
    · exact ⟨hp, hz⟩
    · rename_i hc
      split
      · rename_i hfe
        refine ⟨List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hfe
          · exact lt_trans (hlt t ht) hfe
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hc
          · exact hz t ht
      · rename_i hfe
        split
        · rename_i hef
          split
          · exact hr
          · rename_i hsum
            refine ⟨List.pairwise_cons.mpr ⟨?_, hrest⟩, ?_⟩
            · intro t ht
              simpa [hef] using hlt t ht
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · exact hsum
              · exact hr.2 t ht
        · rename_i hef
          have hir := ih hr
          refine ⟨List.pairwise_cons.mpr ⟨?_, hir.1⟩, ?_⟩
          · intro t ht
            rcases mem_insertTerm ht with he | ht
            · change t.1 < f
              omega
            · exact hlt t ht
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hd
            · exact hir.2 t ht

/-- Normalize an arbitrary finite term list by canonical insertion, combining duplicates. -/
def normalizeTerms : List (Int × Int) → List (Int × Int)
  | [] => []
  | (e, c) :: rest => insertTerm e c (normalizeTerms rest)

/-- Normalization always produces canonical storage, including on arbitrary raw input. -/
theorem canonical_normalizeTerms (ts : List (Int × Int)) : Canonical (normalizeTerms ts) := by
  induction ts with
  | nil => simp [normalizeTerms, Canonical]
  | cons t rest ih => exact canonical_insertTerm t.1 t.2 ih

/--
Checked exponent mapping on raw terms, failing before construction if any exponent is refused.
-/
def reindexTerms? (f : Int → Option Int) :
    List (Int × Int) → Option (List (Int × Int))
  | [] => some []
  | (e, c) :: rest => match f e with
    | none => none
    | some n => match reindexTerms? f rest with
      | none => none
      | some ts => some ((n, c) :: ts)

/--
Successful raw reindexing preserves every coefficient and applies the supplied
map at every original term. The accompanying domain fact excludes silent use
of the fallback zero in the total specification.
-/
theorem reindexTerms_spec {f : Int → Option Int} {ts us : List (Int × Int)}
    (h : reindexTerms? f ts = some us) :
    us = ts.map (fun (e, c) => ((f e).getD 0, c)) ∧
      ∀ t ∈ ts, (f t.1).isSome = true := by
  induction ts generalizing us with
  | nil => simpa [reindexTerms?] using h
  | cons t rest ih =>
    rcases t with ⟨e, c⟩
    cases he : f e with
    | none => simp [reindexTerms?, he] at h
    | some n =>
      cases hr : reindexTerms? f rest with
      | none => simp [reindexTerms?, he, hr] at h
      | some xs =>
        simp only [reindexTerms?, he, hr, Option.some.injEq] at h
        subst us
        rcases ih hr with ⟨rfl, hd⟩
        exact ⟨by simp [he], by simpa [he] using hd⟩

/-- Interpret an arbitrary term list in Mathlib, summing all duplicate exponents. -/
noncomputable def interpretTerms : List (Int × Int) → _root_.LaurentPolynomial Int
  | [] => 0
  | (e, c) :: rest => LaurentPolynomial.C c * LaurentPolynomial.T e + interpretTerms rest

/-- Canonical insertion preserves the represented Laurent polynomial on all raw term lists. -/
theorem interpret_insertTerm (e c : Int) (ts : List (Int × Int)) :
    interpretTerms (insertTerm e c ts) =
      LaurentPolynomial.C c * LaurentPolynomial.T e + interpretTerms ts := by
  induction ts with
  | nil =>
    by_cases hc : c = 0 <;> simp [insertTerm, interpretTerms, hc]
  | cons t rest ih =>
    rcases t with ⟨f, d⟩
    by_cases hc : c = 0
    · simp [insertTerm, interpretTerms, hc]
    · by_cases hfe : f < e
      · simp [insertTerm, interpretTerms, hc, hfe]
      · by_cases hef : e = f
        · subst f
          by_cases hsum : c + d = 0
          · simp only [insertTerm, hc, hfe, hsum, ite_false, ite_true]
            calc
              interpretTerms rest =
                  LaurentPolynomial.C (c + d) * LaurentPolynomial.T e +
                    interpretTerms rest := by simp [hsum]
              _ = _ := by simp [interpretTerms, map_add, add_mul, add_assoc]
          · simp [insertTerm, interpretTerms, hc, hsum, map_add, add_mul, add_assoc]
        · simp only [insertTerm, hc, hfe, hef, ite_false, interpretTerms, ih]
          ring

/-- Normalizing storage changes no coefficients; this is an arithmetic preservation theorem. -/
theorem interpret_normalizeTerms (ts : List (Int × Int)) :
    interpretTerms (normalizeTerms ts) = interpretTerms ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨e, c⟩
    simp only [normalizeTerms, interpret_insertTerm, interpretTerms, ih]

/-- Concatenating raw lists represents addition, whether or not the inputs are canonical. -/
theorem interpret_append (ts us : List (Int × Int)) :
    interpretTerms (ts ++ us) = interpretTerms ts + interpretTerms us := by
  induction ts with
  | nil => simp [interpretTerms]
  | cons t rest ih =>
    rcases t with ⟨e, c⟩
    simp [interpretTerms, ih, add_assoc]

/-- Simultaneous exponent translation and coefficient scaling represents monomial multiplication. -/
theorem interpret_map (k c : Int) (ts : List (Int × Int)) :
    interpretTerms (ts.map fun (e, d) => (k + e, c * d)) =
      (LaurentPolynomial.C c * LaurentPolynomial.T k) * interpretTerms ts := by
  induction ts with
  | nil => simp [interpretTerms]
  | cons t rest ih =>
    rcases t with ⟨e, d⟩
    simp only [List.map_cons, interpretTerms, ih, map_mul, LaurentPolynomial.T_add]
    ring

/-- Finite convolution of raw lists represents Mathlib Laurent-polynomial multiplication. -/
theorem interpret_convolution (ts us : List (Int × Int)) :
    interpretTerms (ts.flatMap fun (e, c) => us.map fun (f, d) => (e + f, c * d)) =
      interpretTerms ts * interpretTerms us := by
  induction ts with
  | nil => simp [interpretTerms]
  | cons t rest ih =>
    rcases t with ⟨e, c⟩
    simp only [List.flatMap_cons, interpret_append, interpret_map, ih, interpretTerms]
    ring

end LaurentInternal

/--
An exact finite Laurent polynomial with integer exponents and coefficients.
The stored terms are canonical; no floating point, symbolic expression trees,
or machine-sized exponent limits enter the representation.
-/
structure SparseLaurent where
  /-- Nonzero `(exponent, coefficient)` terms in strictly decreasing exponent order. -/
  terms : List (Int × Int)
  /-- Proof that the stored terms satisfy the canonical representation invariant. -/
  canonical : LaurentInternal.Canonical terms
  deriving Repr, DecidableEq

namespace SparseLaurent

/-- Combine arbitrary finite terms into a canonical polynomial, removing zero coefficients. -/
def ofTerms (ts : List (Int × Int)) : SparseLaurent :=
  ⟨LaurentInternal.normalizeTerms ts, LaurentInternal.canonical_normalizeTerms ts⟩

/-- The zero polynomial, represented by the empty term list. -/
def zero : SparseLaurent := ofTerms []

/-- A single monomial `c A^e`, or zero when its coefficient vanishes. -/
def monomial (e c : Int) : SparseLaurent := ofTerms [(e, c)]

/-- The constant polynomial one. -/
def one : SparseLaurent := monomial 0 1

/-- Add by merging coefficients at equal exponents and removing cancellations. -/
def add (p q : SparseLaurent) : SparseLaurent := ofTerms (p.terms ++ q.terms)

/-- Multiply by `A^k`, allowing negative shifts without introducing negative powers of a ring. -/
def shift (k : Int) (p : SparseLaurent) : SparseLaurent :=
  ofTerms (p.terms.map fun (e, c) => (e + k, c))

/-- Multiply every coefficient by the integer `k`, removing zeros. -/
def scale (k : Int) (p : SparseLaurent) : SparseLaurent :=
  ofTerms (p.terms.map fun (e, c) => (e, k * c))

/-- Negate every coefficient, retaining canonical exponent ordering. -/
def neg (p : SparseLaurent) : SparseLaurent := scale (-1) p

/-- Subtract by coefficientwise addition with the negated second operand. -/
def sub (p q : SparseLaurent) : SparseLaurent := add p (neg q)

/-- Multiply by finite convolution: exponents add and coefficients multiply. -/
def mul (p q : SparseLaurent) : SparseLaurent :=
  ofTerms (p.terms.flatMap fun (e, c) => q.terms.map fun (f, d) => (e + f, c * d))

/-- Natural-number powers, with exponent zero returning one even for the zero polynomial. -/
def pow (p : SparseLaurent) : Nat → SparseLaurent
  | 0 => one
  | n + 1 => mul (pow p n) p

/-- Standard zero notation for the canonical empty representation. -/
instance : Zero SparseLaurent := ⟨zero⟩

/-- Standard one notation for the constant unit polynomial. -/
instance : One SparseLaurent := ⟨one⟩

/-- Standard addition notation, implemented by exact canonical coefficient collection. -/
instance : Add SparseLaurent := ⟨add⟩

/-- Standard multiplication notation, implemented by exact finite convolution. -/
instance : Mul SparseLaurent := ⟨mul⟩

/-- Standard negation notation, negating coefficients rather than exponents. -/
instance : Neg SparseLaurent := ⟨neg⟩

/-- Standard subtraction notation, with cancellation to canonical zero. -/
instance : Sub SparseLaurent := ⟨sub⟩

/-- Natural exponent notation; negative variable powers are represented by monomials instead. -/
instance : Pow SparseLaurent Nat := ⟨pow⟩

/-- Read an integer coefficient, returning zero for exponents outside the finite support. -/
def coeff (p : SparseLaurent) (e : Int) : Int :=
  ((p.terms.find? fun t => t.1 == e).map Prod.snd).getD 0

/-- Sum a finite list of polynomials using exact canonical addition. -/
def sum : List SparseLaurent → SparseLaurent
  | [] => zero
  | p :: rest => add p (sum rest)

/-- Mathlib semantics; noncomputability is confined to this specification/proof layer. -/
noncomputable def toMathlib (p : SparseLaurent) : _root_.LaurentPolynomial Int :=
  LaurentInternal.interpretTerms p.terms

/-- Constructing a canonical polynomial preserves the sum of all supplied raw terms. -/
theorem toMathlib_ofTerms (ts : List (Int × Int)) :
    (ofTerms ts).toMathlib = LaurentInternal.interpretTerms ts :=
  LaurentInternal.interpret_normalizeTerms ts

/-- The executable empty representation denotes the mathematical zero polynomial. -/
@[simp] theorem toMathlib_zero : zero.toMathlib = 0 := by
  rw [zero, toMathlib_ofTerms]; rfl

/-- A monomial denotes its integer coefficient times the signed power of the variable. -/
@[simp] theorem toMathlib_monomial (e c : Int) :
    (monomial e c).toMathlib = LaurentPolynomial.C c * LaurentPolynomial.T e := by
  simp [monomial, toMathlib_ofTerms, LaurentInternal.interpretTerms]

/-- The executable unit denotes Mathlib's multiplicative unit. -/
@[simp] theorem toMathlib_one : one.toMathlib = 1 := by
  simp [one]

/-- Canonical executable addition agrees with addition in Mathlib's Laurent ring. -/
theorem toMathlib_add (p q : SparseLaurent) :
    (add p q).toMathlib = p.toMathlib + q.toMathlib := by
  exact (toMathlib_ofTerms _).trans (LaurentInternal.interpret_append _ _)

/-- Exact convolution agrees with multiplication in Mathlib's Laurent ring. -/
theorem toMathlib_mul (p q : SparseLaurent) :
    (mul p q).toMathlib = p.toMathlib * q.toMathlib := by
  exact (toMathlib_ofTerms _).trans (LaurentInternal.interpret_convolution _ _)

/-- Exponent translation denotes multiplication by the unit monomial `A^k`. -/
theorem toMathlib_shift (k : Int) (p : SparseLaurent) :
    (shift k p).toMathlib = LaurentPolynomial.T k * p.toMathlib := by
  rw [shift, toMathlib_ofTerms]
  simpa [Int.add_comm, toMathlib] using LaurentInternal.interpret_map k 1 p.terms

/-- Coefficient scaling denotes multiplication by a constant Laurent polynomial. -/
theorem toMathlib_scale (k : Int) (p : SparseLaurent) :
    (scale k p).toMathlib = LaurentPolynomial.C k * p.toMathlib := by
  rw [scale, toMathlib_ofTerms]
  simpa [toMathlib] using LaurentInternal.interpret_map 0 k p.terms

/-- Executable negation agrees with additive inverse, rather than exponent inversion. -/
theorem toMathlib_neg (p : SparseLaurent) : (neg p).toMathlib = -p.toMathlib := by
  simp [neg, toMathlib_scale]

/-- Executable subtraction agrees with subtraction in the Laurent ring. -/
theorem toMathlib_sub (p q : SparseLaurent) :
    (sub p q).toMathlib = p.toMathlib - q.toMathlib := by
  simp [sub, toMathlib_add, toMathlib_neg, sub_eq_add_neg]

/-- Natural powers computed by repeated convolution agree with mathematical powers. -/
theorem toMathlib_pow (p : SparseLaurent) (n : Nat) :
    (pow p n).toMathlib = p.toMathlib ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, toMathlib_mul, ih, pow_succ]

/-- Executable finite summation agrees with summation of the interpreted polynomials. -/
theorem toMathlib_sum (ps : List SparseLaurent) :
    (sum ps).toMathlib = (ps.map toMathlib).sum := by
  induction ps with
  | nil => simp [sum]
  | cons p rest ih => simp [sum, toMathlib_add, ih]

/-- Reindex every exponent through a checked partial map, canonically merging any collisions. -/
def reindex? (f : Int → Option Int) (p : SparseLaurent) : Option SparseLaurent :=
  match LaurentInternal.reindexTerms? f p.terms with
  | none => none
  | some ts => some (ofTerms ts)

/--
Successful checked reindexing denotes exactly the mapped monomial sum, with
all original exponents in the map's domain. Canonicalization may combine
collisions, but never drops their contributions to the mathematical value.
-/
theorem reindex_spec {f : Int → Option Int} {p q : SparseLaurent}
    (h : reindex? f p = some q) :
    q.toMathlib = LaurentInternal.interpretTerms
      (p.terms.map fun (e, c) => ((f e).getD 0, c)) ∧
      ∀ t ∈ p.terms, (f t.1).isSome = true := by
  unfold reindex? at h
  cases hr : LaurentInternal.reindexTerms? f p.terms with
  | none => simp [hr] at h
  | some ts =>
    simp only [hr, Option.some.injEq] at h
    subst q
    rcases LaurentInternal.reindexTerms_spec hr with ⟨rfl, hd⟩
    exact ⟨toMathlib_ofTerms _, hd⟩

/--
Render nonzero terms using a caller-supplied power notation; exponent zero uses an empty
suffix.
-/
def formatWith (power : Int → String) (p : SparseLaurent) : String := Id.run do
  let mut output := ""
  for (e, c) in p.terms do
    let body := if e = 0 then toString c.natAbs else
      (if c.natAbs = 1 then "" else toString c.natAbs ++ "*") ++ power e
    let signText := if output.isEmpty then (if c < 0 then "-" else "")
      else if c < 0 then " - " else " + "
    output := output ++ signText ++ body
  return if output.isEmpty then "0" else output

/--
Print canonical terms in decreasing exponent order, using `A` unless another variable is
supplied.
-/
def format (p : SparseLaurent) (symbol : String := "A") : String :=
  formatWith (fun e => if e = 1 then symbol else symbol ++ "^(" ++ toString e ++ ")") p

end SparseLaurent
end Neuna
