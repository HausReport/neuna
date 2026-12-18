/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Algebra.LaurentPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring

/-!
# Mathlib semantics and arithmetic refinement for sparse Laurent polynomials

Interpret executable sparse terms in Mathlib's integer-coefficient Laurent ring.
The interpretation is noncomputable and belongs only to specifications and proofs;
runtime algorithms remain in `Neuna.Algebra.LaurentPolynomial.Basic`.

The theorems show that normalization, arithmetic, summation, and checked exponent
mapping preserve the specified mathematical value. They are algebraic refinement
results, independent of smoothing correctness or geometric knot invariance.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Algebra
namespace LaurentInternal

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

namespace SparseLaurent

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

end SparseLaurent
end Neuna.Algebra
