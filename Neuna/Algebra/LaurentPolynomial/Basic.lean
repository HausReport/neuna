/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Mathlib.Data.List.Defs

/-!
# Executable sparse Laurent arithmetic

Canonical storage uses strictly descending integer exponents with nonzero integer
coefficients. Proof fields enforce these invariants. Arithmetic and formatting
are executable and use exact integers; this module does not import Mathlib's
Laurent-polynomial theory or ring tactic.

The structural preservation lemmas here justify the runtime representation.
Import `Neuna.Algebra.LaurentPolynomial.Mathlib` for the noncomputable interpretation and
arithmetic-refinement theorems, or `Neuna.Algebra.LaurentPolynomial` for both layers.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Algebra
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
          · exact Int.lt_trans (hlt t ht) hfe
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

/-- Reindex every exponent through a checked partial map, canonically merging any collisions. -/
def reindex? (f : Int → Option Int) (p : SparseLaurent) : Option SparseLaurent :=
  match LaurentInternal.reindexTerms? f p.terms with
  | none => none
  | some ts => some (ofTerms ts)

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
end Neuna.Algebra
