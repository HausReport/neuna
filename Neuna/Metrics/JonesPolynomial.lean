/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Metrics.KauffmanBracket
public import Neuna.Metrics.Writhe

/-!
# Writhe normalization and the Jones polynomial

First form `f_D(A) = (-A^3)^(-writhe D) * bracket(D)`. The sign is
`(-1)^writhe` and the exponent shift is `-3*writhe`, including negative writhe.
The usual substitution is `t = A^(-4)`. Since links may have half-integral
`t` exponents, store the result in integer powers of `q = sqrt(t) = A^(-2)`.
An `A` exponent `e` becomes a `q` exponent `-e/2`, with exact divisibility checked.

These functions implement the convention and exact variable conversion. They do
not prove geometric R1/R2/R3 invariance or supply a planar-realizability test.
The documented positive curl has bracket `-A^3` and normalizes to one.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Metrics
open Neuna.Representations Neuna.Bracket Neuna.Algebra

/-- Integer sign `(-1)^w`, computed by parity for positive and negative writhe alike. -/
def writheNormalizationSign (w : Int) : Int := if w % 2 = 0 then 1 else -1

/-- Apply `(-A^3)^(-w)` to a bracket polynomial using exact coefficient scaling and a shift. -/
def normalizeBracket (w : Int) (p : SparseLaurent) : SparseLaurent :=
  SparseLaurent.scale (writheNormalizationSign w) (SparseLaurent.shift (-3 * w) p)

/--
The executable writhe normalization has the specified Laurent-ring meaning.
This proves the algebraic scaling/shift formula, not invariance under moves.
The parity sign avoids incorrectly using natural powers for negative writhe.
-/
theorem normalizeBracket_spec (w : Int) (p : SparseLaurent) :
    (normalizeBracket w p).toMathlib =
      LaurentPolynomial.C (writheNormalizationSign w) *
        (LaurentPolynomial.T (-3 * w) * p.toMathlib) := by
  rw [normalizeBracket, SparseLaurent.toMathlib_scale, SparseLaurent.toMathlib_shift]

/--
Compute the writhe-normalized bracket in `A`, rejecting the same inputs as the bracket
evaluator.
-/
def normalizedBracket? (D : Diagram) : Except String SparseLaurent := do
  let p ← kauffmanBracket? D
  return normalizeBracket (writhe D) p

/--
A Jones polynomial stored in integer powers of `q = sqrt(t)`, not powers of `t`.
This accommodates oriented links with half-integral `t` exponents. Its constructor
is raw algebraic data, not a certificate of geometric invariance or realizability.
-/
structure JonesPolynomial where
  /-- Canonical integer coefficients indexed by powers of `q = t^(1/2)`. -/
  inSqrtT : SparseLaurent
  deriving Repr, DecidableEq

/--
Convert a normalized `A` polynomial by the exact substitution `q = A^(-2)`.
Reject odd `A` exponents rather than rounding or silently discarding terms.
Cancellation is already handled by canonical storage before the check.
-/
def jonesFromNormalized? (p : SparseLaurent) : Except String JonesPolynomial :=
  match p.reindex? (fun e => if e % 2 = 0 then some (-(e / 2)) else none) with
  | none => .error "normalized bracket has an odd A exponent; cannot represent it in sqrt(t)"
  | some q => .ok ⟨q⟩

/--
Successful Jones conversion uses precisely exponent `-e/2` for every term,
with every original exponent even. This proves the exact variable substitution
without rounding; it does not prove topological invariance of the input.
-/
theorem jonesFromNormalized_spec {p : SparseLaurent} {j : JonesPolynomial}
    (h : jonesFromNormalized? p = .ok j) :
    (∀ t ∈ p.terms, t.1 % 2 = 0) ∧
      j.inSqrtT.toMathlib = LaurentInternal.interpretTerms
        (p.terms.map fun (e, c) => (-(e / 2), c)) := by
  unfold jonesFromNormalized? at h
  cases hr : p.reindex? (fun e => if e % 2 = 0 then some (-(e / 2)) else none) with
  | none => rw [hr] at h; simp at h
  | some q =>
    simp only [hr, Except.ok.injEq] at h
    subst j
    rcases SparseLaurent.reindex_spec hr with ⟨heq, hd⟩
    have even : ∀ t ∈ p.terms, t.1 % 2 = 0 := by
      intro t ht
      have := hd t ht
      split at this
      · assumption
      · cases this
    refine ⟨even, heq.trans ?_⟩
    congr 1
    apply List.map_congr_left
    intro t ht
    simp [even t ht]

/--
Compute the Jones convention `V_D(t) = f_D(t^(-1/4))`, returning exact powers
of `sqrt(t)`. Invalid diagrams, failed full smoothing, or incompatible exponent
parity return errors. General geometric invariance remains a separate proof goal.
-/
def jonesPolynomial? (D : Diagram) : Except String JonesPolynomial := do
  jonesFromNormalized? (← normalizedBracket? D)

/-- Render using explicit integral or half-integral powers of `t`, without floating point. -/
def JonesPolynomial.format (p : JonesPolynomial) : String :=
  p.inSqrtT.formatWith fun e =>
    if e % 2 = 0 then
      let n := e / 2
      if n = 1 then "t" else "t^(" ++ toString n ++ ")"
    else "t^(" ++ toString e ++ "/2)"

end Neuna.Metrics
