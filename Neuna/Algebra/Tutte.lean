module

public import Neuna.Algebra.Medial

/-!
# Restricted mediality and smoothing-order independence

## Motivation

Let `X` be a smoothing algebra with binary operation
`⋆`, and let `S` be a space of smoothing states.

Given two families of state transformations A and B,
indexed by crossings, define resolution operators on
evaluations F : S → X by

    Rᵢ(F)(s) = F(Aᵢ(s)) ⋆ F(Bᵢ(s)).

A primitive evaluation p : S → X supplies the values
at the leaves of a resolution tree. Internal values
are obtained by repeated application of the smoothing
operation.

A fundamental requirement is that the resulting
evaluation be independent of the order in which
crossings are resolved.

## Universal mediality

A smoothing algebra is medial when

    (a ⋆ b) ⋆ (c ⋆ d) = (a ⋆ c) ⋆ (b ⋆ d)

for every quadruple of elements of X.

Provided state transformations at distinct indices
commute, mediality implies that the resolution
operators commute. Consequently, every primitive
evaluation is independent of resolution order.

Conversely, universal order independence on binary
smoothing choices implies mediality. Two crossings
and an arbitrary assignment of four primitive values
suffice to recover the medial identity.

See `medial_iff_universalOrderIndependent` in
`Neuna.Algebra.Smoothing`.

## Restricted mediality

A particular primitive evaluation may realize only
a proper subset of the quadruples in X⁴.

Fix the state transformations A and B and a primitive
evaluation p. A quadruple is realizable when it occurs
as the four evaluations beneath two distinct
resolutions followed by a common sequence of
subsequent resolutions.

Allowing an arbitrary subsequent resolution sequence
is essential. The four values may themselves be the
evaluations of nontrivial subtrees.

Restricted mediality requires the medial identity
only on these realizable quadruples.

## The orbit of a primitive evaluation

The orbit of p consists of all evaluation functions
obtained by applying finite sequences of resolution
operators to p, including the empty sequence.

Order independence at p is equivalent to pairwise
commutativity of the resolution operators on this
orbit.

Under the geometric commutation hypotheses, this is
equivalent to restricted mediality.

The principal result of this module is
`restrictedMedial_iff_orderIndependent`.

## Strength of the hypotheses

Universal mediality implies restricted mediality.

The converse fails. Boolean NAND is nonmedial, but
its resolution operators commute on the orbit of
the two-crossing XOR primitive evaluation.

See `Neuna.Algebra.Examples.NonMedial`.

Thus the admissibility of a smoothing operation may
depend on its interaction with the primitive
evaluation.

## Scope

The definitions in this module quantify over
arbitrary finite resolution lists, including repeated
indices, and arbitrary initial states.

Further restrictions are possible when considering
only unresolved crossings, complete smoothing
sequences, geometrically realizable states, or
particular families of diagrams.

Order independence alone does not establish
Reidemeister invariance.

## Related work

Niebrzydowski and Przytycki introduce Tutte magmas
through independence of edge-processing order for
signed graphs with prescribed initial values.

The present development gives an abstract
characterization of order independence for binary
resolution systems with a fixed primitive evaluation.

See:

Maciej Niebrzydowski and Józef H. Przytycki,
"Entropic magmas, their homology and related
invariants of links and graphs",
Algebraic & Geometric Topology 13 (2013),
3223–3243, particularly Theorem 3.1 and
Definition 4.1.

DOI 10.2140/agt.2013.13.3223
-/

@[expose] public section

namespace Neuna.Algebra

variable {I S X : Type*} [SmoothingAlgebra X]

/-- A quadruple is realizable if it occurs as the
four evaluations beneath two distinct resolutions
with a common subsequent resolution order. -/
def Realizable
    (A B : I → S → S)
    (p : S → X)
    (a b c d : X) : Prop :=
  ∃ (i j : I) (s : S) (xs : List I),
    i ≠ j ∧
    let F := applyOrder
      (fun k => resolve (A k) (B k)) xs p
    a = F (A j (A i s)) ∧
    b = F (B j (A i s)) ∧
    c = F (A j (B i s)) ∧
    d = F (B j (B i s))

/-- The medial identity holds on every realizable
quadruple. -/
def RestrictedMedial
    (A B : I → S → S)
    (p : S → X) : Prop :=
  ∀ a b c d : X,
    Realizable A B p a b c d →
    MedialAt a b c d

/-- Every medial smoothing algebra satisfies
mediality on realizable quadruples. -/
theorem Medial.restrictedMedial
    (hmed : Medial X)
    (A B : I → S → S)
    (p : S → X) :
    RestrictedMedial A B p := by
  intro a b c d _
  exact hmed a b c d

/-- At a fixed state and evaluation, exchanging two
resolutions preserves the result exactly when the
corresponding quadruple satisfies the medial identity. -/
theorem resolve_swap_iff_medialAt
    {A B C D : S → S}
    (hAC : Function.Commute A C)
    (hAD : Function.Commute A D)
    (hBC : Function.Commute B C)
    (hBD : Function.Commute B D)
    (F : S → X)
    (s : S) :
    resolve A B (resolve C D F) s =
      resolve C D (resolve A B F) s ↔
    MedialAt
      (F (C (A s)))
      (F (D (A s)))
      (F (C (B s)))
      (F (D (B s))) := by
  simp only [resolve, MedialAt]
  rw [hAC s, hAD s, hBC s, hBD s]

/-- For pairwise commuting state transformations
at distinct indices, restricted mediality is
necessary and sufficient for order independence. -/
theorem restrictedMedial_iff_orderIndependent
    (A B : I → S → S)
    (hAA : ∀ i j, i ≠ j → Function.Commute (A i) (A j))
    (hAB : ∀ i j, i ≠ j → Function.Commute (A i) (B j))
    (hBB : ∀ i j, i ≠ j → Function.Commute (B i) (B j))
    (p : S → X) :
    RestrictedMedial A B p ↔
    OrderIndependent
      (fun i => resolve (A i) (B i)) p := by
  rw [orderIndependent_iff_commuteOnOrbit]
  constructor
  · intro hm i j xs
    by_cases hij : i = j
    · subst j
      rfl
    · funext s
      apply (resolve_swap_iff_medialAt
        (hAA i j hij)
        (hAB i j hij)
        (hAB j i (Ne.symm hij)).symm
        (hBB i j hij) _ s).mpr
      apply hm
      exact ⟨i, j, s, xs, hij, rfl, rfl, rfl, rfl⟩
  · intro hc a b c d hr
    obtain ⟨i, j, s, xs, hij, ha, hb, hc', hd⟩ := hr
    rw [ha, hb, hc', hd]
    apply (resolve_swap_iff_medialAt
      (hAA i j hij)
      (hAB i j hij)
      (hAB j i hij.symm).symm
      (hBB i j hij) _ s).mp
    exact congrFun (hc i j xs) s

end Neuna.Algebra
