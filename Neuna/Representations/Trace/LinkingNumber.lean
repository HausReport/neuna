/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.Link
public import Neuna.Metrics.Linking
public import Neuna.Representations.Tangle.Components
public import Neuna.Representations.GaussDart.Equivalence

/-!
# The linking number of a link or a tangle

One function, `linkingNumberOf`, taking any of the four inputs:

* `LinkDiagram` — `GaussDart.LinkDiagram`, the sigma of an oriented diagram;
* `LinkTrace` — `LinkTrace S`, a partially smoothed link;
* `TangleTrace` — `TangleTrace S`, a partially smoothed tangle;
* `TangleDiagram` — `Tangle n m`, the decorated disk. There is no separate `TangleDiagram` name in
  the library; the tangle diagram is the `Tangle` structure itself, which is what the fourth
  instance takes.

A tangle's linking number is defined to be `0`; a link's is whatever the inner function computes.

## Why there is a class

Lean needs the parameter's type to decide which case it is, and the four types do not share a
supertype, so the dispatch is a one-method class with one instance per case. Reading it as an `if`:
the tangle instances are the branch that sets the number to zero, the link instances are the branch
that calls the inner function.

## The inner function

`linkLinkingNumber` reports the linking number of the *original* link, so it is the same at every
node of a smoothing tree and does not depend on which crossings have been resolved. It is the total
over unordered pairs of distinct components, by `Neuna.Metrics.totalLinkingNumber`.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Representations

open Neuna.Clean

/-- The linking number of a link trace: that of the original link it traces. The trace argument is
irrelevant by construction — the linking number belongs to the link, not to a smoothing state. -/
def linkLinkingNumber {n : ℕ} {S : TraceSource n} (_T : LinkTrace S) : ℤ :=
  Neuna.Metrics.totalLinkingNumber S.toOrientedDiagram

/-- The four shapes we smooth, each with a linking number. -/
class HasLinkingNumber (τ : Type) where
  /-- The linking number of one input. -/
  value : τ → ℤ

/-- A tangle trace: `0`. -/
instance instTangleTrace {n m : ℕ} {S : Tangle n m} : HasLinkingNumber (TangleTrace S) :=
  ⟨fun _ => 0⟩

/-- A tangle diagram (`Tangle n m`): `0`. -/
instance instTangleDiagram {n m : ℕ} : HasLinkingNumber (Tangle n m) :=
  ⟨fun _ => 0⟩

/-- A link trace: the inner function's answer. -/
instance instLinkTrace {n : ℕ} {S : TraceSource n} : HasLinkingNumber (LinkTrace S) :=
  ⟨linkLinkingNumber⟩

/-- A link diagram: the inner function's answer, on its root trace. -/
instance instLinkDiagram : HasLinkingNumber GaussDart.LinkDiagram :=
  ⟨fun A => linkLinkingNumber (LinkTrace.root (TraceSource.ofOrientedDiagram A.val.2))⟩

/-- The linking number of a link or a tangle. Zero for a tangle, the inner function's answer for a
link. -/
def linkingNumberOf {τ : Type} [HasLinkingNumber τ] (x : τ) : ℤ := HasLinkingNumber.value x

end Neuna.Representations
