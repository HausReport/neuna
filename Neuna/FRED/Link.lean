/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Build
public import Neuna.FRED.Fuel
public import Neuna.FRED.Observations
public import Neuna.Representations.Trace.Counts

/-!
# FRED over link traces

The link instance: nodes hold `LinkTrace`s, the crossing order is the least unsmoothed crossing,
and the statistics count strands, graphs, generated collision joints, and classified free
circles. Inherited word lengths are separate from `Obs.collisions`; unknown or absent senses
need not enter any of the three circle categories.

## Why the input is a trace, not a source

`Smoothable` has `τ` and `σ` as `outParam`, so instance search must recover them from the
instance's first argument alone. `LinkTrace S` is the smallest type that determines the whole
instance, and it loses nothing: `LinkTrace.originalSource` returns the source again, so
`statistics` can still read the diagram. A tree over a link is therefore `FRED (root S)`.

## Crossing order

`splitLink` reads a priority list of crossing indices: it resolves the first index whose crossing
is still unsmoothed, skips indices out of range and crossings already resolved, and falls back to
the least unsmoothed crossing when the list runs out. `FRED` supplies `List.range` of the crossing
count by default, so the default schedule is least-index-first; passing a permutation gives the
Python harness's `smoothingTree(diagram, order)`.

## Delegation

The fuel and the leaf condition are stated once, for a bare choice, in `Neuna.FRED.Fuel`; the
generic validity argument is `Neuna.FRED.buildAux_fold_of_decreasing`. This module only says which
choice a trace holds and which counts a link node reports. The root of the tree is
`LinkTrace.IsDiagram` and its leaves are `Complete`, so a `fold` reads the diagram at one end and
the fully smoothed state at the other.
-/

@[expose] public section

namespace Neuna.FRED.Link

open Neuna.Representations

variable {n : ℕ} {S : TraceSource n}

/-- Number of crossings of this trace that are still unsmoothed. -/
abbrev unsmoothed (T : LinkTrace S) : ℕ := Fuel.unsmoothed T.choice

/-- Read the observations of one partial link trace. -/
def observe (T : LinkTrace S) : Obs :=
  ⟨T.strandComponentCount, T.graphComponentCount, T.collisionCount,
    Neuna.Representations.freeCircleSenseCount T true,
    Neuna.Representations.freeCircleCollisionCount T,
    Neuna.Representations.freeCircleSenseCount T false⟩

/-- Split at one crossing, both ways, `A` first. -/
def splitAt (T : LinkTrace S) (v : Fin n) (hv : T.choice v = none) :
    LinkTrace S × LinkTrace S :=
  (T.smooth v .adjacentA hv, T.smooth v .adjacentB hv)

/-- Resolve the least unsmoothed crossing, `A` first: the fallback when an order runs out.

The `else` branch is unreachable while the fuel stays equal to `unsmoothed`, which
`leaves_complete` establishes; splitting needs a total function because `Smoothable.split`
carries no precondition. -/
def splitLeast (T : LinkTrace S) : LinkTrace S × LinkTrace S :=
  if h : (Finset.univ.filter (fun v => T.choice v = none)).Nonempty then
    let v := (Finset.univ.filter (fun v => T.choice v = none)).min' h
    splitAt T v (by
      have hv' := Finset.min'_mem (Finset.univ.filter (fun v => T.choice v = none)) h
      simpa using (Finset.mem_filter.mp hv').2)
  else (T, T)

/-- Resolve crossings in `order`'s priority: the first index whose crossing is still unsmoothed,
`A` first. Out-of-range indices and crossings already resolved are skipped, so any list of `Nat`s
is accepted; an exhausted list falls back to the least unsmoothed crossing. -/
def splitLink : List Nat → LinkTrace S → LinkTrace S × LinkTrace S
  | [], T => splitLeast T
  | i :: rest, T =>
    if hin : i < n then
      if hnone : T.choice ⟨i, hin⟩ = none then splitAt T ⟨i, hin⟩ hnone
      else splitLink rest T
    else splitLink rest T

/-- The link instance: a trace in, traces held on the nodes, observations as statistics. -/
instance instSmoothableLink (S : TraceSource n) :
    Smoothable (LinkTrace S) (LinkTrace S) Obs where
  toTrace T := T
  crossingCount T := unsmoothed T
  split := splitLink
  statistics _ T := observe T

/-- The diagram at the root has every crossing unsmoothed, so the fuel is the crossing count. -/
theorem unsmoothed_root (S : TraceSource n) : unsmoothed (LinkTrace.root S) = n :=
  Fuel.unsmoothed_none

/-- The tree over a link is perfect, with the crossing count as its height. -/
theorem perfect (S : TraceSource n) : Perfect n (FRED (LinkTrace.root S)) := by
  have h : Perfect (unsmoothed (LinkTrace.root S)) (FRED (LinkTrace.root S)) :=
    @fred_perfect (LinkTrace S) (LinkTrace S) Obs (instSmoothableLink S) (LinkTrace.root S)
  rwa [unsmoothed_root] at h

/-- Resolving one more crossing leaves exactly one crossing fewer unsmoothed. -/
theorem unsmoothed_smooth (T : LinkTrace S) (v : Fin n) (s : TraceSmoothing)
    (hv : T.choice v = none) : unsmoothed (T.smooth v s hv) = unsmoothed T - 1 :=
  Fuel.unsmoothed_smooth T.choice v s hv

/-- The fallback split leaves both children with one fewer crossing to resolve. -/
theorem unsmoothed_splitLeast (T : LinkTrace S) :
    unsmoothed (splitLeast T).1 = unsmoothed T - 1 ∧
    unsmoothed (splitLeast T).2 = unsmoothed T - 1 := by
  by_cases h : (Finset.univ.filter (fun v => T.choice v = none)).Nonempty
  · have hv : T.choice ((Finset.univ.filter (fun v => T.choice v = none)).min' h) = none := by
      have hv' := Finset.min'_mem (Finset.univ.filter (fun v => T.choice v = none)) h
      simpa using (Finset.mem_filter.mp hv').2
    simp only [splitLeast, h]
    exact ⟨unsmoothed_smooth T _ .adjacentA hv, unsmoothed_smooth T _ .adjacentB hv⟩
  · have hzero : unsmoothed T = 0 := by
      rw [unsmoothed, Fuel.unsmoothed, Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    simp only [splitLeast, h]
    simp [hzero]

/-- Any order leaves both children with one fewer crossing to resolve. -/
theorem unsmoothed_split (order : List Nat) (T : LinkTrace S) :
    unsmoothed (splitLink order T).1 = unsmoothed T - 1 ∧
    unsmoothed (splitLink order T).2 = unsmoothed T - 1 := by
  induction order generalizing T with
  | nil => exact unsmoothed_splitLeast T
  | cons i rest ih =>
    by_cases hin : i < n
    · by_cases hnone : T.choice ⟨i, hin⟩ = none
      · simp only [splitLink, dite_eq_left hin, dite_eq_left hnone]
        exact ⟨unsmoothed_smooth T _ .adjacentA hnone, unsmoothed_smooth T _ .adjacentB hnone⟩
      · simp only [splitLink, dite_eq_left hin, dite_eq_right hnone]
        exact ih T
    · simp only [splitLink, dite_eq_right hin]
      exact ih T

/-- A trace with nothing left unsmoothed is complete. -/
theorem complete_of_unsmoothed_zero (T : LinkTrace S) (h : unsmoothed T = 0) : T.Complete :=
  Fuel.complete_of_unsmoothed_zero T.choice h

/-- Every leaf of the FRED tree over a link holds a completely smoothed trace. -/
theorem leaves_complete (S : TraceSource n) :
    (FRED (LinkTrace.root S)).fold (fun nd => nd.trace.Complete) (fun _ l r => l ∧ r) := by
  change (FRED.buildAux (LinkTrace.root S) (List.range (unsmoothed (LinkTrace.root S)))
      (unsmoothed (LinkTrace.root S)) {} (LinkTrace.root S)).fold
      (fun nd => nd.trace.Complete) (fun _ l r => l ∧ r)
  exact buildAux_fold_of_decreasing (s := instSmoothableLink S)
    (step := fun order T => unsmoothed_split order T)
    (base := fun T h => complete_of_unsmoothed_zero T h)
    (LinkTrace.root S) _ _ _ _ rfl

end Neuna.FRED.Link
