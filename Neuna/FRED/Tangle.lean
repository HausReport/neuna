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
# FRED over tangle traces

The tangle instance: nodes hold `TangleTrace`s of one decorated disk, the crossing order is the
least unsmoothed interior crossing, and the statistics are the counts of the partial trace —
strands, graphs, generated collision joints, and free-circle classifications. Open strands end at
boundary pseudo-vertices, which the trace layer already accounts for, so nothing here
distinguishes boundary from closed components. `Obs.collisions` excludes inherited source-circle
words, and the three circle categories need not cover unknown or absent senses.

The crossing order is a priority list of interior crossing indices, exactly as in the link layer:
`splitTangle` resolves the first index still unsmoothed, skips out-of-range indices and resolved
crossings, and falls back to the least unsmoothed crossing; `FRED`'s default order is `List.range`
of the crossing count.

As in the link layer, the input is the trace (`TangleTrace S`) rather than the decorated source
`S`, because `Smoothable`'s `τ` and `σ` are `outParam`: instance search has to recover them from
the first argument, and a bare `Tangle n m` does not determine which trace type is meant. The
fuel and leaf condition are `Neuna.FRED.Fuel`'s, and the validity argument is
`Neuna.FRED.buildAux_fold_of_decreasing`; this module only supplies the split and the counts.
-/

@[expose] public section

namespace Neuna.FRED.Tangle

open Neuna.Representations

variable {n m : ℕ} {S : Tangle n m}

/-- Number of interior crossings of this trace that are still unsmoothed. -/
abbrev unsmoothed (T : TangleTrace S) : ℕ := Fuel.unsmoothed T.choice

/-- Read the observations of one partial tangle trace. -/
def observe (T : TangleTrace S) : Obs :=
  ⟨T.strandComponentCount, T.graphComponentCount, T.collisionCount,
    Neuna.Representations.tangleFreeCircleSenseCount T true,
    Neuna.Representations.tangleFreeCircleCollisionCount T,
    Neuna.Representations.tangleFreeCircleSenseCount T false⟩

/-- Split at one interior crossing, both ways, `A` first.

`A` and `B` here are the bracket's weights, so which joint is first depends on the crossing: under
an overpass on ports `0`/`2` it is `adjacentA`, under one on `1`/`3` it is `adjacentB`. The tree
enumerates the same states either way -- what the assignment decides is which branch is called `A`,
and that is what the node addresses and the choice columns print. -/
def splitAt (T : TangleTrace S) (v : Fin n) (hv : T.choice v = none) :
    TangleTrace S × TangleTrace S :=
  (T.smooth v (.a (T.overChoice v)) hv, T.smooth v (.b (T.overChoice v)) hv)

/-- Resolve the least unsmoothed interior crossing, `A` first (in the sense of `splitAt`): the
fallback when an order runs out.

The `else` branch is unreachable while the fuel stays equal to `unsmoothed`, which
`leaves_complete` establishes; splitting needs a total function because `Smoothable.split`
carries no precondition. -/
def splitLeast (T : TangleTrace S) : TangleTrace S × TangleTrace S :=
  if h : (Finset.univ.filter (fun v => T.choice v = none)).Nonempty then
    let v := (Finset.univ.filter (fun v => T.choice v = none)).min' h
    splitAt T v (by
      have hv' := Finset.min'_mem (Finset.univ.filter (fun v => T.choice v = none)) h
      simpa using (Finset.mem_filter.mp hv').2)
  else (T, T)

/-- Resolve crossings in `order`'s priority: the first index whose crossing is still unsmoothed,
`A` first. Out-of-range indices and crossings already resolved are skipped, so any list of `Nat`s
is accepted; an exhausted list falls back to the least unsmoothed crossing. -/
def splitTangle : List Nat → TangleTrace S → TangleTrace S × TangleTrace S
  | [], T => splitLeast T
  | i :: rest, T =>
    if hin : i < n then
      if hnone : T.choice ⟨i, hin⟩ = none then splitAt T ⟨i, hin⟩ hnone
      else splitTangle rest T
    else splitTangle rest T

/-- The tangle instance: a trace in, traces held on the nodes, observations as statistics. -/
instance instSmoothableTangle (S : Tangle n m) :
    Smoothable (TangleTrace S) (TangleTrace S) Obs where
  toTrace T := T
  crossingCount T := unsmoothed T
  split := splitTangle
  statistics _ T := observe T

/-- The diagram at the root has every interior crossing unsmoothed. -/
theorem unsmoothed_root (S : Tangle n m) : unsmoothed (TangleTrace.root S) = n :=
  Fuel.unsmoothed_none

/-- The tree over a tangle is perfect, with the crossing count as its height. -/
theorem perfect (S : Tangle n m) : Perfect n (FRED (TangleTrace.root S)) := by
  have h : Perfect (unsmoothed (TangleTrace.root S)) (FRED (TangleTrace.root S)) :=
    @fred_perfect (TangleTrace S) (TangleTrace S) Obs (instSmoothableTangle S)
      (TangleTrace.root S)
  rwa [unsmoothed_root] at h

/-- Resolving one more crossing leaves exactly one crossing fewer unsmoothed. -/
theorem unsmoothed_smooth (T : TangleTrace S) (v : Fin n) (s : TraceSmoothing)
    (hv : T.choice v = none) : unsmoothed (T.smooth v s hv) = unsmoothed T - 1 :=
  Fuel.unsmoothed_smooth T.choice v s hv

/-- The fallback split leaves both children with one fewer crossing to resolve. -/
theorem unsmoothed_splitLeast (T : TangleTrace S) :
    unsmoothed (splitLeast T).1 = unsmoothed T - 1 ∧
    unsmoothed (splitLeast T).2 = unsmoothed T - 1 := by
  by_cases h : (Finset.univ.filter (fun v => T.choice v = none)).Nonempty
  · have hv : T.choice ((Finset.univ.filter (fun v => T.choice v = none)).min' h) = none := by
      have hv' := Finset.min'_mem (Finset.univ.filter (fun v => T.choice v = none)) h
      simpa using (Finset.mem_filter.mp hv').2
    simp only [splitLeast, h, splitAt]
    exact ⟨unsmoothed_smooth T _ _ hv, unsmoothed_smooth T _ _ hv⟩
  · have hzero : unsmoothed T = 0 := by
      rw [unsmoothed, Fuel.unsmoothed, Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    simp only [splitLeast, h]
    simp [hzero]

/-- Any order leaves both children with one fewer crossing to resolve. -/
theorem unsmoothed_split (order : List Nat) (T : TangleTrace S) :
    unsmoothed (splitTangle order T).1 = unsmoothed T - 1 ∧
    unsmoothed (splitTangle order T).2 = unsmoothed T - 1 := by
  induction order generalizing T with
  | nil => exact unsmoothed_splitLeast T
  | cons i rest ih =>
    by_cases hin : i < n
    · by_cases hnone : T.choice ⟨i, hin⟩ = none
      · simp only [splitTangle, dite_eq_left hin, dite_eq_left hnone, splitAt]
        exact ⟨unsmoothed_smooth T _ _ hnone, unsmoothed_smooth T _ _ hnone⟩
      · simp only [splitTangle, dite_eq_left hin, dite_eq_right hnone]
        exact ih T
    · simp only [splitTangle, dite_eq_right hin]
      exact ih T

/-- A trace with nothing left unsmoothed is complete. -/
theorem complete_of_unsmoothed_zero (T : TangleTrace S) (h : unsmoothed T = 0) : T.Complete :=
  Fuel.complete_of_unsmoothed_zero T.choice h

/-- Every leaf of the FRED tree over a tangle holds a completely smoothed trace. -/
theorem leaves_complete (S : Tangle n m) :
    (FRED (TangleTrace.root S)).fold (fun nd => nd.trace.Complete) (fun _ l r => l ∧ r) := by
  change (FRED.buildAux (TangleTrace.root S) (List.range (unsmoothed (TangleTrace.root S)))
      (unsmoothed (TangleTrace.root S)) {} (TangleTrace.root S)).fold
      (fun nd => nd.trace.Complete) (fun _ l r => l ∧ r)
  exact buildAux_fold_of_decreasing (s := instSmoothableTangle S)
    (step := fun order T => unsmoothed_split order T)
    (base := fun T h => complete_of_unsmoothed_zero T h)
    (TangleTrace.root S) _ _ _ _ rfl

end Neuna.FRED.Tangle
