/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.Core

/-!
# FRED measures on a bare smoothing choice

Everything about the fuel and the leaf condition that can be stated from a choice alone, with no
source in sight. The link and tangle layers delegate here, exactly as `Trace/Link.lean` and
`Trace/Tangle.lean` delegate their pairing and collision work to `Trace/Core.lean`.

The measure is the number of crossings still unsmoothed. It drops by exactly one per smoothing
(`unsmoothed_smooth`) and vanishes exactly at `Complete` (`complete_of_unsmoothed_zero`), which is
what lets `Neuna.FRED.buildAux_fold_of_decreasing` conclude that every leaf of a built tree is
fully smoothed.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.FRED.Fuel

open Neuna.Representations

variable {n : ℕ}

/-- Number of crossings of this choice that are still unsmoothed. -/
def unsmoothed (c : Choice n) : ℕ := (Finset.univ.filter (fun v => c v = none)).card

/-- The untouched choice leaves every crossing unsmoothed, so the measure is the crossing count. -/
theorem unsmoothed_none : unsmoothed (fun _ => none : Choice n) = n := by
  simp [unsmoothed]

/-- Smoothing one crossing leaves exactly one crossing fewer unsmoothed. -/
theorem unsmoothed_smooth (c : Choice n) (v : Fin n) (s : TraceSmoothing)
    (hv : c v = none) : unsmoothed (TraceCore.smooth c v s) = unsmoothed c - 1 := by
  have hset : (Finset.univ.filter (fun w => TraceCore.smooth c v s w = none))
      = (Finset.univ.filter (fun w => c w = none)).erase v := by
    ext w
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  rw [unsmoothed, hset]
  exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)

/-- Nothing left unsmoothed means every crossing has been resolved. -/
theorem complete_of_unsmoothed_zero (c : Choice n) (h : unsmoothed c = 0) :
    TraceCore.Complete c := by
  intro v
  by_contra hv
  have hmem : v ∈ Finset.univ.filter (fun w => c w = none) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simpa using hv⟩
  have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
  rw [unsmoothed] at h
  omega

end Neuna.FRED.Fuel
