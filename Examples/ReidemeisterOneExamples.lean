/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.ReidemeisterOne
public import Neuna.Knots

/-! Kernel-checked edge cases for the reductive R1 algorithm. -/

@[expose] public section

namespace Examples.ReidemeisterOneExamples
open Neuna
open Neuna.Representations

theorem remove_positive_over_under :
    removeR1? [[⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩]] 1 =
      some unknot := by decide

theorem remove_positive_under_over :
    removeR1? [[⟨1, .under, .positive⟩, ⟨1, .over, .positive⟩]] 1 =
      some unknot := by decide

theorem remove_negative_over_under :
    removeR1? [[⟨1, .over, .negative⟩, ⟨1, .under, .negative⟩]] 1 =
      some unknot := by decide

theorem remove_negative_under_over :
    removeR1? [[⟨1, .under, .negative⟩, ⟨1, .over, .negative⟩]] 1 =
      some unknot := by decide

theorem remove_wraparound_curl :
    removeR1? [[⟨1, .over, .negative⟩, ⟨2, .under, .positive⟩,
                ⟨2, .over, .positive⟩, ⟨1, .under, .negative⟩]] 1 =
      some [[⟨2, .over, .positive⟩, ⟨2, .under, .positive⟩]] := by decide

theorem remove_preserves_empty_components :
    removeR1? [[], [⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩], []] 1 =
      some (unlink 3) := by decide

theorem refuse_missing_crossing : removeR1? unknot 1 = none := by decide

theorem refuse_intercomponent_crossing : removeR1? hopf 1 = none := by decide

theorem refuse_nonadjacent_crossing : removeR1? trefoilRight 1 = none := by decide

/-- Ω1a on the unknot: a positive curl is inserted with the next free label. -/
theorem add_positive_curl_unknot :
    addR1? unknot 0 0 .positive =
      some [[⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩]] := by decide

/-- Ω1b on the unknot: the same insertion with the negative sign. -/
theorem add_negative_curl_unknot :
    addR1? unknot 0 0 .negative =
      some [[⟨1, .over, .negative⟩, ⟨1, .under, .negative⟩]] := by decide

/-- The two signs differ only in the recorded crossing sign, so Ω1a and Ω1b are not
the same insertion. -/
theorem add_positive_ne_add_negative :
    addR1? unknot 0 0 .positive ≠ addR1? unknot 0 0 .negative := by decide

/-- Round trip: removing the curl that Ω1a inserted returns the unknot. -/
theorem add_then_remove_positive_curl :
    removeR1? [[⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩]] 1 = some unknot := by
  decide

/-- Round trip for Ω1b. -/
theorem add_then_remove_negative_curl :
    removeR1? [[⟨1, .over, .negative⟩, ⟨1, .under, .negative⟩]] 1 = some unknot := by
  decide

/-- Insertion refuses an absent component slot. -/
theorem add_refuses_missing_component : addR1? unknot 1 0 .positive = none := by decide

/-- Insertion refuses a position past the end of the component. -/
theorem add_refuses_past_end : addR1? unknot 0 1 .positive = none := by decide

end Examples.ReidemeisterOneExamples
