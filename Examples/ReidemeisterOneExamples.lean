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

end Examples.ReidemeisterOneExamples
