/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Bracket.Smoothing
public import Neuna.Knots.Unknot
public import Neuna.Knots.Unlink

/-! Kernel-checked concrete smoothing regressions, independent of Python. -/

@[expose] public section

namespace Examples.SmoothingExamples
open Neuna
open Neuna.Representations Neuna.Bracket

def positiveCurl : Diagram := [[⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩]]
def negativeCurl : Diagram := [[⟨1, .over, .negative⟩, ⟨1, .under, .negative⟩]]

theorem positive_a : aSmoothing? positiveCurl 1 = some (unlink 2) := by decide
theorem positive_b : bSmoothing? positiveCurl 1 = some unknot := by decide
theorem negative_a : aSmoothing? negativeCurl 1 = some unknot := by decide
theorem negative_b : bSmoothing? negativeCurl 1 = some (unlink 2) := by decide

def positiveIntercomponent : Diagram :=
  [[⟨1, .over, .positive⟩, ⟨2, .over, .positive⟩, ⟨3, .over, .negative⟩],
   [⟨1, .under, .positive⟩, ⟨2, .under, .positive⟩, ⟨3, .under, .negative⟩]]
def negativeIntercomponent : Diagram :=
  [[⟨1, .over, .negative⟩, ⟨2, .over, .positive⟩, ⟨3, .over, .negative⟩],
   [⟨1, .under, .negative⟩, ⟨2, .under, .positive⟩, ⟨3, .under, .negative⟩]]
def mergedPreserved : Diagram :=
  [[⟨2, .over, .positive⟩, ⟨3, .over, .negative⟩,
    ⟨2, .under, .positive⟩, ⟨3, .under, .negative⟩]]
def mergedReversed : Diagram :=
  [[⟨2, .over, .negative⟩, ⟨3, .over, .positive⟩,
    ⟨3, .under, .positive⟩, ⟨2, .under, .negative⟩]]

theorem positive_intercomponent_a :
    smooth? positiveIntercomponent 1 .a = some mergedPreserved := by decide
theorem positive_intercomponent_b :
    smooth? positiveIntercomponent 1 .b = some mergedReversed := by decide
theorem negative_intercomponent_a :
    smooth? negativeIntercomponent 1 .a = some mergedReversed := by decide
theorem negative_intercomponent_b :
    smooth? negativeIntercomponent 1 .b = some mergedPreserved := by decide

def specifiedNegative : Component :=
  [⟨1, .over, .negative⟩, ⟨2, .over, .positive⟩, ⟨1, .under, .negative⟩,
   ⟨3, .over, .negative⟩, ⟨2, .under, .positive⟩, ⟨3, .under, .negative⟩]
def specifiedResult : Diagram :=
  [[⟨2, .over, .negative⟩, ⟨3, .under, .negative⟩,
    ⟨2, .under, .negative⟩, ⟨3, .over, .negative⟩]]

/-- Crossing 2 reverses once; crossing 3 reverses twice. -/
theorem specified_sign_parity :
    smooth? [specifiedNegative] 1 .a = some specifiedResult := by decide

theorem every_cyclic_start :
    ∀ i : Fin 6, smooth? [specifiedNegative.rotate i.val] 1 .a =
      some specifiedResult := by decide

def globalParity : Diagram :=
  [[], [⟨1, .over, .negative⟩, ⟨1, .under, .negative⟩,
        ⟨2, .over, .positive⟩, ⟨3, .over, .negative⟩, ⟨3, .under, .negative⟩],
   [], [⟨2, .under, .positive⟩],
   [⟨4, .over, .positive⟩, ⟨4, .under, .positive⟩]]

/-- Both visits of 2 flip, both visits of 3 retain signs, and 4 is unchanged. -/
theorem correction_reaches_unaffected_component :
    smooth? globalParity 1 .a = some
      [[], [⟨2, .over, .negative⟩, ⟨3, .under, .negative⟩, ⟨3, .over, .negative⟩],
       [], [⟨2, .under, .negative⟩],
       [⟨4, .over, .positive⟩, ⟨4, .under, .positive⟩]] := by decide

theorem empty_components_keep_their_positions :
    smooth? [[], [⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩], []] 1 .a =
      some (unlink 4) := by decide

theorem intercomponent_placement :
    smooth? [[], [⟨1, .over, .positive⟩, ⟨2, .over, .positive⟩, ⟨3, .over, .negative⟩],
             [], [⟨1, .under, .positive⟩, ⟨2, .under, .positive⟩, ⟨3, .under, .negative⟩], []]
      1 .b = some
        [[], [⟨2, .over, .negative⟩, ⟨3, .over, .positive⟩,
              ⟨3, .under, .positive⟩, ⟨2, .under, .negative⟩], [], []] := by decide

theorem sparse_labels :
    smooth? [[⟨50, .over, .positive⟩, ⟨9, .over, .negative⟩,
              ⟨50, .under, .positive⟩, ⟨9, .under, .negative⟩]] 50 .a =
      some [[⟨9, .under, .negative⟩], [⟨9, .over, .negative⟩]] := by decide

theorem highest_last_crossing_history :
    smoothState? ⟨[[⟨8, .over, .positive⟩, ⟨8, .under, .positive⟩]], 8⟩ 8 .a =
      some ⟨unlink 2, 8⟩ := by decide

theorem reserved_history_above_present_labels :
    smoothState? ⟨negativeCurl, 100⟩ 1 .a = some ⟨unknot, 100⟩ := by decide

theorem bad_history : smoothState? ⟨positiveCurl, 0⟩ 1 .a = none := by decide
theorem missing_crossing : smooth? positiveCurl 2 .a = none := by decide
theorem missing_in_gap :
    smooth? [[⟨50, .over, .positive⟩, ⟨50, .under, .positive⟩]] 1 .b = none := by decide
theorem zero_target : smooth? positiveCurl 0 .b = none := by decide
theorem no_components : smooth? [] 1 .a = none := by decide
theorem crossingless_input : smooth? (unlink 3) 1 .a = none := by decide
theorem zero_label :
    smooth? [[⟨0, .over, .positive⟩, ⟨0, .under, .positive⟩]] 0 .a = none := by decide
theorem incomplete_crossing : smooth? [[⟨1, .over, .positive⟩]] 1 .a = none := by decide
theorem excessive_visits :
    smooth? [[⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩,
              ⟨1, .over, .positive⟩]] 1 .a = none := by decide
theorem duplicate_overpasses :
    smooth? [[⟨1, .over, .positive⟩, ⟨1, .over, .positive⟩]] 1 .a = none := by decide
theorem mismatched_signs :
    smooth? [[⟨1, .over, .positive⟩, ⟨1, .under, .negative⟩]] 1 .a = none := by decide
theorem unrelated_malformed_crossing :
    smooth? [[⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩,
              ⟨2, .over, .positive⟩]] 1 .a = none := by decide

end Examples.SmoothingExamples
