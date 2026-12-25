/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussCode

/-!
# Concrete Gauss-code regressions

These kernel-checked fixtures exercise sparse labels, overpass priority,
underpass fallback, cyclic starts, and malformed crossings. Each result covers
its displayed finite data. In particular, the all-rotations fixture is not a
general cyclic-invariance theorem. General preservation proofs belong to
`Neuna.Representations.GaussCode`; named knot codes belong to `Neuna.Knots`.
-/

set_option linter.missingDocs true

public section

namespace Tests.GaussCode
open Neuna
open Neuna.Representations

/--
Regression showing that sparse labels 4 and 9 survive a specific rotation
without being compressed to consecutive labels. The statement is a concrete
code equality; general preservation of encounters is proved separately.
-/
theorem normalize_preserves_original_labels :
    normalize [[⟨9, .over, .positive⟩, ⟨9, .under, .positive⟩,
                ⟨4, .over, .negative⟩, ⟨4, .under, .negative⟩]] =
              [[⟨4, .over, .negative⟩, ⟨4, .under, .negative⟩,
                ⟨9, .over, .positive⟩, ⟨9, .under, .positive⟩]] := by decide

/--
Regression fixing the overpass-first convention even when an underpass has
a smaller label. It checks this fixture, rather than a universal theorem
characterizing `componentStart`.
-/
theorem normalize_prefers_overpass_to_smaller_underpass :
    normalize [[⟨1, .under, .positive⟩, ⟨2, .over, .positive⟩],
               [⟨1, .over, .positive⟩, ⟨2, .under, .positive⟩]] =
              [[⟨2, .over, .positive⟩, ⟨1, .under, .positive⟩],
               [⟨1, .over, .positive⟩, ⟨2, .under, .positive⟩]] := by decide

/--
Regression for the minimum-underpass fallback on a component lacking overpasses.
It covers the displayed two-component code, not every fallback case.
-/
theorem normalize_all_underpasses :
    normalize [[⟨9, .under, .positive⟩, ⟨3, .under, .negative⟩],
               [⟨9, .over, .positive⟩, ⟨3, .over, .negative⟩]] =
              [[⟨3, .under, .negative⟩, ⟨9, .under, .positive⟩],
               [⟨3, .over, .negative⟩, ⟨9, .over, .positive⟩]] := by decide

/--
Kernel-check the same normalized result for all four cyclic starts of one
specific component. The finite quantifier covers exactly this fixture; it
is not a general theorem of cyclic invariance for every component or diagram.
-/
theorem normalize_all_rotations_example :
    ∀ i : Fin 4,
      normalize [([⟨9, .over, .positive⟩, ⟨9, .under, .positive⟩,
                    ⟨4, .over, .negative⟩, ⟨4, .under, .negative⟩] : Component).rotate i.val] =
        [[⟨4, .over, .negative⟩, ⟨4, .under, .negative⟩,
          ⟨9, .over, .positive⟩, ⟨9, .under, .positive⟩]] := by decide

/--
Reject the displayed single-visit crossing because the structural mate and
multiplicity requirements fail. This checks a malformed fixture, not completeness
of a geometric rejection criterion.
-/
theorem one_visit_not_wellFormed :
    ¬ WellFormed [[⟨1, .over, .positive⟩]] := by
  simp [WellFormed, encounters, Encounter.mate, Strand.other]

/--
Reject the displayed opposite-strand visits with inconsistent signs.
This checks the shared-sign contract on one fixture and makes no geometric claim.
-/
theorem mismatched_signs_not_wellFormed :
    ¬ WellFormed [[⟨1, .over, .positive⟩, ⟨1, .under, .negative⟩]] := by
  simp [WellFormed, encounters, Encounter.mate, Strand.other]

/--
Mirroring twice returns the displayed fixture. This is a concrete instance of the
general involution theorem, kept as a kernel-checked regression.
-/
theorem mirror_involution_test :
    mirror (mirror [[⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩]]) =
      [[⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩]] := by decide

/--
Reversing twice returns the displayed fixture.
-/
theorem reversed_involution_test :
    reversed (reversed [[⟨1, .over, .positive⟩, ⟨2, .under, .positive⟩]]) =
      [[⟨1, .over, .positive⟩, ⟨2, .under, .positive⟩]] := by decide

/--
Mirroring a well-formed fixture keeps it well formed, and the signed contribution is
what the mirror flips rather than the strand alone.
-/
theorem mirror_wellFormed_test :
    WellFormed (mirror [[⟨1, .over, .positive⟩, ⟨1, .under, .positive⟩]]) := by
  rw [← wellFormedCheck_eq_true_iff]
  decide

/--
Mirroring does not commute with normalization.

`normalize` starts each component at its minimum-label overpass. Mirroring turns every
overpass into an underpass, so the two orders choose different starting points for this
fixture: normalizing first keeps the overpass at label 1 first, while mirroring first
moves label 1 to an underpass and the rotated start to the next overpass. Anything that
canonicalizes a code must therefore choose an order for these two operations rather
than assume they agree.
-/
theorem normalize_mirror_not_commute :
    normalize (mirror [[⟨2, .over, .positive⟩, ⟨1, .under, .positive⟩]]) ≠
      mirror (normalize [[⟨2, .over, .positive⟩, ⟨1, .under, .positive⟩]]) := by decide

end Tests.GaussCode
