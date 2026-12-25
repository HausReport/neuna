/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussCode
public import Neuna.Metrics.Writhe

/-!
# The named right and left trefoil codes

The catalog supplies single-component three-crossing codes with positive and negative signs
and structural-validity proofs for both. It also records that the left code is the
visit-by-visit mirror of the right one, and gives the writhe of that mirror.

These results concern the displayed signed Gauss data. They do not prove chirality, planar
realizability, a Reidemeister-level distinction between the two codes, or a trefoil
classification. General normalization and mirror operations remain in
`Neuna.Representations.GaussCode`, and the writhe theorems in `Neuna.Metrics.Writhe`.
Concrete regression tests live in `Tests.Knots`.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna
open Neuna.Representations Neuna.Metrics

/--
The standard single-component, three-positive-crossing right-trefoil example.
Its geometric interpretation is a convention; structural validity is proved separately.
-/
def trefoilRight : Diagram :=
  [[⟨1, .over, .positive⟩, ⟨2, .under, .positive⟩,
    ⟨3, .over, .positive⟩, ⟨1, .under, .positive⟩,
    ⟨2, .over, .positive⟩, ⟨3, .under, .positive⟩]]

/--
The single-component, three-negative-crossing left-trefoil example.
Its geometric interpretation is a convention; structural validity is proved separately.
-/
def trefoilLeft : Diagram :=
  [[⟨1, .under, .negative⟩, ⟨2, .over, .negative⟩,
    ⟨3, .under, .negative⟩, ⟨1, .over, .negative⟩,
    ⟨2, .under, .negative⟩, ⟨3, .over, .negative⟩]]

/--
Check structural validity of the specific positive trefoil fixture.
It does not establish chirality, a planar embedding, or a trefoil classification.
-/
theorem trefoilRight_wellFormed : WellFormed trefoilRight := by
  simp [WellFormed, trefoilRight, encounters, Encounter.mate, Strand.other,
    List.countP_cons, List.countP_nil]

/--
Check structural validity of the specific negative trefoil fixture.
It does not establish chirality, a planar embedding, or mirror equivalence.
-/
theorem trefoilLeft_wellFormed : WellFormed trefoilLeft := by
  simp [WellFormed, trefoilLeft, encounters, Encounter.mate, Strand.other,
    List.countP_cons, List.countP_nil]

/--
The left trefoil code is the visit-by-visit mirror of the right trefoil code: every
strand is exchanged and every sign negated, with labels and order untouched.

This is an identity between two displayed codes. It does not show that either code is a
planar diagram, and it does not show that the two are distinct knot types.
-/
theorem trefoilLeft_eq_mirror : trefoilLeft = mirror trefoilRight := rfl

/--
The mirrored right trefoil is structurally valid, transported from the right trefoil's
own validity proof.
-/
theorem mirror_trefoilRight_wellFormed : WellFormed (mirror trefoilRight) :=
  mirror_wellFormed trefoilRight_wellFormed

/--
Mirroring negates writhe: the right trefoil has writhe three, so its mirror has minus
three. This is the sign check that separates the mirror operation from a bare
over/under swap, which would leave the writhe at three.
-/
theorem writhe_mirror_trefoilRight : writhe (mirror trefoilRight) = -3 := by
  rw [writhe_mirror trefoilRight_wellFormed]
  decide +kernel

/--
The left trefoil code has writhe minus three, obtained from the mirror identity rather
than by direct evaluation.
-/
theorem writhe_trefoilLeft : writhe trefoilLeft = -3 := by
  rw [trefoilLeft_eq_mirror, writhe_mirror_trefoilRight]

/--
Reversal leaves the writhe of the right trefoil at three, unlike mirroring.
-/
theorem writhe_reversed_trefoilRight : writhe (reversed trefoilRight) = 3 := by
  rw [writhe_reversed]
  decide +kernel

end Neuna
