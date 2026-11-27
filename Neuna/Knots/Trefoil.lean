/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.GaussCode

/-!
# The named right and left trefoil codes

The catalog supplies single-component three-crossing codes with positive and
negative signs, structural-validity proofs for both, and a normalization check
for the positive fixture. These results concern the displayed signed Gauss data;
they do not prove chirality, mirror equivalence, planar realizability, or a
trefoil classification. General normalization remains in `Neuna.GaussCode`.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna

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
Check that the positive trefoil fixture already has the chosen cyclic start.
It does not classify trefoils or prove cyclic invariance for arbitrary inputs.
-/
theorem normalize_trefoilRight : normalize trefoilRight = trefoilRight := by decide

end Neuna
