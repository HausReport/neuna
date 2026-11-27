/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.GaussCode

/-!
# The named Hopf-link code

This catalog entry supplies a two-component code with two positive crossings,
its structural-validity proof, and a concrete normalization check. The intended
Hopf-link interpretation is a naming convention; the results do not construct
a planar embedding or prove a geometric link classification. Import this module
when the named code is needed, rather than coupling the general model to it.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna

/--
The two-component, two-positive-crossing Hopf-link example in traversal order.
The intended geometric name is a convention for this code, not a realizability proof.
-/
def hopf : Diagram :=
  [[⟨1, .over, .positive⟩, ⟨2, .under, .positive⟩],
   [⟨2, .over, .positive⟩, ⟨1, .under, .positive⟩]]

/--
Check the crossing multiplicities, mate signs, and nonempty component list
of the specific `hopf` code. This does not prove its geometric Hopf-link interpretation.
-/
theorem hopf_wellFormed : WellFormed hopf := by
  simp [WellFormed, hopf, encounters, Encounter.mate, Strand.other,
    List.countP_cons, List.countP_nil]

/--
Check that this particular Hopf fixture already has the chosen cyclic starts.
It does not cover all rotations or all representations of a Hopf link.
-/
theorem normalize_hopf : normalize hopf = hopf := by decide

end Neuna
