/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.GaussCode

/-!
# The crossing-free circle

`Neuna.unknot` is the chosen one-component code `[[]]`. Its structural-validity,
component-count, and fixed-normalization results record properties of this code.
They do not recognize arbitrary unknot diagrams or establish a geometric
classification. The representation and general algorithms live in
`Neuna.GaussCode`, which does not depend on this catalog entry.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna

/--
The chosen code for a single crossing-free oriented circle: one empty component.
The name identifies the intended example; no geometric classification is encoded.
-/
def unknot : Diagram := [[]]

/--
Certify that the chosen crossing-free circle meets the structural contract.
In particular, no crossing visits are required. This is not an unknot-classification theorem.
-/
theorem unknot_wellFormed : WellFormed unknot := by
  simp [WellFormed, unknot, encounters]

/--
Record that the chosen `unknot` code retains one component despite having
no encounters. This validates the representation convention, not an unknot test.
-/
theorem unknot_has_one_component : unknot.length = 1 := rfl

/--
Check that normalization fixes the chosen crossing-free circle.
This concrete equality is not a general normalization-idempotence theorem.
-/
theorem normalize_unknot : normalize unknot = unknot := by decide

end Neuna
