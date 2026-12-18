/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Knots

/-!
# Concrete normalization checks for named knot codes

These kernel-checked regressions establish that the selected unknot, Hopf, and
right-trefoil codes are already at their chosen cyclic starting points. They do
not prove general normalization idempotence or cyclic invariance. Definitions
and reusable structural-validity certificates remain in the knot catalog.
-/

public section

namespace Tests.Knots
open Neuna
open Neuna.Representations

/--
Check that normalization fixes the chosen crossing-free circle.
This concrete equality is not a general normalization-idempotence theorem.
-/
theorem normalize_unknot : normalize unknot = unknot := by decide

/--
Check that this particular Hopf fixture already has the chosen cyclic starts.
It does not cover all rotations or all representations of a Hopf link.
-/
theorem normalize_hopf : normalize hopf = hopf := by decide

/--
Check that the positive trefoil fixture already has the chosen cyclic start.
It does not classify trefoils or prove cyclic invariance for arbitrary inputs.
-/
theorem normalize_trefoilRight : normalize trefoilRight = trefoilRight := by decide

end Tests.Knots
