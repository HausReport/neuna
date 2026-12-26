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
open Neuna.Clean
open Neuna.Representations
open Neuna.Metrics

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

/--
Reversing the first component of the Hopf link, spelled out.

Both of its crossings are shared with the other component, so both change sign, and the
change lands on both visits. This is the fixture that separates a correct component
reversal from a plain list reversal.
-/
theorem reverseComponent_hopf_zero :
    reverseComponent 0 hopf =
      [[⟨2, .under, .negative⟩, ⟨1, .over, .negative⟩],
       [⟨2, .over, .negative⟩, ⟨1, .under, .negative⟩]] := by decide +kernel

/--
Reversing one Hopf component sends writhe two to minus two. A sign-blind reversal would
leave it at two.
-/
theorem reverseComponent_hopf_writhe : writhe (reverseComponent 0 hopf) = -2 := by
  decide +kernel

/--
Reversing both Hopf components restores the signs and gives back `reversed`.
-/
theorem reverseComponent_hopf_both :
    reverseComponent 1 (reverseComponent 0 hopf) = reversed hopf := by decide +kernel

/--
Reversing one component twice returns the original link.
-/
theorem reverseComponent_hopf_involution :
    reverseComponent 0 (reverseComponent 0 hopf) = hopf := by decide +kernel

/--
Reversing a knot's only component has no shared crossing to adjust, so it agrees with
`reversed`. This is the sanity check that the two reversal notions coincide on knots.
-/
theorem reverseComponent_trefoil :
    reverseComponent 0 trefoilRight = reversed trefoilRight := by decide +kernel

/--
Reversing a component of the two-component unlink changes nothing: there is no crossing.
-/
theorem reverseComponent_unlink : reverseComponent 0 (unlink 2) = unlink 2 := by decide

/--
An index past the last component is the identity.
-/
theorem reverseComponent_out_of_range : reverseComponent 9 hopf = hopf := by decide

/--
Renaming every crossing of the trefoil shifts all labels but not the first-appearance
numbering, so the renumbered forms agree.
-/
theorem renumber_relabel_trefoil :
    renumber ((relabel (fun k => k + 10) trefoilRight).getD 0 [])
      = renumber (trefoilRight.getD 0 []) := by
  decide

/--
A rotation of the trefoil is the same signed word up to where the traversal starts.
-/
theorem sameUpToRotation_trefoil_rotate :
    sameUpToRotation (trefoilRight.getD 0 []) ((trefoilRight.getD 0 []).rotate 2) = true := by
  decide

/--
The right and left trefoil codes are not the same signed word under any rotation. The
failure is about signs, not starting points.
-/
theorem sameUpToRotation_trefoil_mirror :
    sameUpToRotation (trefoilRight.getD 0 []) (trefoilLeft.getD 0 []) = false := by decide

/--
Mirroring a directed circle reverses its sense, written as a marker.
-/
theorem directed_mirror_circle :
    (DirectedDiagram.mirror ⟨[], [Circle.positive]⟩).dirs = [Circle.negative] := by decide

/--
A collided circle stays collided under mirroring: the collision is not quietly resolved
into a sense that the diagram never had, and `?` is not rewritten as a bare marker.
-/
theorem directed_mirror_collision :
    (DirectedDiagram.mirror ⟨[], [Circle.collided []]⟩).dirs = [Circle.collided []] := by decide

/--
Reversing a directed diagram carries its circle sense along with the code.
-/
theorem directed_reverse_circle :
    (DirectedDiagram.reverse ⟨[], [Circle.negative]⟩).dirs = [Circle.positive] := by decide

/--
Forgetting directions gives the crossing-level mirror, whatever the circles said.
-/
theorem directed_forget_mirror_circle :
    (DirectedDiagram.mirror ⟨[], [Circle.positive]⟩).forget = [] := rfl

end Tests.Knots
