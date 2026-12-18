/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.LabelHistory

/-!
# Deterministic A/B smoothing

The sign-dependent convention preserves traversal for positive/A and negative/B;
the other cases reverse the designated arc. A same-component preserving splice
splits the component, while its reversing counterpart joins the two arcs. An
intercomponent splice merges the components at the first affected slot. Unaffected
components retain order, and crossing-free circles remain explicit.

Reversing an odd number of a surviving crossing's visits flips its sign globally,
including its mate on another arc. Crossing identities and allocation ceilings
are never compressed or reset. Inputs and successful results use rotation-only
normalization; no R1 moves or polynomial factors are included.

Public smoothing entry points check input validity and return `none` on invalid
input, absent labels, or splice failure. They return raw data, not proof-carrying
outputs. Concrete regressions live in `Examples`; general structural preservation,
endpoint/geometric correctness, and polynomial invariance remain unproved here.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Bracket
open Neuna.Representations

/--
The two smoothing branches in the project's fixed A/B convention.
These are combinatorial choices; this type carries no polynomial coefficient.
-/
inductive SmoothingChoice where
  /-- The A branch; contributes +1 to the recorded path exponent. -/
  | a
  /-- The B branch; contributes -1 to the recorded path exponent. -/
  | b
  deriving Repr, DecidableEq

/--
Reverse the oriented crossing sign, keeping the crossing identity implicit.
Applied globally to both visits when a surviving crossing needs a parity correction.
-/
def flipSign : Sign → Sign
  | .positive => .negative
  | .negative => .positive

/--
Return `true` for positive/A and negative/B smoothing, and `false` otherwise.
This fixes the sign-dependent splice convention used by `Internal.splice?`;
it is a definition of the algorithm, not a geometric correctness theorem.
-/
def preservesTraversal (sign : Sign) (choice : SmoothingChoice) : Bool :=
  match sign, choice with
  | .positive, .a => true
  | .negative, .b => true
  | _, _ => false

/--
Insert `replacement` at component index `ci` and remove the slot at `cj`
when distinct, preserving every unaffected slot in order. If `ci = cj`, only
that slot is replaced. Raw out-of-range indices receive no validation here;
the splicing caller supplies existing ordered visit indices.
-/
def placeSmoothedComponents (D : Diagram) (ci cj : ℕ) (replacement : Diagram) : Diagram :=
  D.zipIdx.flatMap fun (c, index) =>
    if index = ci then replacement else if index = cj then [] else [c]

/--
Splice a crossing with exactly two visits and return the resulting diagram
plus the original encounter occurrences whose traversal was reversed.
On one component, preserving traversal splits into between/around components,
while reversing traversal joins the between arc to reversed around. Across
components, merge the arcs with the second reversed exactly when required.
Returns `none` for an unexpected visit count or failed indexed lookup; the
caller is responsible for structural validity and initial normalization.
-/
def Internal.splice? (D : Diagram) (k : ℕ) (choice : SmoothingChoice) :
    Option (Diagram × Component) :=
  match visits D k with
  | [(ci, i), (cj, j)] => do
    let first ← D[ci]?
    let e ← first[i]?
    let preserve := preservesTraversal e.sign choice
    if ci = cj then
      let between := (first.take j).drop (i + 1)
      let around := first.drop (j + 1) ++ first.take i
      let replacement := if preserve then [between, around] else [between ++ around.reverse]
      let reversed := if preserve then [] else around
      return (placeSmoothedComponents D ci cj replacement, reversed)
    else
      let second ← D[cj]?
      let aroundFirst := first.drop (i + 1) ++ first.take i
      let aroundSecond := second.drop (j + 1) ++ second.take j
      let merged := aroundFirst ++ (if preserve then aroundSecond else aroundSecond.reverse)
      let reversed := if preserve then [] else aroundSecond
      return (placeSmoothedComponents D ci cj [merged], reversed)
  | _ => none

/--
Flip each surviving crossing's sign exactly when its label occurs an odd
number of times in the pre-reversal encounter list. Both visits are updated
throughout the diagram, including a mate outside the reversed arc. Labels,
strand roles, component order, and visit order are otherwise unchanged.
-/
def correctReversedSigns (D : Diagram) (reversed : Component) : Diagram :=
  D.map (List.map (fun e =>
    if reversed.countP (fun f => decide (f.crossing = e.crossing)) % 2 = 1
    then { e with sign := flipSign e.sign } else e))

/--
Normalize, splice, correct reversal parity, and normalize the result.
The caller must already have checked structural validity. A missing crossing
or unexpected splice failure returns `none`; this helper does not attach
a proof that the resulting diagram is well formed.
-/
def Internal.smoothValidated? (D : Diagram) (k : ℕ) (choice : SmoothingChoice) :
    Option Diagram := do
  let (spliced, reversed) ← Internal.splice? (normalize D) k choice
  return normalize (correctReversedSigns spliced reversed)

/--
Compute one deterministic smoothing of label `k` after validating the entire
diagram. Malformed input, a missing label, or splice failure returns `none`.
Survivors retain labels and component-order conventions; empty circles remain.
No R1 simplification, circle factor, polynomial coefficient, or renumbering
is performed. General smoothing-preservation and geometric proofs are deferred.
-/
def smooth? (D : Diagram) (k : ℕ) (choice : SmoothingChoice) : Option Diagram :=
  if wellFormedCheck D then Internal.smoothValidated? D k choice else none

/--
Smooth a state only after checking structural validity and its allocation
ceiling. Returns `none` for invalid state, absent crossing, or splice failure;
success preserves the ceiling exactly while applying `smooth?`'s splice convention.
The result is raw state data rather than a proof-carrying correctness certificate.
-/
def smoothState? (S : DiagramState) (k : ℕ) (choice : SmoothingChoice) :
    Option DiagramState :=
  if stateWellFormedCheck S then
    (Internal.smoothValidated? S.diagram k choice).map (fun D => ⟨D, S.maxLabelUsed⟩)
  else none

/--
Specialize `smooth?` to branch A, with the same validation and `none` failures.
The result is a diagram only, without the A-branch polynomial factor.
-/
def aSmoothing? (D : Diagram) (k : ℕ) : Option Diagram := smooth? D k .a

/--
Specialize `smooth?` to branch B, with the same validation and `none` failures.
The result is a diagram only, without the B-branch polynomial factor.
-/
def bSmoothing? (D : Diagram) (k : ℕ) : Option Diagram := smooth? D k .b

end Neuna.Bracket
