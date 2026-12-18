/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Bracket.SmoothingExpansion

/-!
# Pure structural validation of smoothing expansions

Validate original and branch states, schedule admissibility, path coverage,
surviving label sets, and allocation ceilings. This layer works entirely on
in-memory records and imports neither Neuna's JSON codecs nor filesystem wrappers.
It is shared by interchange, verification, and bracket evaluation.

Structural acceptance does not authenticate smoothing history, signs beyond mate
consistency, connectivity, or the placement of crossing-free circles. In
particular, a structurally admissible incorrect terminal state can pass. Use the
trusted verifier to establish agreement with a computed reference.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Bracket
open Neuna.Representations

/--
Check structural admissibility of a raw expansion without running smoothing.
Require a valid original state and distinct present schedule labels, exactly
`2 ^ schedule.length` branches, unique paths of that depth, valid branch states
with the original ceiling, and exactly the surviving label set in each branch.
Unique fixed-depth binary paths and the count imply full path coverage.
Errors identify the first failed check. Connectivity, sign assignments beyond
well-formedness, circle placement, and actual smoothing results remain unchecked;
even a structurally valid wrong empty-schedule root can pass.
-/
def validateExpansion (E : SmoothingExpansion) : Except String Unit := do
  unless stateWellFormedCheck E.original do throw "invalid original state or allocation ceiling"
  unless scheduleCheck E.original.diagram E.schedule do throw "invalid smoothing schedule"
  unless E.branches.length == 2^E.schedule.length do throw "incorrect branch count"
  let paths := E.branches.map SmoothingBranch.path
  unless decide paths.Nodup do throw "duplicate branch path"
  let remaining := (labels E.original.diagram).filter (fun k => !E.schedule.contains k)
  for b in E.branches do
    unless b.path.length == E.schedule.length do throw "incorrect branch path length"
    unless stateWellFormedCheck b.state do throw "invalid branch diagram or allocation ceiling"
    unless b.state.maxLabelUsed == E.original.maxLabelUsed do
      throw "branch allocation ceiling differs from original"
    let present := labels b.state.diagram
    unless remaining.all present.contains && present.all remaining.contains do
      throw "branch crossing-label set differs from surviving labels"

end Neuna.Bracket
