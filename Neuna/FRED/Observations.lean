/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

/-!
# What a smoothing node reports

One record shared by the link and tangle instances: the counts of the trace the node holds —
strand components, graph components, collision joints, and the free circles partitioned by the
sense they report. They are computed once, when the node is built, so every visitor sees the same
numbers without recomputing anything. A node therefore stores everything the statistics visitor
reports; no visitor derives a count of its own.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.FRED

/-- Observations held by one node: component, collision and free-circle counts of its own trace. -/
structure Obs where
  /-- Strand components of the partial trace. -/
  strands : Nat
  /-- Graph (dual rotation map) components of the partial trace. -/
  graphs : Nat
  /-- Collision joints introduced so far. -/
  collisions : Nat
  /-- Free circles carrying a positive sense, source circles included. -/
  positiveCircles : Nat
  /-- Free circles reporting at least one collision joint, source circles included. -/
  collidedCircles : Nat
  /-- Free circles carrying a negative sense, source circles included. -/
  negativeCircles : Nat
  deriving Repr, DecidableEq

end Neuna.FRED
