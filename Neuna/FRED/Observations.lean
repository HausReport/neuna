/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

/-!
# What a smoothing node reports

One record shared by the link and tangle instances. The three counts are the standard partial
trace observations: strand components, graph components and collision joints, all read from the
trace the node holds. They are computed once, when the node is built, so every visitor sees the
same numbers without recomputing anything.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.FRED

/-- Observations held by one node: component and collision counts of its own trace. -/
structure Obs where
  /-- Strand components of the partial trace. -/
  strands : Nat
  /-- Graph (dual rotation map) components of the partial trace. -/
  graphs : Nat
  /-- Collision joints introduced so far. -/
  collisions : Nat
  deriving Repr, DecidableEq

end Neuna.FRED
