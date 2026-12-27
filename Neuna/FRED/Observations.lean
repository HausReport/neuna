/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

/-!
# What a smoothing node reports

One record shared by the link and tangle instances: the counts of the trace the node holds —
strand components, graph components, smoothing-generated collision joints, and free circles
classified by their reported sense or a positive recorded collision count. The circle categories
need not cover `unoriented` or `collided []` source circles. They are computed once, when the node
is built, so every visitor sees the same numbers without recomputing anything. The existing
statistics visitor reads these fields. Inherited collision occurrences and combined
collision totals are separate trace APIs; they are not silently added to `collisions`.
-/

@[expose] public section

namespace Neuna.FRED

/-- Observations held by one node: component, collision and free-circle counts of its own trace. -/
structure Obs where
  /-- Strand components of the partial trace. -/
  strands : Nat
  /-- Graph (dual rotation map) components of the partial trace. -/
  graphs : Nat
  /-- Smoothing-generated collision joints introduced so far, excluding inherited circle words. -/
  collisions : Nat
  /-- Free circles carrying a positive sense, source circles included. -/
  positiveCircles : Nat
  /-- Number of free circles with a positive recorded collision count, source circles included.
This counts circles, not occurrences; an original `collided []` is excluded. -/
  collidedCircles : Nat
  /-- Free circles carrying a negative sense, source circles included. -/
  negativeCircles : Nat
  deriving Repr, DecidableEq

end Neuna.FRED
