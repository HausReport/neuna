/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Build

/-!
# FRED visitors: the counting ones

The functions passed into a built tree. Each visitor is one `Tree.fold`, so it costs a single pass
and nothing is recomputed per node: the tree is built once and every visitor reads it.

## What counts as a node

`Tree.fold` visits **every** node — leaves through `onLeaf`, internal nodes through `combine` — so a
visitor that adds one per node it is shown sees the whole tree. A perfect tree of depth `k` has
`2^(k+1) - 1` nodes, hence 15 for a three-crossing knot, and the root is one of them: it holds the
unsmoothed diagram, not a smoothing.

`countBelowRoot` is the count that leaves the root out. It is the number of nodes holding a trace
with at least one smoothing applied, which for the trefoil is 14. It cannot be a `fold`: `fold`
shows each node its payload and its children, never "am I the root", so the distinction is
structural. `countBelowRoot_add_one` states the relation exactly.

`countNodes` and `countLeaves` agree with the structural `Tree.size` and `Tree.leafCount`, so the
visitor reading and the shape reading are proved to be the same count.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.FRED.Visitors

open Neuna.FRED

variable {α : Type}

/-- Count every node the tree holds, root and leaves included. -/
def countNodes (t : Tree α) : Nat := t.fold (fun _ => 1) (fun _ l r => 1 + l + r)

/-- Count the leaves: the complete states. -/
def countLeaves (t : Tree α) : Nat := t.fold (fun _ => 1) (fun _ l r => l + r)

/-- Count the nodes below the root: the ones holding a trace with at least one smoothing applied.

This is structural rather than a `fold`, because `fold` cannot tell the root from any other node. -/
def countBelowRoot : Tree α → Nat
  | .leaf _ => 0
  | .node l _ r => countNodes l + countNodes r

/-- The visitor count is the shape count. -/
theorem countNodes_eq_size (t : Tree α) : countNodes t = t.size := by
  induction t with
  | leaf x => rfl
  | node l x r ihl ihr =>
    show 1 + countNodes l + countNodes r = l.size + 1 + r.size
    rw [ihl, ihr]
    omega

/-- A perfect tree of depth `k` has `2^(k+1) - 1` nodes, written without subtraction. -/
theorem countNodes_perfect {k : Nat} {t : Tree α} (h : Perfect k t) :
    countNodes t + 1 = 2 ^ (k + 1) := by
  rw [countNodes_eq_size]
  exact perfect_size h

/-- The leaf visitor count is the shape count. -/
theorem countLeaves_eq_leafCount (t : Tree α) : countLeaves t = t.leafCount := by
  induction t with
  | leaf x => rfl
  | node l x r ihl ihr =>
    show countLeaves l + countLeaves r = l.leafCount + r.leafCount
    rw [ihl, ihr]

/-- A perfect tree of depth `k` has `2^k` leaves. -/
theorem countLeaves_perfect {k : Nat} {t : Tree α} (h : Perfect k t) :
    countLeaves t = 2 ^ k := by
  rw [countLeaves_eq_leafCount]
  exact perfect_leaf_count h

/-- Every node except the root: dropping the root loses exactly one node. -/
theorem countBelowRoot_add_one (t : Tree α) : countBelowRoot t + 1 = countNodes t := by
  induction t with
  | leaf x => rfl
  | node l x r _ _ =>
    show countNodes l + countNodes r + 1 = 1 + countNodes l + countNodes r
    omega

/-- The count without the root, as a subtraction. -/
theorem countBelowRoot_eq (t : Tree α) : countBelowRoot t = countNodes t - 1 := by
  have h := countBelowRoot_add_one t
  omega

end Neuna.FRED.Visitors
