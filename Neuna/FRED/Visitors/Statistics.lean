/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Build
public import Neuna.Representations.Trace.Counts
public import Neuna.Representations.Trace.LinkingNumber

/-!
# The statistics visitor and its fold

Two functions, one tree.

`bar` reads a single node and returns its statistics as a list, in the order

`[components, collisions, nesting, positive free circles, collided free circles, negative free
circles]`.

`baz` is the fold rule: it adds the node's list to its two already-folded subtrees, componentwise,
so folding a tree with `baz` totals each statistic over every node.

`foo` puts them together: it builds the tree once, visits it with `bar`, folds it with `baz`, and
appends a linking number to the resulting list. The number is a parameter rather than something
`foo` looks up: it belongs to the original link and not to any smoothing state, and not every trace
has one (a tangle has none), so the caller supplies the function that computes it.

The nesting statistic is not defined yet; `bar` reports `0` for it, as agreed.

Nothing here encodes the list as a number: the result is the statistics themselves, so the entries
can be read off directly.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.FRED

open Neuna.Representations

/-- The statistics of one node, in the order components, collisions, nesting, positive free
circles, collided free circles, negative free circles. -/
def bar {τ σ : Type} [StrandCount τ] [CollisionCount τ] [PositiveFreeCircles τ]
    [CollidedFreeCircles τ] [NegativeFreeCircles τ]
    (node : SmoothingNode τ σ) : List ℤ :=
  [ (strandCount node.trace : ℤ),
    (collisionCount node.trace : ℤ),
    0,
    (positiveFreeCircles node.trace : ℤ),
    (collidedFreeCircles node.trace : ℤ),
    (negativeFreeCircles node.trace : ℤ) ]

/-- Componentwise addition of three statistics lists: the canonical fold rule, which totals every
statistic over the tree. -/
def baz (node left right : List ℤ) : List ℤ :=
  List.zipWith (· + ·) (List.zipWith (· + ·) node left) right

/-- The visitor: build the tree of an object once, read every node's statistics with `bar`, total
them with `baz`, and append a supplied linking number. -/
def foo {τ σ : Type} [Smoothable τ τ σ]
    [StrandCount τ] [CollisionCount τ] [PositiveFreeCircles τ]
    [CollidedFreeCircles τ] [NegativeFreeCircles τ]
    (linkNumber : τ → ℤ) (thing : τ) : List ℤ :=
  let numbers : Tree (List ℤ) := FRED.visitNodes bar (FRED thing)
  numbers.fold id baz ++ [linkNumber thing]

end Neuna.FRED
