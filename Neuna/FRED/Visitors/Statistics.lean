/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Build
public import Neuna.FRED.Observations
public import Mathlib.Data.Int.Notation

/-!
# The statistics visitor and its fold

Two functions, one tree.

`bar` reads one node's observations and returns them as a list, in the order

`[components, collisions, nesting, positive free circles, collided free circles, negative free
circles]`.

`baz` is the fold rule: it adds the node's list to its two already-folded subtrees, componentwise,
so folding a tree with `baz` totals each statistic over every node.

`foo` puts them together: it builds the tree once, reads every node's stored observations with
`bar`, folds them with `baz`, and appends a linking number. Nothing is recomputed from a trace and
there is no class between the node and `foo`: the node already holds its `Obs`, because
`Smoothable.statistics` computed it when the node was built.

The linking number is a parameter rather than something `foo` looks up: it belongs to the original
link and not to any smoothing state, and not every trace has one (a tangle has none), so the caller
supplies the function that computes it.

The nesting statistic is not defined yet; `bar` reports `0` for it, as agreed.

Nothing here encodes the list as a number: the result is the statistics themselves, so the entries
can be read off directly.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.FRED

/-- One node's observations as a list, in the order components, collisions, nesting, positive free
circles, collided free circles, negative free circles. -/
def bar (o : Obs) : List ℤ :=
  [ (o.strands : ℤ),
    (o.collisions : ℤ),
    0,
    (o.positiveCircles : ℤ),
    (o.collidedCircles : ℤ),
    (o.negativeCircles : ℤ) ]

/-- Componentwise addition of three statistics lists: the canonical fold rule, which totals every
statistic over the tree. -/
def baz (node left right : List ℤ) : List ℤ :=
  List.zipWith (· + ·) (List.zipWith (· + ·) node left) right

/-- The visitor: build the tree of an object once, read every node's stored observations with
`bar`, total them with `baz`, and append a supplied linking number. -/
def foo {τ : Type} [Smoothable τ τ Obs] (linkNumber : τ → ℤ) (thing : τ) : List ℤ :=
  let numbers : Tree (List ℤ) := FRED.visitNodes (fun node => bar node.statistics) (FRED thing)
  numbers.fold id baz ++ [linkNumber thing]

end Neuna.FRED
