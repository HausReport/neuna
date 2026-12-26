/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Link
public import Neuna.FRED.Tangle
public import Neuna.FRED.Visitors.Basic
public import Neuna.Representations.Trace.ToGauss

/-!
# The print visitor: one line of code per node

`FRED.visitNodes` applies one function to every node and returns the tree of results; this module
supplies that function and a renderer for the result. The function fires exactly once per node,
root included, because it is the only way in.

Each node contributes one line: its path (`root` at depth zero), then the code of the trace it
holds. The renderer then indents by four spaces per level, so the layout is the tree's shape.

The code is a Gauss or tangle code — `Neuna.Representations.toGaussCode`, printed by
`printTangleCode`: encounters at crossings that are still crossings, nothing where a crossing has
been smoothed, boundary labels on a tangle's arcs, and `+`/`-`/`?`/nothing for a strand with no
crossings left. At the root that reproduces the source code; at a leaf only the words remain.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.FRED.Visitors

open Neuna.Representations

/-- Four spaces per level of depth. -/
def indent (row : Nat) : String := String.ofList (List.replicate (4 * row) ' ')

/-- The label a node prints under: its path, or `root` at depth zero. -/
def label (a : Address) : String := if a.path.isEmpty then "root" else a.path

/-- What one node contributes: its label, then the code of its trace. -/
def codeLine (print : τ → String) (nd : SmoothingNode τ σ) : String :=
  label nd.address ++ "  " ++ print nd.trace

/-- Render a tree of one-line results, four spaces per level, parent before children. -/
def renderFrom (depth : Nat) : Tree String → String
  | .leaf line => indent depth ++ line ++ "\n"
  | .node l line r =>
    indent depth ++ line ++ "\n" ++ renderFrom (depth + 1) l ++ renderFrom (depth + 1) r

/-- Print one line per node: `FRED` applies the function once per node, then the results are
rendered with four spaces per level. -/
def printCodes (print : τ → String) (t : Tree (SmoothingNode τ σ)) : String :=
  renderFrom 0 (FRED.visitNodes (codeLine print) t)

/-- The code of every node of a link tree. -/
def printLinkCodes {n : Nat} {S : TraceSource n}
    (t : Tree (SmoothingNode (LinkTrace S) Obs)) : String :=
  printCodes (fun T => printTangleCode (LinkTrace.toGaussCode T)) t

/-- The code of every node of a tangle tree, under an explicit over assignment.

The assignment is an argument because a `Tangle` stores no over/under data; a link trace does not
need one, since its imports put the overpass on ports 0 and 2. -/
def printTangleCodes {n m : Nat} {S : Tangle n m} (overChoice : Fin n → Bool)
    (t : Tree (SmoothingNode (TangleTrace S) Obs)) : String :=
  printCodes (fun T => printTangleCode (T.toGaussCode overChoice)) t

end Neuna.FRED.Visitors
