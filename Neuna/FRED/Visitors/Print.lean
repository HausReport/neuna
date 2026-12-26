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

/-- A trace that can write its own code.

There are two traces in the library — a `LinkTrace` and a `TangleTrace` — and a *diagram* is not a
third thing: it is the same trace at the root, so `LinkTrace.root S` and `TangleTrace.root S` are
covered by these two instances without any instance of their own. That is why one function serves
all four cases.

A class is open, so this does not *restrict* a caller to these two; it only records that both
supply a code. Closing the set would need a sum type over the sources and would buy nothing. -/
class StrandCode (τ : Type) where
  /-- The Gauss or tangle code of one trace. -/
  code : τ → Code Encounter

/-- The link instance. -/
instance instStrandCodeLink {n : Nat} {S : TraceSource n} : StrandCode (LinkTrace S) :=
  ⟨LinkTrace.toGaussCode⟩

/-- The tangle instance. -/
instance instStrandCodeTangle {n m : Nat} {S : Tangle n m} : StrandCode (TangleTrace S) :=
  ⟨TangleTrace.toGaussCode⟩

/-- The code of every node of any tree whose trace has one: one function for both layers, and for
their diagrams, which are the roots. -/
def printTraceCodes {τ σ : Type} [StrandCode τ] (t : Tree (SmoothingNode τ σ)) : String :=
  printCodes (fun T => printTangleCode (StrandCode.code T)) t

/-- The code of every node of a link tree. -/
def printLinkCodes {n : Nat} {S : TraceSource n}
    (t : Tree (SmoothingNode (LinkTrace S) Obs)) : String :=
  printTraceCodes t

/-- The code of every node of a tangle tree. -/
def printTangleCodes {n m : Nat} {S : Tangle n m}
    (t : Tree (SmoothingNode (TangleTrace S) Obs)) : String :=
  printTraceCodes t

end Neuna.FRED.Visitors
