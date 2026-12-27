/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Link
public import Neuna.Knots
public import Neuna.Representations.Trace.OfCode
public meta import Neuna.FRED.Link
public meta import Neuna.Knots
public meta import Neuna.Representations.Trace.OfCode

/-!
# Codes as trace sources

`TraceSource.ofDiagram` is the Gauss importer read at the trace layer. These checks pin two
things: that the catalog's right trefoil code imports (a kernel statement, obtained from
`WellFormed` alone rather than by evaluation), and that the tree built on the imported source is
the perfect three-crossing tree with exactly one collision-free leaf. The tree facts are
evaluated by the interpreter, like the other runtime checks, because kernel reduction of the
component counts is what makes the link-trace regression suite expensive.

Nothing here compares the imported source with the Python harness's partial traces: these checks
are the catalog's own, and reproducing a hand-written fixture node for node would first have to
agree with it on the over ports, which is what fixes `A` and `B` at each crossing.
-/

public section

namespace Tests.OfCode

open Neuna Neuna.Representations Neuna.FRED

/-- The right trefoil code imports, with no evaluation. -/
theorem trefoil_imports :
    ∃ p : Σ n, TraceSource n, TraceSource.ofDiagram trefoilRight = some p :=
  TraceSource.ofDiagram_exists_of_wellFormed trefoilRight_wellFormed

/-- Node count of the tree over the imported right trefoil. -/
def trefoilTreeSize : ℕ :=
  match TraceSource.ofDiagram trefoilRight with
  | some p => (FRED (LinkTrace.root p.2)).size
  | none => 0

-- Three crossings make the perfect tree: fifteen nodes, eight complete states.
#guard trefoilTreeSize = 15

/-- Complete states of the imported right trefoil that carry no collision. -/
def trefoilCollisionFreeLeaves : ℕ :=
  match TraceSource.ofDiagram trefoilRight with
  | some p =>
    (FRED (LinkTrace.root p.2)).fold (fun nd => if nd.statistics.collisions = 0 then 1 else 0)
      (fun _ l r => l + r)
  | none => 0

-- The collision-free state is unique, as the Seifert-state theorem requires.
#guard trefoilCollisionFreeLeaves = 1

/-- Strand components at the root of the imported right trefoil: a knot has one. -/
def trefoilRootStrands : ℕ :=
  match TraceSource.ofDiagram trefoilRight with
  | some p =>
    match FRED (LinkTrace.root p.2) with
    | .leaf nd => nd.statistics.strands
    | .node _ nd _ => nd.statistics.strands
  | none => 0

#guard trefoilRootStrands = 1

end Tests.OfCode
