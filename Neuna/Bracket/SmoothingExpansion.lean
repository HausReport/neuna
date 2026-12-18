/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Bracket.Smoothing

/-!
# Scheduled smoothing frontiers

A schedule is an ordered list of distinct positive crossing labels present in
the original valid state. Each level smooths the next label in every parent,
placing the A child before the B child. Paths record these choices; equal leaf
diagrams are retained as separate branches. Only the final frontier is stored.

A path's exponent is the integer number of A choices minus B choices. Its index
is one plus its A/B binary value at that depth, with A = 0 and B = 1. Empty
schedules retain a single normalized root with exponent 0 and index 1. Empty
components, surviving labels, and the allocation ceiling are preserved by the
implementation's conventions; no polynomial evaluation is performed.

`computeExpansion?` validates before traversal and fails atomically with `none`.
The record constructors themselves admit raw invalid data. Concrete expansions
are checked in `Examples`; there is no universal expansion-correctness theorem,
proof of geometric smoothing, or bracket-invariance result in this module.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Bracket
open Neuna.Representations

/--
Choices from the expansion root to a branch, in schedule order.
The empty list denotes the root. Position is significant: paths distinguish
branches even when their resulting diagrams happen to coincide.
-/
abbrev SmoothingPath := List SmoothingChoice

/--
A raw frontier leaf pairing its A/B path with a diagram and allocation ceiling.
No constructor invariant enforces path length, state validity, or agreement
with a smoothing computation; computation and interchange validate separately.
-/
structure SmoothingBranch where
  /-- A/B choices from the root, in schedule order. -/
  path : SmoothingPath
  /-- Leaf diagram and saved allocation ceiling after these choices. -/
  state : DiagramState
  deriving Repr, DecidableEq

/--
A raw expansion record containing its original state, ordered schedule, and
frontier leaves. It can represent an invalid or mathematically incorrect
submission. `validateExpansion` checks structure, while `verifyExpansion`
compares against an independently computed reference.
-/
structure SmoothingExpansion where
  /-- Original state, rotation-normalized by the checked computation/decoders. -/
  original : DiagramState
  /-- Crossing labels in the exact order to smooth, without implicit sorting. -/
  schedule : List ℕ
  /-- Final frontier; distinct paths may carry identical diagrams. -/
  branches : List SmoothingBranch
  deriving Repr, DecidableEq

/--
The signed integer count of A choices minus B choices along the path.
Integer subtraction permits B-heavy negative exponents. This records an
exponent convention only; it does not evaluate a bracket polynomial or circles.
-/
def SmoothingBranch.exponent (branch : SmoothingBranch) : ℤ :=
  Int.ofNat (branch.path.countP (fun choice => decide (choice = .a))) -
    Int.ofNat (branch.path.countP (fun choice => decide (choice = .b)))

/--
One-based branch position obtained by interpreting the fixed-length path
as binary with A = 0 and B = 1. The root has index 1. Compare indices only
at a common depth: different path lengths can share an index.
-/
def SmoothingBranch.index (branch : SmoothingBranch) : ℕ :=
  branch.path.foldl (fun value choice =>
    2 * value + match choice with | .a => 0 | .b => 1) 0 + 1

/--
Require distinct positive schedule labels, all present in the supplied diagram.
The empty schedule passes, and input order is retained. This does not check
diagram validity; `computeExpansion?` checks the state independently.
-/
def scheduleCheck (D : Diagram) (schedule : List ℕ) : Bool :=
  decide schedule.Nodup && schedule.all (fun k => decide (0 < k) && decide (k ∈ labels D))

/--
Smooth label `k` in every parent, emitting its A child then its B child
and extending each path. Any child failure returns `none` for the entire
level rather than a partial result. The empty frontier returns `some []`;
paths and level sizes are not independently validated by this helper.
-/
def expandFrontier? (frontier : List SmoothingBranch) (k : ℕ) :
    Option (List SmoothingBranch) :=
  match frontier with
  | [] => some []
  | parent :: rest => do
    let a ← smoothState? parent.state k .a
    let b ← smoothState? parent.state k .b
    let tail ← expandFrontier? rest k
    return { path := parent.path ++ [.a], state := a } ::
      { path := parent.path ++ [.b], state := b } :: tail

/--
Apply one frontier expansion for each remaining label, without sorting or
skipping. An empty schedule returns the supplied frontier. Any level failure
propagates as `none`; state/schedule validation belongs to `computeExpansion?`.
-/
def Internal.runSchedule? (frontier : List SmoothingBranch) :
    List ℕ → Option (List SmoothingBranch)
  | [] => some frontier
  | k :: rest => do
    let children ← expandFrontier? frontier k
    Internal.runSchedule? children rest

/--
Validate the original state and complete schedule, then compute only the
final frontier in parent order with A before B. Store a normalized original
and retain all branch paths, repeated diagrams, empty circles, and ceilings.
An empty schedule returns one root branch. Invalid input or any failed child
returns `none` atomically. This executable reference has concrete regressions,
not a general correctness proof or polynomial interpretation.
-/
def computeExpansion? (original : DiagramState) (schedule : List ℕ) :
    Option SmoothingExpansion :=
  if stateWellFormedCheck original && scheduleCheck original.diagram schedule then do
    let normalized := { original with diagram := normalize original.diagram }
    let branches ← Internal.runSchedule? [{ path := [], state := normalized }] schedule
    return { original := normalized, schedule := schedule, branches := branches }
  else none

end Neuna.Bracket
