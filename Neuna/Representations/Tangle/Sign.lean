/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle.Basic

/-!
# Crossing signs from the local arrows

At a crossing the two passages use opposite ports.  Port zero is taken north and the
ports run clockwise, matching the interior rotation of `TangleMap.capRotation`.  Rotating
the whole local frame moves port zero but leaves the crossing sign unchanged, so the
choice is immaterial.

A dart's `incoming` flag says the strand points toward the incident vertex, so an
incoming dart at an interior port is where the strand *enters* the crossing and the
opposite port is where it leaves.  The travel direction through a passage is therefore
the outward direction at the exit, or equivalently the inward direction negated at the
entry.

The sign is the orientation of the ordered pair (over direction, under direction).  This
is a definition, not a theorem about geometry: it is the convention that
`docs/tangle-code-grammar.md` §6 says the code's `+`/`-` must agree with, and it
reproduces the recorded signs of both Polyak drawings (`Tests/Tangle.lean`).
-/

@[expose] public section

namespace Neuna.Representations

/-- Position of a port in the local frame: port zero north, then clockwise. -/
def portPos (p : ZMod 4) : Int × Int :=
  match p.val with
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (0, -1)
  | _ => (-1, 0)

/-- Direction of travel through the passage that uses the ports `p` and `p + 2`.

An incoming dart at `p` is the entry, so the strand moves from `p` toward the crossing,
which is the negation of the outward direction at `p`.  An outgoing dart at `p` is the
exit, so the strand moves outward at `p`.
-/
def travelDir {n m : ℕ} (T : Tangle n m) (v : Fin n) (p : ZMod 4) : Int × Int :=
  if T.incoming (.inl (v, p)) then (-(portPos p).1, -(portPos p).2) else portPos p

/-- The oriented crossing sign, computed from an over assignment and the inherited arrows.

`over v` selects the over passage, whose ports are `0`/`2` when true and `1`/`3` when
false; the other passage is under. The assignment is an argument because a `Tangle`
stores no over/under data: the rotation fixes only the cyclic port order.
-/
def signOf {n m : ℕ} (T : Tangle n m) (overChoice : Fin n → Bool) (v : Fin n) : Bool :=
  let q : ZMod 4 := if overChoice v then 0 else 1
  let a := travelDir T v q
  let b := travelDir T v (q + 1)
  0 < a.1 * b.2 - a.2 * b.1

end Neuna.Representations
