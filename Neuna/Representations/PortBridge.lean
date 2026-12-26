/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Basic
public import Neuna.Representations.Trace.CodeIO

/-!
# The port bridge: a trace code's port names against the model's cyclic ports

A trace code names the four ports of a crossing `n0 n1 s0 s1`, and `PortName.rank` orders
them exactly so, because that is the order the printer writes a joint in.  The model's
ports are `ZMod 4` under the rotation `p ↦ p + 1`: there, `adjacentA` pairs `{0,1}` and
`{2,3}`, `adjacentB` pairs `{0,3}` and `{1,2}`, and `opposite` pairs `{0,2}` and `{1,3}`.

The printing order is not the cyclic order.  Read clockwise from the upper left and the four
ports run `n0, n1, s1, s0`, so the two lower names swap.  If the printing order were used as
the cyclic label, `adjacentB` would pair `n0` with `s1` — a diagonal, which is exactly the
pair a code calls a *passage* — and the joints a code does write, `n0s0` and `n1s1`, would
come out as the model's *opposite* pairs.  `toZMod4` is the labelling under which the code's
joints are the model's adjacent pairs; the theorems below say so, so that two encodings do
not sit in the repository disagreeing.

The scope is the port labelling only.  `Gauss.port` answers a different question — which of
the four ports a Gauss visit enters at — and is not the same map.
-/

@[expose] public section

namespace Neuna.Representations

open Neuna.CombinatorialMaps

/-- A port name in the crossing's cyclic order, read clockwise from the upper left. -/
def PortName.toZMod4 : PortName → ZMod 4
  | .n0 => 0
  | .n1 => 1
  | .s0 => 3
  | .s1 => 2

/-- The inverse bridge, for printing: a port's cyclic label read back as a port name. -/
def PortName.ofZMod4 (i : ZMod 4) : PortName :=
  if i = 0 then .n0 else if i = 1 then .n1 else if i = 2 then .s1 else .s0

/-- Reading a port name back gives the label it came from. -/
theorem PortName.ofZMod4_toZMod4 (p : PortName) : PortName.ofZMod4 p.toZMod4 = p := by
  cases p <;> rfl

/-- The label read back as a port name is the label itself. -/
theorem PortName.toZMod4_ofZMod4 (i : ZMod 4) : (PortName.ofZMod4 i).toZMod4 = i := by
  fin_cases i <;> rfl

/-- The four port names, so that the bridge can be settled by enumeration. -/
instance : Fintype PortName :=
  ⟨{.n0, .n1, .s0, .s1}, by intro p; cases p <;> simp⟩

/-- The cyclic label is the printing order on the upper ports. -/
theorem PortName.rank_upper :
    (PortName.rank .n0 : ZMod 4) = PortName.toZMod4 .n0 ∧
      (PortName.rank .n1 : ZMod 4) = PortName.toZMod4 .n1 := by decide

/-- The printing order is the reverse of the cyclic order on the lower ports, which is the
whole disagreement. -/
theorem PortName.rank_lower :
    (PortName.rank .s0 : ZMod 4) ≠ PortName.toZMod4 .s0 ∧
      (PortName.rank .s1 : ZMod 4) ≠ PortName.toZMod4 .s1 := by decide

/-- The printing order and the cyclic order are two different labellings of the same four
ports. -/
theorem PortName.rank_ne_toZMod4 :
    (PortName.rank .s0 : ZMod 4) = 2 ∧ (PortName.rank .s1 : ZMod 4) = 3 ∧
      PortName.toZMod4 .s0 = 3 ∧ PortName.toZMod4 .s1 = 2 := by decide

/-- The bridge is injective. -/
theorem PortName.toZMod4_injective : Function.Injective PortName.toZMod4 := by decide

/-- The bridge is a bijection onto the four ports. -/
theorem PortName.toZMod4_bijective : Function.Bijective PortName.toZMod4 :=
  ⟨PortName.toZMod4_injective, by decide⟩

/-- Reading the printing order as the cyclic label would pair `n0` with `s1`, a diagonal,
which is exactly what a code calls a passage.  This is why the bridge is not the identity. -/
theorem rank_order_pairs_diagonally :
    (3 : ZMod 4) - (PortName.rank .n0 : ZMod 4) = (PortName.rank .s1 : ZMod 4) := by decide

/-- Under the bridge, `adjacentB` pairs each upper port with the lower port below it. -/
theorem bridge_pairs_columnwise :
    (3 : ZMod 4) - PortName.toZMod4 .n0 = PortName.toZMod4 .s0 ∧
      (3 : ZMod 4) - PortName.toZMod4 .n1 = PortName.toZMod4 .s1 := by decide

/-- `adjacentA` at a crossing acts on the port alone: it pairs the two upper ports and the
two lower ports. -/
theorem adjacentA_snd {n : ℕ} (v : Fin n) (p : ZMod 4) :
    (adjacentA (v, p)).2 = 1 - p := rfl

/-- `adjacentB` at a crossing acts on the port alone: it pairs across. -/
theorem adjacentB_snd {n : ℕ} (v : Fin n) (p : ZMod 4) :
    (adjacentB (v, p)).2 = 3 - p := rfl

/-- `opposite` at a crossing acts on the port alone. -/
theorem opposite_snd {n : ℕ} (v : Fin n) (p : ZMod 4) :
    (opposite (v, p)).2 = p + 2 := rfl

/-- A pair of distinct ports is a joint exactly when the model calls it adjacent: the two
ports are darts paired by `adjacentA` or by `adjacentB` at their crossing. -/
theorem joint_iff_adjacent {n : ℕ} (v : Fin n) (p q : PortName) (h : p ≠ q) :
    (Joint.ofPorts 1 p q).adjacent = true ↔
      (adjacentA (v, p.toZMod4)).2 = q.toZMod4 ∨
        (adjacentB (v, p.toZMod4)).2 = q.toZMod4 := by
  rw [adjacentA_snd, adjacentB_snd]
  clear v
  revert p q
  decide

/-- A pair of distinct ports is a passage exactly when the model calls the two darts
opposite. -/
theorem passage_iff_opposite {n : ℕ} (v : Fin n) (p q : PortName) (h : p ≠ q) :
    (Joint.ofPorts 1 p q).adjacent = false ↔
      (opposite (v, p.toZMod4)).2 = q.toZMod4 := by
  rw [opposite_snd]
  clear v
  revert p q
  decide

/-- Joints and passages are complementary: a pair of distinct ports is exactly one of
them.  This is the predicate the code's parser applies, stated against the model. -/
theorem joint_xor_passage (p q : PortName) (h : p ≠ q) :
    (Joint.ofPorts 1 p q).adjacent = true ↔ q.toZMod4 ≠ p.toZMod4 + 2 := by
  revert p q
  decide

end Neuna.Representations
