/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.GroupTheory.Rebasing
public import Neuna.Representations.GaussDart.Export

/-!
# Recovering traversals from cyclic wiring

The combinatorial input to assembly must visit one dart from every
opposite pair exactly once. No assumptions on labels or signs are needed.
-/

public section

namespace Neuna.Representations.GaussDart.Gauss

open Neuna.Clean

open Neuna.CombinatorialMaps Neuna.CombinatorialMaps.Traversal

variable {n : ℕ} {cs : List (List (Dart n))}

private theorem lookup_pair {α β : Type*} [DecidableEq α] {l : List (α × β)}
    (h : (l.map Prod.fst).Nodup) {a b} (hm : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨u, v⟩ := x
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.lookup_cons]
    rcases List.mem_cons.mp hm with he | he
    · cases he
      simp
    · have hn : a ≠ u := fun he' => h.1 (List.mem_map.mpr ⟨(a, b), he, he'⟩)
      rw [show (a == u) = false by simpa using hn]
      exact ih h.2 he

theorem outgoing_wires :
    (cs.flatMap wires).map Prod.fst = cs.flatten.map opposite := by
  rw [List.map_flatMap, List.flatMap_def, List.map_flatten]
  congr 1
  apply List.map_inj_left.mpr
  intro c _
  exact List.map_fst_zip (by simp)

theorem incoming_wires :
    ((cs.flatMap wires).map Prod.snd).Perm cs.flatten := by
  rw [List.map_flatMap, ← List.flatMap_id]
  apply List.Perm.flatMap_left
  intro c _
  rw [wires, List.map_snd_zip (by simp)]
  exact List.rotate_perm _ _

/-- Assembly realizes every supplied outgoing-to-incoming edge when
no input dart is repeated. -/
theorem edge_of_wire (hn : cs.flatten.Nodup) {a b : Dart n}
    (h : (a, b) ∈ cs.flatMap wires) :
    wireMap (cs.flatMap wires) a = b := by
  have hk : ((cs.flatMap wires).map Prod.fst).Nodup := by
    rw [outgoing_wires]
    exact hn.map opposite_involutive.injective
  simp [wireMap, lookup_pair hk h]

theorem successors (hn : cs.flatten.Nodup) (D : OrientedDiagram n)
    (he : ∀ a, D.edge a = wireMap (cs.flatMap wires) a)
    {c} (hc : c ∈ cs) : c.map (incomingPerm D) = c.rotate 1 := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have ht : i < (wires c).length := by simpa [wires] using hj
  have hm := List.getElem_mem ht
  unfold wires at ht hm
  rw [List.getElem_zip, List.getElem_map] at hm
  rw [List.getElem_map]
  exact (he _).trans (edge_of_wire hn (List.mem_flatMap.mpr ⟨c, hc, hm⟩))

/-- Starting from the supplied basepoint recovers the entire component
in its original order, including the singleton case. -/
theorem recover_cycle (hn : cs.flatten.Nodup) (D : OrientedDiagram n)
    (he : ∀ a, D.edge a = wireMap (cs.flatMap wires) a)
    {d ds} (hc : d :: ds ∈ cs) : cycle (incomingPerm D) d = d :: ds :=
  cycle_of_rotate _ ((List.nodup_flatten.mp hn).1 _ hc) (successors hn D he hc)

/-- The transversal condition partitions the darts into incoming and outgoing. -/
@[expose] def Transversal (cs : List (List (Dart n))) : Prop :=
  cs.flatten.Nodup ∧ ∀ d : Dart n, opposite d ∈ cs.flatten ↔ d ∉ cs.flatten

private theorem outgoing_iff (h : Transversal cs) (d : Dart n) :
    d ∈ (cs.flatMap wires).map Prod.fst ↔ d ∉ cs.flatten := by
  rw [outgoing_wires, ← h.2, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [opposite_involutive]
  · exact fun hx => ⟨_, hx, opposite_involutive _⟩

private theorem reverse_edge (h : Transversal cs) {a b : Dart n}
    (hm : (a, b) ∈ cs.flatMap wires) : wireMap (cs.flatMap wires) b = a := by
  have hb : b ∈ cs.flatten :=
    incoming_wires.mem_iff.mp (List.mem_map.mpr ⟨_, hm, rfl⟩)
  have hnone : (cs.flatMap wires).lookup b = none := by
    apply List.lookup_eq_none_iff.mpr
    intro x hx
    have hn : b ≠ x.1 :=
      fun he => (outgoing_iff h b).mp (List.mem_map.mpr ⟨_, hx, he.symm⟩) hb
    simpa using hn
  have hk : (((cs.flatMap wires).map Prod.swap).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact incoming_wires.nodup_iff.mpr h.1
  have hr := lookup_pair hk (show (b, a) ∈ (cs.flatMap wires).map Prod.swap from
    List.mem_map.mpr ⟨_, hm, rfl⟩)
  simp [wireMap, hnone, hr]

/-- Every transversal assembles to a certified oriented map. -/
theorem assemble_exists (h : Transversal cs) :
    ∃ D, assemble cs = some D ∧ ∀ a, D.edge a = wireMap (cs.flatMap wires) a := by
  let edge := wireMap (cs.flatMap wires)
  let inc := fun d => cs.flatten.contains d
  have step (d) : edge (edge d) = d ∧ inc (edge d) = !inc d := by
    by_cases hd : d ∈ cs.flatten
    · obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp (incoming_wires.mem_iff.mpr hd)
      have ha := (outgoing_iff h a).mp (List.mem_map.mpr ⟨_, hm, rfl⟩)
      change b ∈ cs.flatten at hd
      change edge (edge b) = b ∧ inc (edge b) = !inc b
      rw [show edge b = a from reverse_edge h hm]
      exact ⟨edge_of_wire h.1 hm, by simp [inc, -List.mem_flatten, hd, ha]⟩
    · obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp ((outgoing_iff h d).mpr hd)
      have hb : b ∈ cs.flatten := incoming_wires.mem_iff.mp (List.mem_map.mpr ⟨_, hm, rfl⟩)
      change a ∉ cs.flatten at hd
      change edge (edge a) = a ∧ inc (edge a) = !inc a
      rw [show edge a = b from edge_of_wire h.1 hm]
      exact ⟨reverse_edge h hm, by simp [inc, -List.mem_flatten, hd, hb]⟩
  have hn (d) : edge d ≠ d := by
    intro he
    have ht := (step d).2
    rw [he] at ht
    cases hv : inc d <;> simp [hv] at ht
  have ho (d) : inc (opposite d) = !inc d := by
    apply Bool.eq_iff_iff.mpr
    simp [inc, -List.mem_flatten, h.2]
  unfold assemble
  dsimp only
  split
  · exact ⟨_, rfl, fun _ => rfl⟩
  · rename_i hbad
    exact (hbad ⟨fun d => (step d).1, hn, fun d => (step d).2, ho⟩).elim

end Neuna.Representations.GaussDart.Gauss
