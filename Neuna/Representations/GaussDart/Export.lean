/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussDart.Basic

/-!
# Exact coverage of oriented Gauss traversals

The incoming darts form an invariant subset of the dart permutation.
The exported encounters are a permutation of the two local visits per vertex.
-/

@[expose] public section

namespace Neuna.Representations.GaussDart

open Neuna.Clean

open Neuna.CombinatorialMaps

open Neuna Neuna.CombinatorialMaps.Traversal
open Neuna.Representations

variable {n : ℕ} (D : OrientedDiagram n)

namespace Gauss

/-- Choose the incoming end of an opposite pair. -/
def enter (d : Dart n) : Dart n := if D.incoming d then d else opposite d

theorem enter_incoming (d : Dart n) : D.incoming (enter D d) = true := by
  unfold enter
  split <;> simp_all [D.consistent.2]

@[simp] theorem enter_vertex (d : Dart n) : (enter D d).1 = d.1 := by
  unfold enter
  split <;> rfl

theorem enter_opposite (d : Dart n) : enter D (opposite d) = enter D d := by
  simp only [enter, D.consistent.2, opposite_involutive d]
  cases D.incoming d <;> rfl

def pair (v : Fin n) : List (Dart n) := [enter D (v, 0), enter D (v, 1)]

theorem visits_eq : visits D = (List.finRange n).flatMap (pair D) := rfl

theorem pair_vertex {v : Fin n} {d : Dart n} (h : d ∈ pair D v) : d.1 = v := by
  simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rw [enter_vertex]

theorem mem_visits {d : Dart n} : d ∈ visits D ↔ D.incoming d = true := by
  rw [visits_eq, List.mem_flatMap]
  constructor
  · rintro ⟨v, _, h⟩
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> apply enter_incoming
  · intro h
    refine ⟨d.1, List.mem_finRange _, ?_⟩
    have he : enter D d = d := by simp [enter, h]
    suffices enter D d ∈ pair D d.1 by rwa [he] at this
    obtain ⟨v, i⟩ := d
    have hall : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 0 + 2 ∨ j = 1 + 2 := by decide
    rcases hall i with rfl | rfl | rfl | rfl
    · simp [pair]
    · simp [pair]
    · change enter D (opposite (v, 0)) ∈ pair D v
      simp [enter_opposite, pair]
    · change enter D (opposite (v, 1)) ∈ pair D v
      simp [enter_opposite, pair]

theorem pair_strands (v : Fin n) :
    isOver D (enter D (v, 0)) = D.over v ∧
    isOver D (enter D (v, 1)) = !D.over v := by
  unfold enter
  split <;> split <;> cases h : D.over v <;>
    simp only [isOver, opposite, h] <;> decide

theorem visits_nodup : (visits D).Nodup := by
  rw [visits_eq, List.nodup_flatMap]
  constructor
  · intro v _
    have h : enter D (v, 0) ≠ enter D (v, 1) := by
      intro he
      have hh := congrArg (isOver D) he
      rw [(pair_strands D v).1, (pair_strands D v).2] at hh
      cases hv : D.over v <;> simp [hv] at hh
    simp [pair, h]
  · apply (List.nodup_finRange n).imp
    intro a b hab d ha hb
    exact hab ((pair_vertex D ha).symm.trans (pair_vertex D hb))

@[simp] theorem visits_length : (visits D).length = 2 * n := by
  simp [visits_eq, List.length_flatMap, pair, Nat.mul_comm]

theorem visits_closed (d : Dart n) (h : d ∈ visits D) : incomingPerm D d ∈ visits D := by
  rw [mem_visits]
  exact (nextIncoming_orientation D d).trans ((mem_visits D).mp h)

theorem orbit_eq_cycle {d : Dart n} (hd : d ∈ visits D) :
    orbit D d (2 * n) d = cycle (incomingPerm D) d := by
  apply bounded_eq_cycle
  simpa using period_le_length _ (visits_closed D) hd

theorem traversal_perm :
    ((starts (incomingPerm D) (2 * n) [] (visits D)).flatMap
      (cycle (incomingPerm D))).Perm (visits D) :=
  flatten_perm _ (visits_nodup D) (visits_closed D) (visits_length D).le

end Gauss

open Gauss

theorem BasedDiagram.walk_eq (B : BasedDiagram) (k : ℕ) (d : Dart B.n) :
    B.walk k d =
      (Neuna.CombinatorialMaps.Traversal.walk (incomingPerm B.diagram) k d).map B.read := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [BasedDiagram.walk, walk_succ, List.map_cons, ih]
    rfl

theorem encounters_perm :
    (encounters (toGaussCode D)).Perm ((visits D).map (withDefaultBases D).read) := by
  apply List.Perm.trans _ ((traversal_perm D).map (withDefaultBases D).read)
  apply List.Perm.of_eq
  simp only [encounters, toGaussCode, BasedDiagram.toGaussCode, withDefaultBases, traversals,
    List.map_append, List.map_replicate, List.flatten_append, List.flatten_replicate_nil,
    List.append_nil, List.map_map, List.flatMap_def, List.map_flatten]
  congr 1
  apply List.map_inj_left.mpr
  intro d hd
  have hv := starts_subset _ _ _ _ hd
  simp only [Function.comp_apply, orbit_eq_cycle D hv, BasedDiagram.walk_eq, length_cycle]
  rfl

theorem encounters_length : (encounters (toGaussCode D)).length = 2 * n := by
  erw [(encounters_perm D).length_eq, List.length_map, visits_length]

/-- Each vertex contributes one encounter of each strand, sharing the same sign. -/
theorem read_pair (v : Fin n) :
    ((pair D v).map (withDefaultBases D).read).Perm
      [⟨v.val + 1, .over, crossingSign D v⟩, ⟨v.val + 1, .under, crossingSign D v⟩] := by
  simp only [pair, List.map_cons, List.map_nil, BasedDiagram.read, withDefaultBases,
    enter_vertex, (pair_strands D v).1, (pair_strands D v).2]
  cases D.over v
  · exact List.Perm.swap _ _ _
  · exact List.Perm.refl _

def vertexCode (v : Fin n) : Component :=
  [⟨v.val + 1, .over, crossingSign D v⟩, ⟨v.val + 1, .under, crossingSign D v⟩]

theorem encounters_perm_vertices :
    (encounters (toGaussCode D)).Perm ((List.finRange n).flatMap (vertexCode D)) := by
  apply (encounters_perm D).trans
  erw [visits_eq, List.map_flatMap]
  generalize List.finRange n = vs
  induction vs with
  | nil => exact List.Perm.refl _
  | cons v vs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (read_pair D v).append ih

theorem count_crossing (v : Fin n) :
    (encounters (toGaussCode D)).countP (fun e => decide (e.crossing = v.val + 1)) = 2 := by
  rw [(encounters_perm_vertices D).countP_eq, List.countP_flatMap,
    List.sum_map_eq_nsmul_single v]
  · rw [List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange v), one_smul]
    simp [vertexCode]
  · intro w hw _
    have h : w.val ≠ v.val := fun he => hw (Fin.ext he)
    simp [vertexCode, h]

theorem export_nonempty_iff : toGaussCode D ≠ [] ↔ 0 < n ∨ 0 < D.freeCircleTotal := by
  constructor
  · contrapose!
    rintro ⟨hn, hc⟩
    obtain rfl := Nat.eq_zero_of_le_zero hn
    simp [toGaussCode, BasedDiagram.toGaussCode, withDefaultBases, visits, traversals, starts,
      Nat.eq_zero_of_le_zero hc]
  · rintro (hn | hc) h
    · have he := encounters_length D
      rw [h] at he
      simp [encounters] at he
      omega
    · simp [toGaussCode, BasedDiagram.toGaussCode, withDefaultBases] at h
      omega

/-- Exact domain of the exporter. The empty map with no free circles is
the only oriented diagram that exports to a structurally invalid code. -/
theorem toGaussCode_wellFormed_iff :
    WellFormed (toGaussCode D) ↔ 0 < n ∨ 0 < D.freeCircleTotal := by
  refine ⟨fun h => (export_nonempty_iff D).mp h.1, fun h => ⟨(export_nonempty_iff D).mpr h, ?_⟩⟩
  intro e he
  rw [(encounters_perm_vertices D).mem_iff, List.mem_flatMap] at he
  obtain ⟨v, hv, he⟩ := he
  simp only [vertexCode, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨Nat.succ_pos _, count_crossing D v, (encounters_perm_vertices D).mem_iff.mpr ?_⟩
    exact List.mem_flatMap.mpr ⟨v, hv, List.mem_cons_of_mem _ List.mem_cons_self⟩
  · refine ⟨Nat.succ_pos _, count_crossing D v, (encounters_perm_vertices D).mem_iff.mpr ?_⟩
    exact List.mem_flatMap.mpr ⟨v, hv, List.mem_cons_self⟩

end Neuna.Representations.GaussDart
