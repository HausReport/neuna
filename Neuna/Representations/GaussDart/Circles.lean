/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussDart.Equivalence
public import Neuna.Knots.Unlink

/-!
# Import and export of crossing-free links
-/

public section

namespace Neuna.Representations.GaussDart

open Neuna.Clean

open Neuna.CombinatorialMaps
open Neuna
open Neuna.Representations

theorem export_unlink_wellFormed (m : ℕ) (hm : 0 < m) :
    WellFormed (toGaussCode (OrientedDiagram.unlink m)) := by
  rw [toGaussCode_unlink]
  exact unlink_wellFormed m hm

theorem import_unlink (m : ℕ) (hm : 0 < m) :
    ∃ B, fromGaussCode (unlink m) = some B ∧ B.n = 0 ∧ B.diagram.freeCircleTotal = m := by
  have hw := (wellFormedCheck_eq_true_iff _).mpr (unlink_wellFormed m hm)
  have hf : encounters (unlink m) = [] := by simp [encounters, unlink]
  have hc : (unlink m).mapM (List.mapM (Gauss.locate [])) =
      some (List.replicate m []) := by
    clear hw hf hm
    induction m with
    | zero => rfl
    | succ k ih =>
      unfold unlink at *
      simp [List.replicate_succ, List.mapM_cons, ih]
  unfold unlink at hw hf hc ⊢
  unfold fromGaussCode Gauss.candidate
  rw [hw, hf]
  rw [show (List.map Encounter.crossing []).eraseDups = [] from rfl]
  dsimp only
  rw [hc]
  simp [Gauss.assemble, Gauss.slot, BasedDiagram.toGaussCode,
    OrientedDiagram.freeCircleTotal, Neuna.Clean.Circle.count]

end Neuna.Representations.GaussDart
