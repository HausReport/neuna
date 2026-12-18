module

public import QuadDart.Representations.Equivalence
public import Neuna.Knots.Unlink

/-!
# Import and export of crossing-free links
-/

public section

namespace QuadDart.Representations

open Neuna.CombinatorialMaps
open Neuna
open Neuna.Representations

theorem export_unlink_wellFormed (m : ℕ) (hm : 0 < m) :
    WellFormed (toNeuna (OrientedDiagram.unlink m)) := by
  rw [toNeuna_unlink]
  exact unlink_wellFormed m hm

theorem import_unlink (m : ℕ) (hm : 0 < m) :
    ∃ B, fromNeuna (unlink m) = some B ∧ B.n = 0 ∧ B.diagram.freeCircles = m := by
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
  unfold fromNeuna Gauss.candidate
  rw [hw, hf]
  rw [show (List.map Encounter.crossing []).eraseDups = [] from rfl]
  dsimp only
  rw [hc]
  simp [Gauss.assemble, Gauss.slot, BasedDiagram.toNeuna]

end QuadDart.Representations
