/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Tangle
public import Neuna.IO.DiagramCatalog
public meta import Neuna.FRED.Tangle
public meta import Neuna.IO.DiagramCatalog

/-! Catalog-backed regressions for generated collision observations at each tree depth.
These runtime checks read built FRED nodes; they do not recompute smoothing or collisions.
Run from the repository root so the shipped catalog is available. -/

public section
namespace Tests.FREDCollisionDistribution

open Neuna Neuna.Representations Neuna.FRED

/-- Expected generated collision multiplicities from the root through depth three. -/
def expected : List (Multiset Nat) :=
  [[0], [0, 2], [0, 2, 2, 4], [0, 2, 2, 2, 4, 4, 4, 6]]

/-- Group the existing node observations by their recorded depth, retaining multiplicity. -/
def collisionCountsByDepth {τ : Type} (tree : FRED.Tree (SmoothingNode τ Obs)) :
    List (Multiset Nat) :=
  let samples := tree.fold
    (fun node => [(node.address.row, node.statistics.collisions)])
    (fun node left right => (node.address.row, node.statistics.collisions) :: (left ++ right))
  (List.range 4).map fun depth =>
    ((samples.filterMap fun (row, count) => if row = depth then some count else none) :
      Multiset Nat)

/-- Load one shipped tangle and check both schedules, building each tree exactly once.
A mismatch names the catalog entry and schedule and reports every depth's actual counts. -/
def checkCatalog (name : String) : IO Unit := do
  match ← Neuna.IO.DiagramCatalog.loadTangle name with
  | .error error => throw (IO.userError s!"{name}: {error}")
  | .ok ⟨n, m, source⟩ =>
    unless n == 3 && m == 3 do
      throw (IO.userError s!"{name}: expected 3 crossings and 3 boundary arcs, got {n}, {m}")
    for schedule in [[0, 1, 2], [0, 2, 1]] do
      let tree := FRED (TangleTrace.root source) schedule
      let actual := collisionCountsByDepth tree
      unless decide (actual = expected) do
        let observed := actual.map (fun counts => counts.sort (· ≤ ·))
        let wanted := expected.map (fun counts => counts.sort (· ≤ ·))
        throw (IO.userError (s!"{name}, schedule {reprStr schedule}: generated collision counts " ++
          s!"by depth were {reprStr observed}; expected {reprStr wanted}"))

#eval checkCatalog "omega_3a_left"
#eval checkCatalog "omega_3a_right"

end Tests.FREDCollisionDistribution
