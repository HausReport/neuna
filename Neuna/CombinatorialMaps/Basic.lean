module

public import Mathlib
set_option linter.style.header false
/-!
Combinatorial maps of 4-valent graphs.
-/
@[expose] public section

namespace Neuna.CombinatorialMaps

variable {n : ℕ}

/-- A half-edge identified by its vertex and cyclic port number. -/
abbrev Dart (n : ℕ) := Fin n × ZMod 4

/-- Rotate a dart clockwise by one port. -/
def rotate (d : Dart n) : Dart n :=
  (d.1, d.2 + 1)

/-- Rotate a dart counterclockwise by one port. -/
def rotateBack (d : Dart n) : Dart n :=
  (d.1, d.2 - 1)

@[simp] theorem rotate_zero (v : Fin n) : rotate (v, 0) = (v, 1) := by
  simp [rotate]

@[simp] theorem rotate_two (v : Fin n) : rotate (v, 2) = (v, 3) := by
  simp only [rotate]
  rw [show (2 : ZMod 4) + 1 = 3 from by decide]

/-- Return the opposite dart at the same vertex. -/
def opposite (d : Dart n) : Dart n :=
  (d.1, d.2 + 2)

/-- A wiring of the darts of a 4-valent graph. -/
structure Map4 (n : ℕ) where
  edge : Equiv.Perm (Dart n)
  edge_involutive : Function.Involutive edge
  edge_no_fixed : ∀ d, edge d ≠ d

/-- Every interior dart, ordered by crossing then port. -/
def interiorDarts (n : ℕ) : List (Dart n) :=
  (List.finRange n).flatMap fun v => (List.finRange 4).map fun p => (v, (p.val : ZMod 4))

theorem opposite_involutive :
    Function.Involutive (opposite (n := n)) := by
  intro d
  unfold opposite
  change (d.1, (d.2 + 2) + 2) = (d.1, d.2)
  have h : (2 : ZMod 4) + 2 = 0 := by
    decide
  simp [add_comm, add_left_comm, h]

theorem opposite_no_fixed (d : Dart n) :
  opposite d ≠ d := by
  unfold opposite
  change (d.1, d.2 + 2) ≠ (d.1, d.2)
  have h : ∀ i : ZMod 4, i + 2 ≠ i := by
    decide
  intro heq
  have h2 := congrArg Prod.snd heq
  exact h d.2 h2

/-- The permutation exchanging opposite darts. -/
def oppositePerm (n : ℕ) : Equiv.Perm (Dart n) where
  toFun := opposite
  invFun := opposite
  left_inv := opposite_involutive
  right_inv := opposite_involutive

/-- Pair every dart with its opposite at the same vertex. -/
def oppositeMap (n : ℕ) : Map4 n where
  edge := oppositePerm n
  edge_involutive := opposite_involutive
  edge_no_fixed := opposite_no_fixed

/-- The first adjacent pairing of darts. -/
def adjacentA (d : Dart n) : Dart n :=
  (d.1, 1 - d.2)

/-- The second adjacent pairing of darts. -/
def adjacentB (d : Dart n) : Dart n :=
  (d.1, 3 - d.2)

theorem adjacentA_involutive :
    Function.Involutive (adjacentA (n := n)) := by
  intro d
  unfold adjacentA
  change ((d.1, 1 - d.2).1, 1 - (d.1, 1 - d.2).2) = (d.1, d.2)
  simp

theorem adjacentA_no_fixed (d : Dart n) :
    adjacentA d ≠ d := by
  unfold adjacentA
  change (d.1, 1 - d.2) ≠ (d.1, d.2)
  have h : ∀ i : ZMod 4, 1 - i ≠ i := by
    decide
  intro heq
  have h2 := congrArg Prod.snd heq
  exact h d.2 h2

theorem adjacentB_involutive :
    Function.Involutive (adjacentB (n := n)) := by
  intro d
  unfold adjacentB
  change ((d.1, 3 - d.2).1, 3 - (d.1, 3 - d.2).2) = (d.1, d.2)
  simp

theorem adjacentB_no_fixed (d : Dart n) :
    adjacentB d ≠ d := by
  unfold adjacentB
  change (d.1, 3 - d.2) ≠ (d.1, d.2)
  have h : ∀ i : ZMod 4, 3 - i ≠ i := by
    decide
  intro heq
  have h2 := congrArg Prod.snd heq
  exact h d.2 h2

def adjacentAPerm (n : ℕ) : Equiv.Perm (Dart n) where
  toFun := adjacentA
  invFun := adjacentA
  left_inv := adjacentA_involutive
  right_inv := adjacentA_involutive

def adjacentAMap (n : ℕ) : Map4 n where
  edge := adjacentAPerm n
  edge_involutive := adjacentA_involutive
  edge_no_fixed := adjacentA_no_fixed

def adjacentBPerm (n : ℕ) : Equiv.Perm (Dart n) where
  toFun := adjacentB
  invFun := adjacentB
  left_inv := adjacentB_involutive
  right_inv := adjacentB_involutive

def adjacentBMap (n : ℕ) : Map4 n where
  edge := adjacentBPerm n
  edge_involutive := adjacentB_involutive
  edge_no_fixed := adjacentB_no_fixed

def faceNext (M : Map4 n) (d : Dart n) : Dart n :=
  rotate (M.edge d)

/-- The cyclic rotation permutation on darts. -/
def rotatePerm (n : ℕ) : Equiv.Perm (Dart n) where
  toFun := rotate
  invFun := rotateBack
  left_inv := by
    intro d
    simp [rotate, rotateBack]
  right_inv := by
    intro d
    simp [rotate, rotateBack]






/- #eval (oppositeMap 1).edge (0, 0)  -- (0, 2)
#eval (oppositeMap 1).edge (0, 2)  -- (0, 0)

#eval (oppositeMap 10).edge (7, 3) -- (7, 1)
 -/
end Neuna.CombinatorialMaps
