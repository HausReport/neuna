/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

import Mathlib

/-! Standalone Gauss-code scratch example. -/

@[expose] public section

-- Runtime regression commands are intentional in this test/fixture module.
set_option linter.hashCommand false

inductive Strand where
  | over
  | under
  deriving Repr, DecidableEq

inductive Sign where
  | positive
  | negative
  deriving Repr, DecidableEq

structure Encounter where
  crossing : Nat
  strand : Strand
  sign : Sign
  deriving Repr, DecidableEq

abbrev Component := List Encounter
abbrev LinkDiagram := List Component

def unknot : LinkDiagram := [[]]

def hopf : LinkDiagram :=
  [
    [⟨1, .over, .positive⟩,
     ⟨2, .under, .positive⟩],
    [⟨2, .over, .positive⟩,
     ⟨1, .under, .positive⟩]
  ]

#eval hopf

theorem unknot_has_one_component :
    unknot.length = 1 := by
  rfl
