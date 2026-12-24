/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussCodeIO

/-!
# Directed crossing-free circles in the code grammar

Regressions for `[+]` and `[-]`, which record the direction of an isolated circle.
`Component` is a list of encounters, so the direction cannot live in the component
itself; `DirectedDiagram` carries it alongside.
-/

@[expose] public section

namespace Tests.DirectedCircles

open Neuna.Representations

/-- `[+]` is a counterclockwise circle. -/
example : parseDirectedCode "[+]" = .ok ⟨[[]], [some .ccw]⟩ := by decide

/-- `[-]` is a clockwise circle. -/
example : parseDirectedCode "[-]" = .ok ⟨[[]], [some .cw]⟩ := by decide

/-- A plain `[]` stays undirected. -/
example : parseDirectedCode "[[]]" = .ok ⟨[[]], [none]⟩ := by decide

/-- Directions are collected in component order, with no entry for a crossing component. -/
example : parseDirectedCode "[[],[+],[]]" =
    .ok ⟨[[], [], []], [none, some .ccw, none]⟩ := by decide

/-- Printing restores the markers. -/
example : printDirectedCode ⟨[[]], [some .ccw]⟩ = .ok "[+]" := by decide

example : printDirectedCode ⟨[[]], [some .cw]⟩ = .ok "[-]" := by decide

/-- The undirected entry point still rejects a marker it cannot represent. -/
example : parseCode "[+]" = .error "expected O or U encounter" := by decide

/-- A missing direction entry is refused rather than guessed. -/
#guard match printDirectedCode ⟨[[]], []⟩ with
  | .error _ => true
  | .ok _ => false

end Tests.DirectedCircles
