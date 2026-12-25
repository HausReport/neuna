/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussCodeIO
public meta import Neuna.Representations.GaussCodeIO

/-!
# Directed crossing-free circles in the code grammar

Regressions for the four markers of an isolated circle: `[+]`, `[-]`, `[?]` and `[]`.
`Component` is a list of encounters, so the sense cannot live in the component itself;
`DirectedDiagram` carries it alongside as a `Marker`.

The code checks are interpreter checks rather than `decide` goals: instance search for
equality of `Except` values lands on a batteries instance whose `decEq` will not reduce, so
the kernel is never handed a `true` or `false` to inspect. The functions checked are the
elaborated ones, and the theorems below carry the kernel-checked part.
-/

@[expose] public section

namespace Tests.DirectedCircles

open Neuna.Representations

-- `[+]` is a counterclockwise circle.
#guard match parseDirectedCode "[+]" with | .ok ⟨[[]], [.plus]⟩ => true | _ => false

-- `[-]` is a clockwise circle.
#guard match parseDirectedCode "[-]" with | .ok ⟨[[]], [.minus]⟩ => true | _ => false

-- A plain `[]` records that no sense was supplied.
#guard match parseDirectedCode "[[]]" with | .ok ⟨[[]], [.bare]⟩ => true | _ => false

-- `[?]` records a circle whose arrows conflict, which the bare spelling does not.
#guard match parseDirectedCode "[[?]]" with | .ok ⟨[[]], [.collided]⟩ => true | _ => false

-- Markers are collected in component order, with no entry for a crossing component.
#guard match parseDirectedCode "[[],[+],[],[?]]" with
  | .ok ⟨[[], [], [], []], [.bare, .plus, .bare, .collided]⟩ => true
  | _ => false

-- Printing restores the marker it was given.
#guard match printDirectedCode ⟨[[]], [.plus]⟩ with | .ok "[+]" => true | _ => false
#guard match printDirectedCode ⟨[[]], [.minus]⟩ with | .ok "[-]" => true | _ => false

-- A conflicted circle writes `?` and a bare one writes nothing, so a code carrying the
-- difference can be read back with it intact.
#guard match printDirectedCode ⟨[[]], [.collided]⟩ with | .ok "[?]" => true | _ => false
#guard match printDirectedCode ⟨[[], []], [.bare, .collided]⟩ with
  | .ok "[[],[?]]" => true
  | _ => false

-- The text round-trips on this code, markers and order included.
#guard match parseDirectedCode "[[],[?],[+]]" with
  | .ok d => (match printDirectedCode d with | .ok "[[],[?],[+]]" => true | _ => false)
  | _ => false

-- The undirected entry point still rejects a marker it cannot represent.
#guard match parseCode "[+]" with
  | .error "expected O or U encounter" => true
  | _ => false

-- A missing marker entry is refused rather than guessed.
#guard match printDirectedCode ⟨[[]], []⟩ with
  | .error _ => true
  | .ok _ => false

/-- A conflicted circle is not an unoriented one, which is why the code can carry the
difference at all: `[?]` and `[]` name different markers. -/
theorem collided_ne_bare : (Marker.collided : Marker) ≠ .bare := by decide

/-- Reversing a `?` circle leaves it `?`, so mirroring a code cannot turn a conflict into a
sign. -/
theorem flip_collided : (Marker.collided).flip = .collided := rfl

/-- A `?` circle is not directed, so `DirectedDiagram.Directed` refuses it. -/
theorem collided_not_directed : ¬ (Marker.collided).IsDirected := by decide

end Tests.DirectedCircles
