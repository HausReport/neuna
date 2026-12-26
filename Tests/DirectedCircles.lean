/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussCodeIO
public import Neuna.Representations.GaussDart.Basic
meta import Neuna.Representations.GaussDart.Basic
public meta import Neuna.Representations.GaussCodeIO

/-!
# Directed crossing-free circles in the code grammar

Regressions for the four markers of an isolated circle: `[+]`, `[-]`, `[?]` and `[]`.
`Component` is a list of encounters, so the sense cannot live in the component itself;
`DirectedDiagram` carries it alongside as a `Circle`.

The code checks are interpreter checks rather than `decide` goals: instance search for
equality of `Except` values lands on a batteries instance whose `decEq` will not reduce, so
the kernel is never handed a `true` or `false` to inspect. The functions checked are the
elaborated ones, and the theorems below carry the kernel-checked part.
-/

@[expose] public section

namespace Tests.DirectedCircles

open Neuna
open Neuna.Clean
open Neuna.Representations

-- `[+]` is a counterclockwise circle.
#guard match parseDirectedCode "[+]" with | .ok ⟨[[]], [c]⟩ => c == Circle.positive | _ => false

-- `[-]` is a clockwise circle.
#guard match parseDirectedCode "[-]" with | .ok ⟨[[]], [c]⟩ => c == Circle.negative | _ => false

-- A plain `[]` records that no sense was supplied.
#guard match parseDirectedCode "[[]]" with | .ok ⟨[[]], [c]⟩ => c == Circle.unoriented | _ => false

-- `[?]` records a circle whose arrows conflict, which the bare spelling does not.
#guard match parseDirectedCode "[[?]]" with
  | .ok ⟨[[]], [c]⟩ => c == Circle.collided []
  | _ => false

-- Markers are collected in component order, with no entry for a crossing component.
#guard match parseDirectedCode "[[],[+],[],[?]]" with
  | .ok ⟨[[], [], [], []], [a, b, c, d]⟩ =>
    a == Circle.unoriented && b == Circle.positive && c == Circle.unoriented
      && d == Circle.collided []
  | _ => false

-- Printing restores the marker it was given.
#guard match printDirectedCode ⟨[[]], [Circle.positive]⟩ with | .ok "[+]" => true | _ => false
#guard match printDirectedCode ⟨[[]], [Circle.negative]⟩ with | .ok "[-]" => true | _ => false

-- A conflicted circle writes `?` and a bare one writes nothing, so a code carrying the
-- difference can be read back with it intact.
#guard match printDirectedCode ⟨[[], []], [Circle.unoriented, Circle.collided []]⟩ with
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
theorem collided_ne_bare :
    (Neuna.Clean.Circle.collided [] : Neuna.Clean.Circle) ≠ .unoriented := by decide

/-- Reversing a `?` circle leaves it `?`, so mirroring a code cannot turn a conflict into a
sign. -/
theorem flip_collided : (Circle.collided []).flip = .collided [] := rfl

/-- A `?` circle is not directed, so `DirectedDiagram.Directed` refuses it. -/
theorem collided_not_directed : ¬ (Circle.collided []).IsDirected := by decide

end Tests.DirectedCircles

open Neuna.Representations Neuna.Clean Neuna.Representations.GaussDart

-- A bare count is superseded by the word: `[?3]` is refused, with the reason given.
#guard match parseDirectedCode "[[?3]]" with
  | .error _ => true
  | .ok _ => false

-- A word of letters is what the spelling now carries, and it reads back.
#guard match parseDirectedCode "[[●○○●]]" with
  | .ok ⟨[[]], [c]⟩ =>
    c == Circle.collided [.black, .white, .white, .black]
  | _ => false

-- A parsed mark reaches the model unchanged: `[+]` is `Circle.positive` on the diagram.
#guard match parseDirectedCode "[+]" with
  | .ok d => (match Neuna.Representations.GaussDart.DirectedDiagram.toOrientedDiagram? d with
      | some B => B.diagram.circles == [Circle.positive] | none => false)
  | _ => false
