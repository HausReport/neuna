/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussDart.Basic

/-!
# Checking the crossing convention in the oriented plane

View the page from +z with x right and y up. Ports 0,1,2,3 lie at N,E,S,W.
Knot Atlas (https://katlas.org/wiki/Planar_Diagrams, Xp and Xm) numbers
from the incoming underpass counterclockwise. In Xp the overpass travels
from the fourth port to the second. Thus det(over tangent, under tangent)
is positive. With the overpass directed south we have

    positive               negative
        ↓                      ↓
    →   │   →              ←   │   ←
        ↓                      ↓

Closing south to west and east to north gives the positive curl.
Closing south to east and west to north gives the negative curl.
-/

@[expose] public section

namespace Neuna.Representations.GaussDart

open Neuna.Clean

open Neuna.CombinatorialMaps
open Neuna
open Neuna.Representations

/-- Tangent toward the crossing from a specified compass port. -/
def tangent (i : ZMod 4) : ℤ × ℤ :=
  if i = 0 then (0, -1) else if i = 1 then (-1, 0)
  else if i = 2 then (0, 1) else (1, 0)

def determinant (a b : ZMod 4) : ℤ :=
  (tangent a).1 * (tangent b).2 - (tangent a).2 * (tangent b).1

/-- The integer reading of a sign agrees with the sign comparison in `crossingSign_det`. -/
private theorem sign_ite (x : Bool) :
    (if x = true then (-1 : ℤ) else 1) =
      if (if x = true then Sign.negative else Sign.positive) = Sign.positive then 1 else -1 := by
  cases x <;> rfl

/-- Independently check every local frame, including odd overpasses. -/
theorem crossingSign_det (D : OrientedDiagram n) (v : Fin n) (a b : ZMod 4)
    (ha : D.incoming (v, a) = true) (hb : D.incoming (v, b) = true)
    (ho : isOver D (v, a) = true) (hu : isOver D (v, b) = false) :
    determinant a b = if crossingSign D v = .positive then 1 else -1 := by
  let f := fun i => D.incoming (v, i)
  have h : ∀ (g : ZMod 4 → Bool) (x y : ZMod 4),
      (∀ i, g (i + 2) = !g i) → g x = true → g y = true →
      (x == 0 || x == 2) = true → (y == 0 || y == 2) = false →
      (let q : ZMod 4 := if g 0 then 0 else 2
       determinant x y = if g (q + 1) then -1 else 1) := by
    decide +kernel
  have he := h f a b (fun i => D.consistent.2 (v, i)) ha hb ho hu
  unfold crossingSign
  dsimp only
  rw [he]
  simp only [f] at he ⊢
  exact sign_ite _

/-- Explicit wiring (0,1) and (2,3), incoming north and west. -/
def positiveCurl : OrientedDiagram 1 where
  toMap4 := adjacentAMap 1
  incoming d := d.2 == 0 || d.2 == 3
  consistent := by unfold IsOrientation; decide
  circles := []

/-- Explicit wiring (0,3) and (1,2), incoming north and east. -/
def negativeCurl : OrientedDiagram 1 where
  toMap4 := adjacentBMap 1
  incoming d := d.2 == 0 || d.2 == 1
  consistent := by unfold IsOrientation; decide
  circles := []

theorem positiveCurl_code : toGaussCode positiveCurl = [[⟨1, .over, .positive⟩,
    ⟨1, .under, .positive⟩]] := by decide

theorem negativeCurl_code : toGaussCode negativeCurl = [[⟨1, .over, .negative⟩,
    ⟨1, .under, .negative⟩]] := by decide

end Neuna.Representations.GaussDart
