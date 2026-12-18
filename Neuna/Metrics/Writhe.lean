/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussCode
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Writhe of signed Gauss codes

Writhe is the sum of oriented crossing signs, counting each crossing once via
its overpass visit. This definition is total on raw data; on malformed data it
is merely an overpass-sign sum. `writhe?` checks the structural precondition.
Cyclic normalization preserves the sum. No planar-realizability, geometric
Reidemeister-invariance, or Jones-polynomial invariance theorem is asserted.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Metrics
open Neuna.Representations

/-- Signed integer weight of a crossing: positive contributes +1 and negative contributes -1. -/
def writheWeight (sign : Sign) : Int :=
  match sign with
  | .positive => 1
  | .negative => -1

/--
Sum crossing signs once per overpass visit, avoiding double-counting the two
visits of each well-formed crossing. Empty circles contribute zero. This raw
function does not check validity; use `writhe?` for untrusted diagrams.
-/
def writhe (D : Diagram) : Int :=
  (((encounters D).filter fun e => decide (e.strand = .over)).map
    fun e => writheWeight e.sign).sum

/-- Return the writhe of structurally valid data, or `none` for a malformed diagram. -/
def writhe? (D : Diagram) : Option Int :=
  if wellFormedCheck D then some (writhe D) else none

/--
Normalization preserves the raw overpass-sign sum by encounter permutation.
This covers every raw diagram, but proves neither geometric R2/R3 invariance
nor that an arbitrary structurally valid code has a planar realization.
-/
theorem writhe_normalize (D : Diagram) : writhe (normalize D) = writhe D := by
  unfold writhe
  exact (((normalize_encounters_perm D).filter _).map _).sum_eq

end Neuna.Metrics
