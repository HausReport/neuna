/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Basic
public import Neuna.Representations.CodePayload

/-!
# The crossing sign

One rule, applied wherever a crossing's `±1` is needed: the writhe convention. Stand on the overpass
looking along its arrow; the understrand running to your left is `positive`, to your right
`negative`. This is the usual cross-product sign, and `GaussDart.crossingSign_det` proves that this
port formula agrees with the determinant of the two strands' tangents, so the convention is checked
against the geometry rather than asserted.

Over and under are not stored beside the arrows: ports `0` and `2` carry the overpass, ports `1` and
`3` the underpass, and each passage puts opposite arrows at its two ports. So the two strands point
the same way round exactly when the arrows at ports `0` and `1` agree, and that is the negative
sign.

These definitions are the only implementation of the rule. `GaussDart.crossingSign` is this function
on an oriented diagram, `Metrics.crossingSignInt` reads the same value as a number, and
`Metrics.writheOfCrossings` sums it once per crossing. The tangle and link-trace layers hold arrows
but no stored signs, which is why they read the sign here instead of keeping a copy of the rule.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Representations

open Neuna.CombinatorialMaps

variable {n : ℕ}

/-- The sign of the crossing at `v`, from the four arrows alone.

`q` is the incoming overport, which is port `0` or port `2`; the underpass leaves through `q + 1`
exactly when the two strands point the same way round, which is the negative crossing. -/
def crossingSignFrom (incoming : Dart n → Bool) (v : Fin n) : Sign :=
  let q : ZMod 4 := if incoming (v, 0) then 0 else 2
  if incoming (v, q + 1) then .negative else .positive

/-- The crossing sign as a number, `+1` or `-1`. -/
def crossingSignWeight (incoming : Dart n → Bool) (v : Fin n) : Int :=
  (crossingSignFrom incoming v).toInt

end Neuna.Representations
