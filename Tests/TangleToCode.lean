/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public meta import Neuna.Representations.Tangle.ToCode
public meta import Examples.Tangles

/-!
# Codes read off the examples

`toCode` walks each strand of a tangle: `edge` from a boundary end, then `opposite` and
`edge` from an interior dart.  Primes come from `incoming`, over and under from the port
parity against `over`, signs from `signOf`.  These checks are computed, not typed, and
they agree with the prose in `Examples/Tangles.lean` up to reading direction: exactly for
the low drawing, and for the high one up to the cyclic shift of crossing labels noted in
the TODO.

They are evaluated by the interpreter rather than the kernel, since `decide +kernel` does
not get through the printing pipeline on these examples.  The general statement behind
them, that the two primes of an open word agree, is proved in
`Neuna/Representations/Tangle/ToCode.lean`.
-/

@[expose] public section

namespace Tests.TangleToCode

open Neuna.Representations

#guard printTangleCode (toCode Examples.Tangles.R3aHigh.diagram) =
  "[[a'O1+O2-d'],[bU1+O3+e],[c'U2-U3+f']]"

#guard printTangleCode (toCode Examples.Tangles.R3aLow.diagram) =
  "[[a'O3-O2+d'],[bO1+U2+e],[c'U1+U3-f']]"

-- The printed code of an example parses again, so the two directions meet.
#guard (parseTangleCode (printTangleCode (toCode Examples.Tangles.R3aHigh.diagram))).isOk
#guard (parseTangleCode (printTangleCode (toCode Examples.Tangles.R3aLow.diagram))).isOk

end Tests.TangleToCode
