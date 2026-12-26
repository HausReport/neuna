/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Metrics.Writhe
public import Neuna.Metrics.Linking
public import Neuna.Knots
public import Neuna.Representations.GaussCodeIO
public meta import Neuna.Metrics.Writhe
public meta import Neuna.Metrics.Linking
public meta import Neuna.Knots
public meta import Neuna.Representations.GaussCodeIO

/-!
# One crossing sign

`crossingSignFrom` is the only implementation of the writhe rule: stand on the overpass, look along
its arrow, understrand to the left is positive. Three readers are checked against each other here.

* The code's stored signs, through `writhe`, and the arrows of the same link, through
  `writheOfCrossings`. `writhe_eq_of_import` proves these agree for any code that imports, so these
  are the concrete instances of that theorem: the right trefoil and the Hopf link are all positive,
  the mirror is all negative.
* The link sign, through `Linking.crossingSignInt`, which is the same value as a number.
* The code the sign is written with: `+` reads back positive, `-` negative.

Both are evaluated by the interpreter, because the fixtures come out of the code parser and so there
is no definite diagram to hand to `decide`.
-/

public section

namespace Tests.CrossingSign

open Neuna Neuna.Representations Neuna.Representations.GaussDart Neuna.Metrics

/-- The writhe read from the code's stored signs, and the same link read from its arrows. -/
def bothWrithes (code : String) : Option (Int × Int) :=
  match parseCode code with
  | .error _ => none
  | .ok D =>
    match fromGaussCode D with
    | some B => some (writhe D, writheOfCrossings B.diagram.incoming)
    | none => none

/-- The link sign of every crossing, read as a number. -/
def crossSigns (code : String) : Option (List Int) :=
  match parseCode code with
  | .error _ => none
  | .ok D =>
    match fromGaussCode D with
    | some B => some ((List.finRange B.n).map fun v => crossingSignInt B.diagram v)
    | none => none

-- The kink and its mirror: one crossing, opposite signs, and the two readings agree.
#guard (bothWrithes "[[O1+U1+]]" == some (1, 1))
#guard (bothWrithes "[[O1-U1-]]" == some (-1, -1))

-- The right trefoil is three positive crossings, the left one three negative.
#guard (bothWrithes "[[O1+U2+O3+U1+O2+U3+]]" == some (3, 3))
#guard (bothWrithes "[[O1-U2-O3-U1-O2-U3-]]" == some (-3, -3))

-- The Hopf link as the catalog spells it: two positive crossings.
#guard (bothWrithes "[[O1+U2+],[O2+U1+]]" == some (2, 2))

-- The unknot has no crossing to sign, and the unlink of three circles likewise.
#guard (bothWrithes "[[]]" == some (0, 0))
#guard (writhe (unlink 3) == 0)

-- The link sign is the same `±1` as the writhe's summand.
#guard (crossSigns "[[O1+U2+O3+U1+O2+U3+]]" == some [1, 1, 1])
#guard (crossSigns "[[O1-U2-O3-U1-O2-U3-]]" == some [-1, -1, -1])
#guard (crossSigns "[[O1+U1+]]" == some [1])

-- The catalog's named knots are well formed and carry the writhe their codes spell.
#guard (writhe? trefoilRight == some 3)
#guard (writhe? trefoilLeft == some (-3))
#guard (writhe? hopf == some 2)
#guard (writhe? unknot == some 0)

end Tests.CrossingSign
