/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

import QuadDart.BicycleUniverse
meta import QuadDart.BicycleUniverse
meta import QuadDart.GroupTheory.Traversal
meta import QuadDart.Path
meta import QuadDart.Face
meta import QuadDart.Component

/-! Executable checks of the bicycle wiring against the general map algorithms. -/

open QuadDart

set_option linter.hashCommand false
#guard faceDegreesSorted (bicycleUniverse 1) == [1, 1, 2]
#guard faceDegreesSorted (bicycleUniverse 2) == [2, 2, 2, 2]
#guard faceDegreesSorted (bicycleUniverse 3) == [2, 2, 2, 3, 3]
#guard componentCount (bicycleUniverse 4) == 2
#guard componentCount (bicycleUniverse 5) == 1
#guard (Traversal.walk (pathPerm (bicycleUniverse 3)) 6 (0,0)).map Prod.fst ==
  [0, 1, 2, 0, 1, 2]
