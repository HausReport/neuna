/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

import Neuna.KnotUniverses.Universes
meta import Neuna.KnotUniverses.Universes

/-! Small growth levels from the book's enumeration table. -/

open Neuna.KnotUniverses Neuna.CombinatorialMaps

set_option linter.hashCommand false

#guard levelStats [figureEight] == (1, 2, true)
#guard levelStats (nextLevel [figureEight]) == (3, 9, true)
#guard levelStats (nextLevel (nextLevel [figureEight])) == (7, 54, true)
