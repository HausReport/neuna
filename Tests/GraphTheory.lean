/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.GraphTheory

/-!
# Graph-theory regressions

These finite checks exercise endpoint-multigraph conventions: loops count
twice toward degree, parallel edges remain distinct, and loops do not cross a
vertex cut.
-/

public section

namespace Tests.GraphTheory

open Neuna.GraphTheory

/-- Two parallel edges between two vertices, together with a loop at each. -/
def parallelEdgesWithLoops : EndpointGraph (Fin 2) (Fin 4) where
  tail := fun e => if e.val < 3 then 0 else 1
  head := fun e => if e.val < 2 then 1 else if e.val = 2 then 0 else 1

/-- The two crossing edges are counted separately, while both loops stay out. -/
example :
    (parallelEdgesWithLoops.edgeCut ({0} : Finset (Fin 2))).card = 2 := by
  decide

/-- The loop at zero contributes two incident ends to its degree. -/
example : parallelEdgesWithLoops.degree (0 : Fin 2) = 4 := by
  decide

/-- The generic cut-parity theorem applies to this finite multigraph. -/
example :
    Even (parallelEdgesWithLoops.edgeCut ({0} : Finset (Fin 2))).card := by
  apply EndpointGraph.edgeCut_card_even_of_even_degrees
  intro v hv
  have hv0 : v = (0 : Fin 2) := Finset.mem_singleton.mp hv
  subst v
  decide

end Tests.GraphTheory
