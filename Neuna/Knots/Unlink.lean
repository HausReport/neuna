/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussCode

/-!
# The family of crossing-free component codes

`Neuna.unlink n` explicitly retains `n` empty component slots. Positive values
are structurally admissible; zero gives the raw empty diagram, which fails
`WellFormed`. The validity and component-count results concern this construction,
not a geometric classification or separation theorem for arbitrary diagrams.
The general Gauss-code model does not depend on this named family.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna
open Neuna.Representations

/--
The raw code of `n` crossing-free components. Zero returns the empty diagram,
which is deliberately representable but fails `WellFormed`.
-/
def unlink (n : ℕ) : Diagram := List.replicate n []

/--
Certify structural admissibility of any positive number of empty components.
The positivity hypothesis excludes the empty diagram; the result does not
classify arbitrary diagrams as unlinks or establish geometric separation.
-/
theorem unlink_wellFormed (n : ℕ) (hn : 0 < n) : WellFormed (unlink n) := by
  cases n with
  | zero => omega
  | succ n => simp [WellFormed, unlink, encounters]

/--
Count the explicitly constructed empty components, including the raw zero case.
This does not assert validity for zero or classify other diagrams as unlinks.
-/
theorem unlink_component_count (n : ℕ) : (unlink n).length = n := by
  simp [unlink]

end Neuna
