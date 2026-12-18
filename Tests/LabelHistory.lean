/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.LabelHistory
public import Neuna.Knots.Unknot

/-!
# Concrete allocation-history regressions

Deleting the displayed highest-label curl retains its allocation ceiling, so
the next label remains fresh rather than being reset after the diagram becomes
crossing-free. These fixtures complement the general freshness and preservation
proofs in `Neuna.Representations.LabelHistory`; they do not implement insertion or authenticate
an external allocation history.
-/

set_option linter.missingDocs true

public section

namespace Tests.LabelHistory
open Neuna
open Neuna.Representations

/--
Regression deleting the displayed curl at label 8 while retaining ceiling 8.
It exhibits the no-ceiling-reset convention on one state; general ceiling
preservation is established separately by `removeR1State_history`.
-/
theorem removed_highest_label_is_not_reused :
    removeR1State? ⟨[[⟨8, .over, .positive⟩, ⟨8, .under, .positive⟩]], 8⟩ 8 =
      some ⟨unknot, 8⟩ := by decide

/--
Regression showing that an empty circle with saved ceiling 8 allocates next
label 9 rather than 1. It checks `freshLabel` on this state, not a full
insertion/deletion-history implementation.
-/
theorem next_label_after_deletion : freshLabel ⟨unknot, 8⟩ = 9 := rfl

end Tests.LabelHistory
