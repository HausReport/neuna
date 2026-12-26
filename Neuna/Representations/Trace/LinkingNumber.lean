/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.Link
public import Neuna.Metrics.Linking

/-!
# The linking number of a link

`linkLinkingNumber` reports the linking number of the *original* link behind a trace, so it is the
same at every node of a smoothing tree and does not depend on which crossings have been resolved.
It is the total over unordered pairs of distinct components, by
`Neuna.Metrics.totalLinkingNumber`.

There is no class here. The number belongs to the link, so a trace reads it off its source, and a
tangle has no linking number to report: a caller that wants zero in that case writes zero.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Representations

open Neuna.Clean

/-- The linking number of a link trace: that of the original link it traces. The trace argument is
irrelevant by construction — the linking number belongs to the link, not to a smoothing state. -/
def linkLinkingNumber {n : ℕ} {S : TraceSource n} (_T : LinkTrace S) : ℤ :=
  Neuna.Metrics.totalLinkingNumber S.toOrientedDiagram

end Neuna.Representations
