/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Clean.Circle
public import Neuna.Clean.OrientedDiagram
public import Neuna.Representations.Sense

/-!
# Clean

The single home for notions that currently have several partial implementations elsewhere in the
library. A module lands here once it replaces the alternatives rather than adding another one; the
alternatives are listed in the module docs and removed only when their callers have moved.

`Circle` is the first entry: a crossing-free unknot, recorded as a label and an orientation state.

Its sense vocabulary is `Neuna.Representations.Sense`, which is shared rather than copied: a
sense means the same thing on a circle, a strand and a trace, so there is one definition of it and
`Circle` is its user. Re-exported here so `Neuna.Clean` is a complete entry point for circles.
-/
