/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Tests.LinkTrace.DoubleCurl
public import Tests.LinkTrace.R1
public import Tests.LinkTrace.TwoFreeCircles
public import Tests.LinkTrace.Empty

/-! Generated kernel checks of the Python partial-trace observations, one module per fixture so the
checks build in parallel instead of serially. The trefoil and Hopf fixtures were hard-coded diagrams
and are gone; a fixture belongs here only if a cheaper harness cannot check it, and
`Tests/OfCode.lean` covers the catalog's trefoil instead. -/
