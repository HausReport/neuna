/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Knots.Unknot
public import Neuna.Knots.Unlink
public import Neuna.Knots.Hopf
public import Neuna.Knots.Trefoil

/-!
# Named knot and link code catalog

Re-export the crossing-free unknot, the unlink family, the Hopf-link code, and the
right/left trefoil codes with their structural-validity certificates and
constructor/count facts. Concrete normalization checks live in `Tests.Knots`.
Declarations retain names such as `Neuna.unknot` and `Neuna.hopf`. Import an
individual `Neuna.Knots.*` module when only one catalog entry is needed.

These names designate intended examples, not geometric classification theorems. The
general Gauss-code, move, smoothing, and verifier modules do not import this
catalog; extracted concrete regressions live in the separate `Tests` library.
-/
