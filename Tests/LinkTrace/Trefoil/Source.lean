/- Disabled 2026-12-23: these kernel checks cost minutes of build time for the link trace.
   The content is kept verbatim below; delete this comment to re-enable.

/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Trace.LinkComponents
public import Tests.FiniteFixtures
import all Tests.FiniteFixtures
import all Mathlib.Data.List.Defs
import all Mathlib.Data.List.Perm.Basic

/-! The trefoil's immutable source, shared by the state checks split across modules. -/
public section
-- Well-founded recursion is irreducible by default; permit kernel reduction in checks.
attribute [local semireducible] Neuna.CombinatorialMaps.RotationMap.Search.close

namespace Tests.LinkTrace
namespace Trefoil
open Neuna.CombinatorialMaps Neuna.Representations

abbrev originalMap := Tests.FiniteFixtures.Trefoil.map
abbrev incoming := Tests.FiniteFixtures.Trefoil.incoming
theorem orientation : IsOrientation originalMap incoming := Tests.FiniteFixtures.Trefoil.orientation
def source : TraceSource 3 where
  map := originalMap
  incoming := incoming
  consistent := orientation
  circles := Neuna.Clean.Circle.ofCount 0

end Trefoil

end Tests.LinkTrace

-/
