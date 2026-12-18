/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.GaussDart.Import
public import Neuna.Representations.GaussDart.ExportIso
public import Neuna.Representations.GaussDart.Handedness

/-!
# Signed Gauss codes and oriented dart diagrams

Import `Neuna.Representations.GaussDart.Basic` for the executable conversions.
`fromGaussCode` retains labels and component starts in a `BasedDiagram`.
Use `BasedDiagram.toGaussCode` to recover those coordinates, or `toGaussCode`
to choose default coordinates for an oriented diagram. This umbrella also
exports the traversal, equivalence, import, export and crossing-sign results.
-/
