/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Clean
public import Neuna.Representations
public import Neuna.FRED
public import Neuna.Knots
public import Neuna.Verifier
public import Neuna.Bracket
public import Neuna.Metrics
public import Neuna.Algebra
public import Neuna.GraphTheory
public import Neuna.Diagnostics
public import Neuna.CombinatorialMaps
public import Neuna.KnotUniverses
public import Neuna.Topology

/-!
# Neuna: finite signed Gauss codes and trusted smoothing verification

This import root re-exports the mathematical data model, structural predicates,
rotation-only normalization, the named knot/link catalog, reductive R1 operations,
allocation history, deterministic smoothing/expansion, strict text/JSON interchange,
verifier API, exact sparse Laurent arithmetic, writhe, bracket evaluation, and
Jones normalization, and structured pedagogical bracket solutions with Markdown output.
Component order, orientation, crossing identities, and explicit empty circles are
significant. Allocation ceilings record lineage separately from surviving labels.

`Neuna.FRED` re-exports the FRED smoothing-tree library: a full A/B tree built once
from a diagram or a partially smoothed trace, with structural results (perfection,
height, node and leaf counts, address uniqueness and exhaustiveness) proved for
every `Smoothable` instance.
The core proves structural validation and preservation/counting results for
normalization, relabeling, and R1 deletion, together with arithmetic-refinement
and state-sum/Jones-conversion specifications. Smoothing, expansion, JSON operations,
and verification additionally have concrete regressions; these are not universal
geometric-correctness, parser-correctness, or polynomial-invariance proofs.
`Neuna.Topology` separately provides abstract lift and ambient-isotopy results
for crossing assignments, independent of the combinatorial representation.
Import `Tests` for extracted regression checks and `Examples` for the existing
worked examples and their accompanying checks.
-/
