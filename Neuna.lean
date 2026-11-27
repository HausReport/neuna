/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.GaussCode
public import Neuna.Knots
public import Neuna.ReidemeisterOne
public import Neuna.LabelHistory
public import Neuna.Smoothing
public import Neuna.SmoothingExpansion
public import Neuna.GaussCodeIO
public import Neuna.SmoothingExpansionValidation
public import Neuna.SmoothingExpansionIO
public import Neuna.Verifier
public import Neuna.LaurentPolynomial
public import Neuna.Writhe
public import Neuna.KauffmanBracket
public import Neuna.JonesPolynomial
public import Neuna.BracketSolution

/-!
# Neuna: finite signed Gauss codes and trusted smoothing verification

This import root re-exports the mathematical data model, structural predicates,
rotation-only normalization, the named knot/link catalog, reductive R1 operations,
allocation history, deterministic smoothing/expansion, strict text/JSON interchange,
verifier API, exact sparse Laurent arithmetic, writhe, bracket evaluation, and
Jones normalization, and structured pedagogical bracket solutions with Markdown output.
Component order, orientation, crossing identities, and explicit empty circles are
significant. Allocation ceilings record lineage separately from surviving labels.

The core proves structural validation and preservation/counting results for
normalization, relabeling, and R1 deletion, together with arithmetic-refinement
and state-sum/Jones-conversion specifications. Smoothing, expansion, JSON operations,
and verification additionally have concrete regressions; these are not universal
geometric-correctness, parser-correctness, or polynomial-invariance proofs.
Import `Tests` for extracted regression checks and `Examples` for the existing
worked examples and their accompanying checks.
-/
