/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Build
public import Neuna.FRED.Fuel
public import Neuna.FRED.Observations
public import Neuna.FRED.Link
public import Neuna.FRED.Tangle
public import Neuna.FRED.Visitors

/-!
# `Neuna.FRED`

Umbrella for the FRED smoothing-tree library: a full A/B smoothing tree built
once from a diagram or a partially smoothed trace, with visitors folding the
built tree.

`Neuna.FRED.FRED` is the builder. The doubled name is intentional: the namespace
is `Neuna.FRED` and the tree is *the* FRED tree.

Structural results (perfection, height, node and leaf counts, address
uniqueness and exhaustiveness) are proved here for every `Smoothable` instance.
Smoothing validity is deferred until concrete instances are connected; see the
module doc of `Neuna.FRED.Build`.
-/
