/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.FRED.Visitors.Basic
public import Neuna.FRED.Visitors.Print
public import Neuna.FRED.Visitors.Statistics
public import Neuna.Representations.Trace.ToGauss

/-!
# FRED visitors

The functions passed into a built tree, one `Tree.fold` each. The tree is built once; every visitor
reads it without re-running any smoothing.
-/

public section
