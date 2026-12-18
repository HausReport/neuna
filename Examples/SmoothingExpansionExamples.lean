/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Bracket.SmoothingExpansion

/-! Concrete kernel-checked expansions. The linked expected codes are explicit
fixtures from examples/linked_trefoils_876.json, not computed by the Lean solver.
The remaining fixtures exercise validation, normalization, history and ordering. -/

@[expose] public section

namespace Examples.SmoothingExpansionExamples
open Neuna
open Neuna.Representations Neuna.Bracket
def linked : DiagramState := ⟨[[⟨1, .over, .positive⟩,⟨2, .under, .positive⟩,⟨3, .over,
    .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1, .under, .positive⟩,⟨2, .over,
    .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under, .negative⟩,⟨6, .over,
    .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over, .positive⟩,⟨5, .over,
    .negative⟩,⟨6, .under, .negative⟩]], 8⟩
def linkedExpected : SmoothingExpansion := ⟨linked, [8,7,6], [⟨[.a,.a,.a], ⟨[[],[⟨1, .over,
    .positive⟩,⟨3, .under, .positive⟩,⟨2, .over, .positive⟩,⟨1, .under, .positive⟩,⟨4, .under,
    .positive⟩,⟨4, .over, .positive⟩,⟨5, .under, .positive⟩,⟨5, .over, .positive⟩,⟨3, .over,
    .positive⟩,⟨2, .under, .positive⟩]], 8⟩⟩,⟨[.a,.a,.b], ⟨[[],[⟨4, .over, .negative⟩,⟨5,
    .under, .negative⟩],[⟨1, .over, .positive⟩,⟨2, .under, .positive⟩,⟨3, .over, .positive⟩,⟨5,
    .over, .negative⟩,⟨4, .under, .negative⟩,⟨1, .under, .positive⟩,⟨2, .over, .positive⟩,⟨3,
    .under, .positive⟩]], 8⟩⟩,⟨[.a,.b,.a], ⟨[[⟨1, .over, .positive⟩,⟨2, .under, .positive⟩,⟨3,
    .over, .positive⟩,⟨5, .over, .positive⟩,⟨5, .under, .positive⟩,⟨4, .over, .positive⟩,⟨4,
    .under, .positive⟩,⟨1, .under, .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩]],
    8⟩⟩,⟨[.a,.b,.b], ⟨[[⟨4, .over, .negative⟩,⟨5, .under, .negative⟩],[⟨1, .over, .positive⟩,⟨3,
    .under, .positive⟩,⟨2, .over, .positive⟩,⟨1, .under, .positive⟩,⟨4, .under, .negative⟩,⟨5,
    .over, .negative⟩,⟨3, .over, .positive⟩,⟨2, .under, .positive⟩]], 8⟩⟩,⟨[.b,.a,.a], ⟨[[⟨1,
    .over, .positive⟩,⟨2, .under, .positive⟩,⟨3, .over, .positive⟩,⟨5, .over, .positive⟩,⟨5,
    .under, .positive⟩,⟨4, .over, .positive⟩,⟨4, .under, .positive⟩,⟨1, .under, .positive⟩,⟨2,
    .over, .positive⟩,⟨3, .under, .positive⟩]], 8⟩⟩,⟨[.b,.a,.b], ⟨[[⟨4, .over, .negative⟩,⟨5,
    .under, .negative⟩],[⟨1, .over, .positive⟩,⟨3, .under, .positive⟩,⟨2, .over, .positive⟩,⟨1,
    .under, .positive⟩,⟨4, .under, .negative⟩,⟨5, .over, .negative⟩,⟨3, .over, .positive⟩,⟨2,
    .under, .positive⟩]], 8⟩⟩,⟨[.b,.b,.a], ⟨[[⟨4, .over, .positive⟩,⟨5, .under, .positive⟩,⟨5,
    .over, .positive⟩,⟨4, .under, .positive⟩],[⟨1, .over, .positive⟩,⟨2, .under, .positive⟩,⟨3,
    .over, .positive⟩,⟨1, .under, .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩]],
    8⟩⟩,⟨[.b,.b,.b], ⟨[[⟨5, .over, .negative⟩,⟨4, .under, .negative⟩],[⟨4, .over, .negative⟩,⟨5,
    .under, .negative⟩],[⟨1, .over, .positive⟩,⟨2, .under, .positive⟩,⟨3, .over, .positive⟩,⟨1,
    .under, .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩]], 8⟩⟩]⟩
-- Full eight-branch equality, including component order, signs and history.
theorem linked_eight_branches : computeExpansion? linked [8,7,6] = some linkedExpected := by decide
theorem linked_metadata : linkedExpected.branches.map (fun b => (b.exponent, b.index)) = [(3,1),
    (1,2),(1,3),(-1,4),(1,5),(-1,6),(-1,7),(-3,8)] := by decide
theorem linked_paths : linkedExpected.branches.map SmoothingBranch.path = [[.a,.a,.a],[.a,.a,
    .b],[.a,.b,.a],[.a,.b,.b],[.b,.a,.a],[.b,.a,.b],[.b,.b,.a],[.b,.b,.b]] := by decide
-- root, schedule=()
theorem empty_schedule : computeExpansion? ⟨[[⟨1, .over, .positive⟩,⟨2, .under, .positive⟩,⟨3,
    .over, .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1, .under, .positive⟩,⟨2,
    .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under, .negative⟩,⟨6,
    .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over, .positive⟩,⟨5,
    .over, .negative⟩,⟨6, .under, .negative⟩]], 30⟩ [] = some ⟨⟨[[⟨1, .over, .positive⟩,⟨2,
    .under, .positive⟩,⟨3, .over, .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1,
    .under, .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5,
    .under, .negative⟩,⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8,
    .over, .positive⟩,⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]], 30⟩, [], [⟨[], ⟨[[⟨1,
    .over, .positive⟩,⟨2, .under, .positive⟩,⟨3, .over, .positive⟩,⟨8, .under, .positive⟩,⟨7,
    .over, .positive⟩,⟨1, .under, .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4,
    .over, .negative⟩,⟨5, .under, .negative⟩,⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7,
    .under, .positive⟩,⟨8, .over, .positive⟩,⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]],
    30⟩⟩]⟩ := by decide
theorem empty_schedule_metadata : (computeExpansion? ⟨[[⟨1, .over, .positive⟩,⟨2, .under,
    .positive⟩,⟨3, .over, .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1, .under,
    .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under,
    .negative⟩,⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over,
    .positive⟩,⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]], 30⟩ []).map (fun e =>
    e.branches.map (fun b => (b.exponent, b.index))) = some [(0, 1)] := by decide
-- unknot, schedule=()
theorem unknot_root : computeExpansion? ⟨[[]], 100⟩ [] = some ⟨⟨[[]], 100⟩, [], [⟨[], ⟨[[]],
    100⟩⟩]⟩ := by decide
theorem unknot_root_metadata : (computeExpansion? ⟨[[]], 100⟩ []).map (fun e => e.branches.map
    (fun b => (b.exponent, b.index))) = some [(0, 1)] := by decide
-- unlink, schedule=()
theorem unlink_root : computeExpansion? ⟨[[],[],[]], 5⟩ [] = some ⟨⟨[[],[],[]], 5⟩, [], [⟨[],
    ⟨[[],[],[]], 5⟩⟩]⟩ := by decide
theorem unlink_root_metadata : (computeExpansion? ⟨[[],[],[]], 5⟩ []).map (fun e =>
    e.branches.map (fun b => (b.exponent, b.index))) = some [(0, 1)] := by decide
-- bad, schedule=()
theorem zero_components : computeExpansion? ⟨[], 0⟩ [] = none := by decide
theorem zero_components_metadata : (computeExpansion? ⟨[], 0⟩ []).map (fun e => e.branches.map
    (fun b => (b.exponent, b.index))) = none := by decide
-- bad, schedule=()
theorem bad_history_empty : computeExpansion? ⟨[[⟨1, .over, .positive⟩,⟨2, .under, .positive⟩,
    ⟨3, .over, .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1, .under, .positive⟩,
    ⟨2, .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under, .negative⟩,
    ⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over, .positive⟩,
    ⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]], 7⟩ [] = none := by decide
theorem bad_history_empty_metadata : (computeExpansion? ⟨[[⟨1, .over, .positive⟩,⟨2, .under,
    .positive⟩,⟨3, .over, .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1, .under,
    .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under,
    .negative⟩,⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over,
    .positive⟩,⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]], 7⟩ []).map (fun e =>
    e.branches.map (fun b => (b.exponent, b.index))) = none := by decide
-- bad, schedule=()
theorem malformed_empty : computeExpansion? ⟨[[⟨1, .over, .positive⟩]], 5⟩ [] = none := by decide
theorem malformed_empty_metadata : (computeExpansion? ⟨[[⟨1, .over, .positive⟩]], 5⟩ []).map
    (fun e => e.branches.map (fun b => (b.exponent, b.index))) = none := by decide
-- root, schedule=(0,)
theorem zero_label : computeExpansion? ⟨[[⟨1, .over, .positive⟩,⟨2, .under, .positive⟩,⟨3,
    .over, .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1, .under, .positive⟩,⟨2,
    .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under, .negative⟩,⟨6,
    .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over, .positive⟩,⟨5,
    .over, .negative⟩,⟨6, .under, .negative⟩]], 8⟩ [0] = none := by decide
theorem zero_label_metadata : (computeExpansion? ⟨[[⟨1, .over, .positive⟩,⟨2, .under,
    .positive⟩,⟨3, .over, .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1, .under,
    .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under,
    .negative⟩,⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over,
    .positive⟩,⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]], 8⟩ [0]).map (fun e =>
    e.branches.map (fun b => (b.exponent, b.index))) = none := by decide
-- root, schedule=(8, 8)
theorem duplicate : computeExpansion? ⟨[[⟨1, .over, .positive⟩,⟨2, .under, .positive⟩,⟨3, .over,
    .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1, .under, .positive⟩,⟨2, .over,
    .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under, .negative⟩,⟨6, .over,
    .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over, .positive⟩,⟨5, .over,
    .negative⟩,⟨6, .under, .negative⟩]], 8⟩ [8, 8] = none := by decide
theorem duplicate_metadata : (computeExpansion? ⟨[[⟨1, .over, .positive⟩,⟨2, .under, .positive⟩,
    ⟨3, .over, .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1, .under, .positive⟩,
    ⟨2, .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under, .negative⟩,
    ⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over, .positive⟩,
    ⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]], 8⟩ [8, 8]).map (fun e => e.branches.map
    (fun b => (b.exponent, b.index))) = none := by decide
-- root, schedule=(8, 99)
theorem late_missing : computeExpansion? ⟨[[⟨1, .over, .positive⟩,⟨2, .under, .positive⟩,⟨3,
    .over, .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1, .under, .positive⟩,⟨2,
    .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under, .negative⟩,⟨6,
    .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over, .positive⟩,⟨5,
    .over, .negative⟩,⟨6, .under, .negative⟩]], 8⟩ [8, 99] = none := by decide
theorem late_missing_metadata : (computeExpansion? ⟨[[⟨1, .over, .positive⟩,⟨2, .under,
    .positive⟩,⟨3, .over, .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1, .under,
    .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under,
    .negative⟩,⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over,
    .positive⟩,⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]], 8⟩ [8, 99]).map (fun e =>
    e.branches.map (fun b => (b.exponent, b.index))) = none := by decide
-- root, schedule=(1,)
theorem missing_on_unknot : computeExpansion? ⟨[[]], 100⟩ [1] = none := by decide
theorem missing_on_unknot_metadata : (computeExpansion? ⟨[[]], 100⟩ [1]).map (fun e =>
    e.branches.map (fun b => (b.exponent, b.index))) = none := by decide
-- curl, schedule=(3,)
theorem curl_positive_OU : computeExpansion? ⟨[[⟨3, .over, .positive⟩,⟨3, .under, .positive⟩]],
    50⟩ [3] = some ⟨⟨[[⟨3, .over, .positive⟩,⟨3, .under, .positive⟩]], 50⟩, [3], [⟨[.a], ⟨[[],
    []], 50⟩⟩,⟨[.b], ⟨[[]], 50⟩⟩]⟩ := by decide
theorem curl_positive_OU_metadata : (computeExpansion? ⟨[[⟨3, .over, .positive⟩,⟨3, .under,
    .positive⟩]], 50⟩ [3]).map (fun e => e.branches.map (fun b => (b.exponent, b.index))) =
    some [(1, 1),(-1, 2)] := by decide
-- curl, schedule=(3,)
theorem curl_positive_UO : computeExpansion? ⟨[[⟨3, .over, .positive⟩,⟨3, .under, .positive⟩]],
    50⟩ [3] = some ⟨⟨[[⟨3, .over, .positive⟩,⟨3, .under, .positive⟩]], 50⟩, [3], [⟨[.a], ⟨[[],
    []], 50⟩⟩,⟨[.b], ⟨[[]], 50⟩⟩]⟩ := by decide
theorem curl_positive_UO_metadata : (computeExpansion? ⟨[[⟨3, .over, .positive⟩,⟨3, .under,
    .positive⟩]], 50⟩ [3]).map (fun e => e.branches.map (fun b => (b.exponent, b.index))) =
    some [(1, 1),(-1, 2)] := by decide
-- curl, schedule=(3,)
theorem curl_negative_OU : computeExpansion? ⟨[[⟨3, .over, .negative⟩,⟨3, .under, .negative⟩]],
    50⟩ [3] = some ⟨⟨[[⟨3, .over, .negative⟩,⟨3, .under, .negative⟩]], 50⟩, [3], [⟨[.a], ⟨[[]],
    50⟩⟩,⟨[.b], ⟨[[],[]], 50⟩⟩]⟩ := by decide
theorem curl_negative_OU_metadata : (computeExpansion? ⟨[[⟨3, .over, .negative⟩,⟨3, .under,
    .negative⟩]], 50⟩ [3]).map (fun e => e.branches.map (fun b => (b.exponent, b.index))) =
    some [(1, 1),(-1, 2)] := by decide
-- curl, schedule=(3,)
theorem curl_negative_UO : computeExpansion? ⟨[[⟨3, .over, .negative⟩,⟨3, .under, .negative⟩]],
    50⟩ [3] = some ⟨⟨[[⟨3, .over, .negative⟩,⟨3, .under, .negative⟩]], 50⟩, [3], [⟨[.a], ⟨[[]],
    50⟩⟩,⟨[.b], ⟨[[],[]], 50⟩⟩]⟩ := by decide
theorem curl_negative_UO_metadata : (computeExpansion? ⟨[[⟨3, .over, .negative⟩,⟨3, .under,
    .negative⟩]], 50⟩ [3]).map (fun e => e.branches.map (fun b => (b.exponent, b.index))) =
    some [(1, 1),(-1, 2)] := by decide
-- sparse, schedule=(3, 50)
theorem sparse_3 : computeExpansion? ⟨[[⟨3, .over, .positive⟩,⟨50, .over, .negative⟩,⟨3, .under,
    .positive⟩,⟨50, .under, .negative⟩]], 100⟩ [3, 50] = some ⟨⟨[[⟨3, .over, .positive⟩,⟨50,
    .over, .negative⟩,⟨3, .under, .positive⟩,⟨50, .under, .negative⟩]], 100⟩, [3, 50], [⟨[.a,
    .a], ⟨[[]], 100⟩⟩,⟨[.a,.b], ⟨[[]], 100⟩⟩,⟨[.b,.a], ⟨[[],[]], 100⟩⟩,⟨[.b,.b], ⟨[[]], 100⟩⟩]⟩
    := by decide
theorem sparse_3_metadata : (computeExpansion? ⟨[[⟨3, .over, .positive⟩,⟨50, .over, .negative⟩,
    ⟨3, .under, .positive⟩,⟨50, .under, .negative⟩]], 100⟩ [3, 50]).map (fun e =>
    e.branches.map (fun b => (b.exponent, b.index))) = some [(2, 1),(0, 2),(0, 3),(-2, 4)] :=
    by decide
-- sparse, schedule=(50, 3)
theorem sparse_50 : computeExpansion? ⟨[[⟨3, .over, .positive⟩,⟨50, .over, .negative⟩,⟨3,
    .under, .positive⟩,⟨50, .under, .negative⟩]], 100⟩ [50, 3] = some ⟨⟨[[⟨3, .over, .positive⟩,
    ⟨50, .over, .negative⟩,⟨3, .under, .positive⟩,⟨50, .under, .negative⟩]], 100⟩, [50, 3],
    [⟨[.a,.a], ⟨[[]], 100⟩⟩,⟨[.a,.b], ⟨[[],[]], 100⟩⟩,⟨[.b,.a], ⟨[[]], 100⟩⟩,⟨[.b,.b], ⟨[[]],
    100⟩⟩]⟩ := by decide
theorem sparse_50_metadata : (computeExpansion? ⟨[[⟨3, .over, .positive⟩,⟨50, .over, .negative⟩,
    ⟨3, .under, .positive⟩,⟨50, .under, .negative⟩]], 100⟩ [50, 3]).map (fun e =>
    e.branches.map (fun b => (b.exponent, b.index))) = some [(2, 1),(0, 2),(0, 3),(-2, 4)] :=
    by decide
-- duplicate, schedule=(1,)
theorem duplicate_diagrams_retained : computeExpansion? ⟨[[⟨1, .over, .positive⟩],[⟨1, .under,
    .positive⟩]], 9⟩ [1] = some ⟨⟨[[⟨1, .over, .positive⟩],[⟨1, .under, .positive⟩]], 9⟩, [1],
    [⟨[.a], ⟨[[]], 9⟩⟩,⟨[.b], ⟨[[]], 9⟩⟩]⟩ := by decide
theorem duplicate_diagrams_retained_metadata : (computeExpansion? ⟨[[⟨1, .over, .positive⟩],[⟨1,
    .under, .positive⟩]], 9⟩ [1]).map (fun e => e.branches.map (fun b => (b.exponent,
    b.index))) = some [(1, 1),(-1, 2)] := by decide
-- empty, schedule=(3,)
theorem empty_components_retained : computeExpansion? ⟨[[],[⟨3, .over, .positive⟩,⟨3, .under,
    .positive⟩],[]], 9⟩ [3] = some ⟨⟨[[],[⟨3, .over, .positive⟩,⟨3, .under, .positive⟩],[]], 9⟩,
    [3], [⟨[.a], ⟨[[],[],[],[]], 9⟩⟩,⟨[.b], ⟨[[],[],[]], 9⟩⟩]⟩ := by decide
theorem empty_components_retained_metadata : (computeExpansion? ⟨[[],[⟨3, .over, .positive⟩,⟨3,
    .under, .positive⟩],[]], 9⟩ [3]).map (fun e => e.branches.map (fun b => (b.exponent,
    b.index))) = some [(1, 1),(-1, 2)] := by decide
-- rotation, schedule=()
theorem normalize_original : computeExpansion? ⟨[[⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,
    ⟨1, .under, .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩,⟨1, .over, .positive⟩,
    ⟨2, .under, .positive⟩,⟨3, .over, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under, .negative⟩,
    ⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over, .positive⟩,
    ⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]], 50⟩ [] = some ⟨⟨[[⟨1, .over, .positive⟩,⟨2,
    .under, .positive⟩,⟨3, .over, .positive⟩,⟨8, .under, .positive⟩,⟨7, .over, .positive⟩,⟨1,
    .under, .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4, .over, .negative⟩,⟨5,
    .under, .negative⟩,⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8,
    .over, .positive⟩,⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]], 50⟩, [], [⟨[], ⟨[[⟨1,
    .over, .positive⟩,⟨2, .under, .positive⟩,⟨3, .over, .positive⟩,⟨8, .under, .positive⟩,⟨7,
    .over, .positive⟩,⟨1, .under, .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩],[⟨4,
    .over, .negative⟩,⟨5, .under, .negative⟩,⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7,
    .under, .positive⟩,⟨8, .over, .positive⟩,⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]],
    50⟩⟩]⟩ := by decide
theorem normalize_original_metadata : (computeExpansion? ⟨[[⟨8, .under, .positive⟩,⟨7, .over,
    .positive⟩,⟨1, .under, .positive⟩,⟨2, .over, .positive⟩,⟨3, .under, .positive⟩,⟨1, .over,
    .positive⟩,⟨2, .under, .positive⟩,⟨3, .over, .positive⟩],[⟨4, .over, .negative⟩,⟨5, .under,
    .negative⟩,⟨6, .over, .negative⟩,⟨4, .under, .negative⟩,⟨7, .under, .positive⟩,⟨8, .over,
    .positive⟩,⟨5, .over, .negative⟩,⟨6, .under, .negative⟩]], 50⟩ []).map (fun e =>
    e.branches.map (fun b => (b.exponent, b.index))) = some [(0, 1)] := by decide
theorem atomic_frontier_failure : expandFrontier? [⟨[], ⟨[[⟨1,.over,.positive⟩,⟨1,.under,
    .positive⟩]],1⟩⟩, ⟨[],⟨[[]],1⟩⟩] 1 = none := by decide
end Examples.SmoothingExpansionExamples
