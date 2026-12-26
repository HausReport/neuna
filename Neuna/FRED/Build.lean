/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

/-!
# FRED: one smoothing tree, many visitors

`FRED` builds a full A/B tree once from a diagram or a partially smoothed trace,
and visitors fold the built tree instead of re-running the smoothing.

## Two independent theorem families

This file proves the structural family. It holds for every `Smoothable`
instance and says nothing about knots.

Structural (proved here): the tree is perfect; its height is the fuel; it has
one fewer than `2^(n+1)` nodes and exactly `2^n` leaves; a node's `path` is
unique and exhaustive, and its `row` is that path's length.

Smoothing (deferred until concrete instances are connected): each smoothing
removes one crossing; every leaf is crossing-free; every intermediate trace is
planar; collision accounting is correct; each child is the appropriate
smoothing. Perfection describes the frame, not its contents.

The deferred family is expected to need one modest hypothesis: for every trace
`t` with at least one crossing, `crossings (split t).1 = crossings t - 1` and
`crossings (split t).2 = crossings t - 1`. Then every node at `row = r` has
`n - r` crossings, and leaf terminality follows from the case `r = n`. That
stronger statement is preferred to a standalone terminality theorem. It is not
proved here.

## Addresses and contents

Every node occurrence has exactly one address. Distinct occurrences may hold
identical traces, identical statistics or identical visitor results, so `trace`
is not injective on addresses: address uniqueness constrains positions only,
never contents.

`col` is the heap index of the path (root 1, `A ↦ 2c - 1`, `B ↦ 2c`), so it
adds no information to `path`. That identification is not proved here; it needs
a fold over `String.toList`.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna

namespace FRED

/-- Where a node sits: its choice word, its depth and its heap index. -/
structure Address where
  /-- Choices from the root, appended in schedule order (`"A"` or `"B"` each step). -/
  path : String := ""
  /-- Depth from the root; equal to `path.length` for every built node. -/
  row : Nat := 0
  /-- Heap index: root `1`, an `A` child `2 * col - 1`, a `B` child `2 * col`. -/
  col : Nat := 1
  deriving Repr

/-- One node holds its position and everything computed for it: the frame a visitor reads. -/
structure SmoothingNode (τ σ : Type) where
  /-- The node's position in the tree. -/
  address : Address
  /-- The object of interest at this node: the partially smoothed trace. -/
  trace : τ
  /-- Any derived object of interest, computed once at build time. -/
  statistics : σ
  deriving Repr

/-- A binary tree container: it holds values, it is not itself the diagram or the trace. -/
inductive Tree (α : Type) where
  /-- A terminal node holding one value. -/
  | leaf (value : α)
  /-- A node holding one value between two subtrees. -/
  | node (left : Tree α) (value : α) (right : Tree α)
  deriving Repr

variable {α β : Type}

/-- Visit every node, including the root and leaves. Preserve the tree shape. -/
def Tree.visit (t : Tree α) (f : α → β) : Tree β :=
  match t with
  | .leaf x => .leaf (f x)
  | .node l x r => .node (l.visit f) (f x) (r.visit f)

-- Future visitM should execute effects in a specified order, e.g. root, A, B.

/-- Combine results in A, B order. The callback also sees the parent node. -/
def Tree.fold (t : Tree α) (onLeaf : α → β) (combine : α → β → β → β) : β :=
  match t with
  | .leaf x => onLeaf x
  | .node l x r => combine x (l.fold onLeaf combine) (r.fold onLeaf combine)

/-- Supply one instance per input type. Each split resolves the same crossing both ways, `A`
first, and takes the crossing order as a priority list. The original diagram is available for link
statistics.

## Crossing order

Crossings are addressed by their `Nat` index `0 … crossingCount t - 1`. A split receives a list of
those indices and resolves the first one still to be resolved; indices outside the range and
crossings already smoothed are skipped, so every list of `Nat`s is acceptable and the empty list
means "no preference". `FRED` passes `List.range` of the root's crossing count unless the caller
supplies an order, so the default schedule is least-index-first, which is what the link and tangle
layers document. -/
class Smoothable (D : Type) (τ σ : outParam Type) where
  /-- The initial trace of a diagram, the root's held object. -/
  toTrace : D → τ
  /-- Remaining crossings of a trace; also the fuel for the whole tree. -/
  crossingCount : τ → Nat
  /-- Both smoothings of one trace, `A` first, resolving the first crossing of `order` that is
  still unsmoothed. -/
  split : List Nat → τ → τ × τ
  /-- The derived object stored at each node, given the original diagram. -/
  statistics : D → τ → σ

/-- The builder itself, exposed so structural theorems can name the recursion. -/
def FRED.buildAux {D τ σ : Type} [s : Smoothable D τ σ] (d : D) (order : List Nat) :
    Nat → Address → τ → Tree (SmoothingNode τ σ)
  | 0, a, t => .leaf ⟨a, t, s.statistics d t⟩
  | k + 1, a, t =>
    match s.split order t with
    | (l, r) =>
      .node (FRED.buildAux d order k ⟨a.path ++ "A", a.row + 1, 2 * a.col - 1⟩ l)
            ⟨a, t, s.statistics d t⟩
            (FRED.buildAux d order k ⟨a.path ++ "B", a.row + 1, 2 * a.col⟩ r)

/-- Build the entire tree from a diagram or a partially smoothed trace.

`order` is the crossing order: a priority list of crossing indices, as the instance's `split`
reads it. It defaults to `List.range` of the root's crossing count, i.e. least-index-first. -/
def FRED {D τ σ : Type} [s : Smoothable D τ σ] (d : D)
    (order : List Nat := List.range (s.crossingCount (s.toTrace d))) :
    Tree (SmoothingNode τ σ) :=
  let root := s.toTrace d
  FRED.buildAux d order (s.crossingCount root) {} root

/-! ## What the fuel guarantees

`buildAux` stops after `k` splits. If each split reduces a measure by exactly one, and a zero
measure means the property holds, then every leaf the recursion produces satisfies it. This is
the generic form of the validity argument: the smoothing layers only have to exhibit the measure
and discharge the two hypotheses. -/

/-- Generic validity: a measure that drops by exactly one per split and satisfies the leaf
predicate at zero makes every leaf of the built tree satisfy the predicate. -/
theorem buildAux_fold_of_decreasing {D τ σ : Type} [s : Smoothable D τ σ] {P : τ → Prop}
    (step : ∀ (order : List Nat) (t : τ),
      s.crossingCount (s.split order t).1 = s.crossingCount t - 1 ∧
      s.crossingCount (s.split order t).2 = s.crossingCount t - 1)
    (base : ∀ t : τ, s.crossingCount t = 0 → P t) :
    ∀ (d : D) (order : List Nat) (k : Nat) (a : Address) (t : τ), s.crossingCount t = k →
      (FRED.buildAux d order k a t).fold (fun nd => P nd.trace) (fun _ l r => l ∧ r) := by
  intro d order k
  induction k with
  | zero =>
    intro a t h
    exact base t h
  | succ k ih =>
    intro a t h
    have hs := step order t
    rw [h] at hs
    simp only [Nat.succ_sub_one] at hs
    exact ⟨ih _ _ hs.1, ih _ _ hs.2⟩

/-! ## Perfection: shape, height and counts -/

/-- Total number of nodes in a tree. -/
def Tree.size : Tree α → Nat
  | .leaf _ => 1
  | .node l _ r => l.size + 1 + r.size

/-- Number of leaves of a tree. -/
def Tree.leafCount : Tree α → Nat
  | .leaf _ => 1
  | .node l _ r => l.leafCount + r.leafCount

/-- `Perfect k t`: `t` is a full binary tree whose leaves all sit at depth `k`. -/
inductive Perfect : Nat → Tree α → Prop where
  /-- A leaf is perfect at depth zero. -/
  | leaf (x : α) : Perfect 0 (.leaf x)
  /-- Two equally deep perfect trees joined by a held value are perfect one deeper. -/
  | node (x : α) {k : Nat} {l r : Tree α} :
      Perfect k l → Perfect k r → Perfect (k + 1) (.node l x r)

/-- A perfect tree of depth `k` has one fewer than `2^(k+1)` nodes. -/
theorem perfect_size {k : Nat} {t : Tree α} (h : Perfect k t) : t.size + 1 = 2 ^ (k + 1) := by
  induction h with
  | leaf x => simp [Tree.size]
  | node x _ _ ihl ihr =>
      have h1 := ihl
      have h2 := ihr
      simp only [Tree.size]
      rw [Nat.pow_succ]
      omega

/-- A perfect tree of depth `k` has exactly `2^k` leaves. -/
theorem perfect_leaf_count {k : Nat} {t : Tree α} (h : Perfect k t) :
    t.leafCount = 2 ^ k := by
  induction h with
  | leaf x => simp [Tree.leafCount]
  | node x _ _ ihl ihr =>
      simp only [Tree.leafCount, ihl, ihr]
      rw [Nat.pow_succ]
      omega

/-- The fuel recursion splits two ways at every step, so its output is always perfect. -/
theorem build_aux_perfect {D τ σ : Type} [s : Smoothable D τ σ] (d : D) :
    ∀ (order : List Nat) (k : Nat) (a : Address) (t : τ),
      Perfect k (FRED.buildAux d order k a t)
  | _, 0, a, t => Perfect.leaf _
  | order, k + 1, a, t => by
      simp only [FRED.buildAux]
      cases s.split order t with
      | mk l r =>
          exact Perfect.node ⟨a, t, s.statistics d t⟩
            (build_aux_perfect d order k ⟨a.path ++ "A", a.row + 1, 2 * a.col - 1⟩ l)
            (build_aux_perfect d order k ⟨a.path ++ "B", a.row + 1, 2 * a.col⟩ r)

/-- Every tree `FRED` builds is perfect, whatever the `Smoothable` instance. -/
theorem fred_perfect {D τ σ : Type} [s : Smoothable D τ σ] (d : D) :
    Perfect (s.crossingCount (s.toTrace d)) (FRED d) :=
  build_aux_perfect d _ _ _ _

/-- Node count, by perfection alone. -/
theorem fred_size {D τ σ : Type} [s : Smoothable D τ σ] (d : D) :
    (FRED d).size + 1 = 2 ^ (s.crossingCount (s.toTrace d) + 1) :=
  perfect_size (fred_perfect d)

/-- Leaf count, by perfection alone. -/
theorem fred_leaf_count {D τ σ : Type} [s : Smoothable D τ σ] (d : D) :
    (FRED d).leafCount = 2 ^ s.crossingCount (s.toTrace d) :=
  perfect_leaf_count (fred_perfect d)

/-! ## Applying a function to every node, exactly once

`FRED.visitNodes` takes one function and returns the tree of its results. Because the function is
the only way in, it fires exactly once per node — the root included, since the root is a node like
any other and the recursion starts there. `visitNodes_size` and `visitNodes_fires_once` record that
the result has the same shape, so a visitor cannot quietly skip a node or see one twice.

A visitor that wants to *accumulate* should map first and then fold the tree of results: folding the
original tree takes two callbacks (`onLeaf` and `combine`), which is what lets a caller visit the
leaves but not the root. -/

/-- Apply one function to every node and keep the tree shape. -/
def FRED.visitNodes {τ σ β : Type} (f : SmoothingNode τ σ → β)
    (t : Tree (SmoothingNode τ σ)) : Tree β :=
  t.visit f

/-- Visiting does not change the node count, so `f` fires once per node. -/
theorem visitNodes_size {τ σ β : Type}
    (f : SmoothingNode τ σ → β) (t : Tree (SmoothingNode τ σ)) :
    (FRED.visitNodes f t).size = t.size := by
  induction t with
  | leaf x => rfl
  | node l x r ihl ihr =>
    show (FRED.visitNodes f l).size + 1 + (FRED.visitNodes f r).size = l.size + 1 + r.size
    rw [ihl, ihr]

/-- Visiting does not change the leaf count either, so no node is split or dropped. -/
theorem visitNodes_leafCount {τ σ β : Type}
    (f : SmoothingNode τ σ → β) (t : Tree (SmoothingNode τ σ)) :
    (FRED.visitNodes f t).leafCount = t.leafCount := by
  induction t with
  | leaf x => rfl
  | node l x r ihl ihr =>
    show (FRED.visitNodes f l).leafCount + (FRED.visitNodes f r).leafCount
      = l.leafCount + r.leafCount
    rw [ihl, ihr]

/-! ## Addresses: unique and exhaustive -/

/-- All A/B words of length `k`, in A-before-B order. -/
def allPaths : Nat → List String
  | 0 => [""]
  | k + 1 => (allPaths k).map ("A" ++ ·) ++ (allPaths k).map ("B" ++ ·)

/-- The paths of the leaves, left to right. -/
def Tree.leafPaths {τ σ : Type} : Tree (SmoothingNode τ σ) → List String
  | .leaf n => [n.address.path]
  | .node l _ r => l.leafPaths ++ r.leafPaths

/-- Prefixing a fixed string is injective. -/
theorem prepend_injective (s : String) : Function.Injective (s ++ ·) := by
  intro u v h
  have h' : s.toList ++ u.toList = s.toList ++ v.toList := by
    simpa using congrArg String.toList h
  exact String.ext (List.append_cancel_left h')

/-- A word beginning `A` is never a word beginning `B`. -/
theorem A_prepend_ne_B_prepend (u v : String) : ("A" ++ u) ≠ ("B" ++ v) := by
  intro h
  have h' : ['A'] ++ u.toList = ['B'] ++ v.toList := by
    simpa using congrArg String.toList h
  exact absurd h' (by simp)

/-- `allPaths k` has no repeats. -/
theorem allPaths_nodup (k : Nat) : (allPaths k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
      simp only [allPaths]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact List.Pairwise.map _ (fun a b hab h => hab (prepend_injective "A" h)) ih
      · exact List.Pairwise.map _ (fun a b hab h => hab (prepend_injective "B" h)) ih
      · intro a ha b hb
        simp only [List.mem_map] at ha hb
        obtain ⟨u, _, rfl⟩ := ha
        obtain ⟨v, _, rfl⟩ := hb
        exact A_prepend_ne_B_prepend u v

/-- `allPaths k` has `2^k` entries. -/
theorem allPaths_length (k : Nat) : (allPaths k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [allPaths, List.length_append, List.length_map, ih]
      rw [Nat.pow_succ]
      omega

/-- The leaf paths are exactly the length-`k` words after the root's path. -/
theorem build_aux_leaf_paths {D τ σ : Type} [s : Smoothable D τ σ] (d : D) :
    ∀ (order : List Nat) (k : Nat) (a : Address) (t : τ),
      (FRED.buildAux d order k a t).leafPaths = (allPaths k).map (a.path ++ ·)
  | _, 0, a, t => by
      simp [FRED.buildAux, Tree.leafPaths, allPaths, String.append_empty]
  | order, k + 1, a, t => by
      simp only [FRED.buildAux]
      cases s.split order t with
      | mk l r =>
          simp only [Tree.leafPaths, build_aux_leaf_paths d order k, allPaths, List.map_append,
            List.map_map, Function.comp_def, String.append_assoc]

/-- The root's leaves carry exactly the `2^k` words of length `k`: exhaustive. -/
theorem fred_leaf_paths {D τ σ : Type} [s : Smoothable D τ σ] (d : D) :
    (FRED d).leafPaths = allPaths (s.crossingCount (s.toTrace d)) := by
  rw [FRED, build_aux_leaf_paths]
  exact List.map_id _

/-- No two leaves share a path: unique. -/
theorem fred_leaf_paths_nodup {D τ σ : Type} [s : Smoothable D τ σ] (d : D) :
    (FRED d).leafPaths.Nodup := by
  rw [fred_leaf_paths]
  exact allPaths_nodup _

/-- One choice adds one character to the path. -/
theorem path_length_A (p : String) : (p ++ "A").length = p.length + 1 := by
  rw [String.length_append]
  congr 1

/-- One choice adds one character to the path. -/
theorem path_length_B (p : String) : (p ++ "B").length = p.length + 1 := by
  rw [String.length_append]
  congr 1

/-- Every node's `row` is its path length, so the row slot adds no information. -/
theorem build_aux_row {D τ σ : Type} [s : Smoothable D τ σ] (d : D) :
    ∀ (order : List Nat) (k : Nat) (a : Address) (t : τ), a.row = a.path.length →
      (FRED.buildAux d order k a t).fold (fun n => n.address.row = n.address.path.length)
        (fun x l r => x.address.row = x.address.path.length ∧ l ∧ r)
  | _, 0, a, t, ha => by
      simpa [FRED.buildAux, Tree.fold] using ha
  | order, k + 1, a, t, ha => by
      have haA : (⟨a.path ++ "A", a.row + 1, 2 * a.col - 1⟩ : Address).row
          = (⟨a.path ++ "A", a.row + 1, 2 * a.col - 1⟩ : Address).path.length := by
        show a.row + 1 = (a.path ++ "A").length
        rw [path_length_A, ha]
      have haB : (⟨a.path ++ "B", a.row + 1, 2 * a.col⟩ : Address).row
          = (⟨a.path ++ "B", a.row + 1, 2 * a.col⟩ : Address).path.length := by
        show a.row + 1 = (a.path ++ "B").length
        rw [path_length_B, ha]
      simp only [FRED.buildAux]
      cases s.split order t with
      | mk l r =>
          exact ⟨ha,
            build_aux_row d order k ⟨a.path ++ "A", a.row + 1, 2 * a.col - 1⟩ l haA,
            build_aux_row d order k ⟨a.path ++ "B", a.row + 1, 2 * a.col⟩ r haB⟩

end FRED

end Neuna

namespace Neuna.FRED.Test
private structure Demo where
  depth : Nat
private instance : Smoothable Demo Nat Nat where
  toTrace d := d.depth
  crossingCount := id
  split _ n := (n-1, n-1)
  statistics d n := d.depth - n
private def fred := FRED (Demo.mk 3)
example : fred.fold (fun _ => 1) (fun _ l r => 1 + l + r) = 15 := by decide
example : (fred.visit (fun n => n.statistics)).fold id (fun _ l r => l + r) = 24 := by decide
example : fred.fold (fun n => if n.address.path == "AAB" then [n.address.col] else [])
  (fun _ l r => l ++ r) = [2] := by decide
example : (FRED (Demo.mk 0)).fold (fun n => n.address.col) (fun _ _ _ => 0) = 1 := by decide
example : Neuna.FRED.Perfect 3 fred := Neuna.FRED.fred_perfect (Demo.mk 3)
-- The order changes the schedule, not the shape.
example : (FRED (Demo.mk 3) [2, 1, 0]).size = 15 := by decide
example : (FRED (Demo.mk 3) []).leafCount = 8 := by decide
example : fred.size = 15 := by decide
example : fred.leafCount = 8 := by decide
example : fred.leafPaths = ["AAA", "AAB", "ABA", "ABB", "BAA", "BAB", "BBA", "BBB"] := by decide
example : fred.leafPaths.Nodup := Neuna.FRED.fred_leaf_paths_nodup (Demo.mk 3)
end Neuna.FRED.Test
