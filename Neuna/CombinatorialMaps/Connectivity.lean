module

public import Neuna.CombinatorialMaps.Basic
public import Neuna.CombinatorialMaps.Path

/-!
  Connectivity of the underlying graph.
-/
@[expose] public section

namespace Neuna.CombinatorialMaps

/-- A single elementary movement through the graph:
    traverse an edge or rotate at a vertex. -/
def graphStep (M : Map4 n) (d e : Dart n) : Prop :=
  e = M.edge d ∨ e = rotate d

/-- Whether two darts belong to the same connected
    component of the underlying graph. -/
def sameGraphComponent (M : Map4 n)
    (d e : Dart n) : Prop :=
  Relation.EqvGen (graphStep M) d e

namespace sameGraphComponent

variable {n : ℕ} {M : Map4 n}

/-- Every dart belongs to the same connected component as itself. -/
theorem stay {d : Dart n} : sameGraphComponent M d d := .refl _

/-- Following an edge preserves membership in a connected component. -/
theorem cross {d e : Dart n} (h : sameGraphComponent M d e) :
    sameGraphComponent M d (M.edge e) := .trans _ _ _ h (.rel _ _ (.inl rfl))

/-- Rotating at a vertex preserves membership in a connected component. -/
theorem turn {d e : Dart n} (h : sameGraphComponent M d e) :
    sameGraphComponent M d (rotate e) := .trans _ _ _ h (.rel _ _ (.inr rfl))

/-- Concatenating two paths proves connectedness of their endpoints. -/
theorem join {a b c : Dart n} (h : sameGraphComponent M a b)
    (k : sameGraphComponent M b c) : sameGraphComponent M a c := .trans _ _ _ h k

end sameGraphComponent

/-- The underlying graph is connected if every dart
    can be reached from every other dart. -/
def Connected (M : Map4 n) : Prop :=
  ∀ d e : Dart n, sameGraphComponent M d e

/-
TODO: sameGraphComponent is an equivalence relation.

TODO: All four darts at a vertex belong to the same
      graph component.

TODO: Both darts of an edge belong to the same
      graph component.

TODO: Every strand component is contained within
      a graph component.

TODO: One strand component implies Connected.

TODO: A function invariant under edge and rotate
      is constant on each graph component.

TODO: For a connected map, such a function is
      constant on the entire dart set.

TODO: Develop computable graph connectivity.
-/

/-- A graph component allows all rotations at each vertex, unlike a strand. -/
abbrev GraphComponent (M : Map4 n) := Quot (graphStep M)

/-- The number of connected components of the underlying graph. -/
noncomputable def graphComponentCount (M : Map4 n) := Nat.card (GraphComponent M)

theorem graphComponentCount_eq_one (M : Map4 n) (hn : 0 < n) (hc : Connected M) :
    graphComponentCount M = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun a b => ?_⟩, ⟨Quot.mk _ (⟨0, hn⟩, 0)⟩⟩
  induction a using Quot.inductionOn with
  | _ d =>
    induction b using Quot.inductionOn with
    | _ e => exact Quot.eq.mpr (hc d e)

@[simp] theorem graphComponentCount_empty (M : Map4 0) : graphComponentCount M = 0 := by
  have : IsEmpty (GraphComponent M) :=
    ⟨fun q => Quot.inductionOn q (fun d => Fin.elim0 d.1)⟩
  simp [graphComponentCount]

end Neuna.CombinatorialMaps
