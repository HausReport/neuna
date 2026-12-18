module

public import Neuna.CombinatorialMaps.Edge
public import Neuna.CombinatorialMaps.Face
public import Neuna.GraphTheory.Incidence
public import Neuna.CombinatorialMaps.Connectivity
public import Neuna.GraphTheory.IncidenceRank

/-!
# Primal and dual graphs of a combinatorial map

For a map `M : Map4 n` (darts `Dart n`, the edge involution `M.edge`, the rotation
`rotate`, and the face permutation `facePerm M`, which is `rotate ∘ M.edge`), this
file builds two multigraphs on the *same* edge set `Edge M`:

* `primalGraph M`, whose vertices are `Fin n`;
* `dualGraph M`, whose vertices are the faces `Face M`.

An edge is the unordered pair `{d, M.edge d}` of its two darts. A graph edge needs
oriented endpoints, so `edgeRep` picks one dart of each edge (non-constructively),
and `tail`/`head` are read off from that choice. Choosing the other dart only
reverses the orientation, which is harmless for connectivity.

## Main definitions

* `edgeIndex`, `faceIndex`: the edge and face containing a dart.
* `edgeRep`: a chosen representative dart of an edge.
* `primalGraph`, `dualGraph`: the two multigraphs.

## Main results

* `edgeRep_cases`, `edge_val_eq_pair`: the two darts of an edge are its
  representative and the representative's partner.
* `primal_edge_connected`, `dual_edge_connected`: traversing an edge joins its
  endpoints in the graph.
* `primalGraph_connected`, `dualGraph_connected`: a connected map has connected
  primal and dual graphs (no assumption on the genus).

## Proof pattern

Both connectivity theorems follow from one generic statement,
`connected_map_eqvGen`: any dart-indexed quantity `π` that is `EqvGen`-related
across an edge step and across a rotation step is `EqvGen`-related between any two
darts of a connected map. The edge-step claims share the lemma `edge_eqvGen`.
-/

@[expose] public section

namespace Neuna.CombinatorialMaps

open Neuna.GraphTheory

/-- The edge associated with a dart, as an `Edge`. -/
def edgeIndex (M : Map4 n) (d : Dart n) : Edge M :=
  ⟨edgeOf M d,
    Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩⟩

/-- The face associated with a dart, as a `Face`. -/
def faceIndex (M : Map4 n) (d : Dart n) : Face M :=
  ⟨faceOf M d,
    Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩⟩

/-- Every edge is `edgeOf` some dart (existence behind `edgeRep`). -/
theorem exists_edgeRep (M : Map4 n) (e : Edge M) :
    ∃ d : Dart n, edgeOf M d = e.val := by
  have he : e.val ∈ Finset.univ.image (edgeOf M) :=
    e.property
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp he
  exact ⟨d, hd⟩

/-- An arbitrarily chosen representative dart of an edge. -/
noncomputable def edgeRep (M : Map4 n)
    (e : Edge M) : Dart n :=
  Classical.choose (exists_edgeRep M e)

/-- The representative dart of `e` belongs to `e`: its edge is `e` itself. -/
theorem edgeOf_edgeRep (M : Map4 n) (e : Edge M) :
    edgeOf M (edgeRep M e) = e.val :=
  Classical.choose_spec (exists_edgeRep M e)

/-- `edgeIndex` is a left inverse of `edgeRep`: choosing a representative and
    taking its edge gives the original edge back. -/
theorem edgeIndex_edgeRep (M : Map4 n) (e : Edge M) :
    edgeIndex M (edgeRep M e) = e :=
  Subtype.ext (edgeOf_edgeRep M e)

/-- Every edge is the edge of some dart. -/
theorem edgeIndex_surjective (M : Map4 n) :
    Function.Surjective (edgeIndex M) :=
  fun e => ⟨edgeRep M e, edgeIndex_edgeRep M e⟩

/-- The two darts of an edge are precisely its representative and the
    representative's edge partner. -/
theorem edge_val_eq_pair (M : Map4 n) (e : Edge M) :
    e.val = {edgeRep M e, M.edge (edgeRep M e)} :=
  Eq.trans (edgeOf_edgeRep M e).symm (by simp [edgeOf])

/-- A dart and its edge partner lie on the same edge. -/
theorem edgeIndex_edge (M : Map4 n) (d : Dart n) :
    edgeIndex M (M.edge d) = edgeIndex M d := by
  apply Subtype.ext
  change edgeOf M (M.edge d) = edgeOf M d
  simp only [edgeOf, M.edge_involutive d]
  exact Finset.pair_comm _ _

/-- The underlying multigraph of a combinatorial map: edges run from the vertex of
    the representative dart to the vertex of its partner. -/
noncomputable def primalGraph (M : Map4 n) :
    EndpointGraph (Fin n) (Edge M) where
  tail := fun e => (edgeRep M e).1
  head := fun e => (M.edge (edgeRep M e)).1

/-- The combinatorial dual of a map: same edges, with endpoints the faces on the
    two sides of the representative dart. -/
noncomputable def dualGraph (M : Map4 n) :
    EndpointGraph (Face M) (Edge M) where
  tail := fun e => faceIndex M (edgeRep M e)
  head := fun e => faceIndex M (M.edge (edgeRep M e))

/-- The representative of `edgeIndex M d` is `d` or its partner `M.edge d`. -/
theorem edgeRep_cases (M : Map4 n) (d : Dart n) :
    edgeRep M (edgeIndex M d) = d ∨
    edgeRep M (edgeIndex M d) = M.edge d := by
  have h :
      edgeOf M (edgeRep M (edgeIndex M d)) =
        edgeOf M d :=
    edgeOf_edgeRep M (edgeIndex M d)
  have hm :
      edgeRep M (edgeIndex M d) ∈ edgeOf M d := by
    rw [← h]
    simp [edgeOf]
  simpa only [edgeOf, Finset.mem_insert,
    Finset.mem_singleton] using hm

/-- Generic edge-step lemma. If a graph `G` on the edge set reads its endpoints off
    `π` applied to the representative dart and its partner, then traversing an edge
    joins `π d` and `π (M.edge d)` in `G`, whichever dart of the edge is `d`.
    Both `primal_edge_connected` and `dual_edge_connected` are instances. -/
theorem edge_eqvGen (M : Map4 n) {V : Type*}
    (G : EndpointGraph V (Edge M)) (π : Dart n → V)
    (htail : ∀ e, G.tail e = π (edgeRep M e))
    (hhead : ∀ e, G.head e = π (M.edge (edgeRep M e)))
    (d : Dart n) :
    Relation.EqvGen G.Adj (π d) (π (M.edge d)) := by
  rcases edgeRep_cases M d with h | h
  · apply Relation.EqvGen.rel
    refine ⟨edgeIndex M d, ?_, ?_⟩
    · rw [htail, h]
    · rw [hhead, h]
  · apply Relation.EqvGen.symm
    apply Relation.EqvGen.rel
    refine ⟨edgeIndex M d, ?_, ?_⟩
    · rw [htail, h]
    · rw [hhead, h, M.edge_involutive d]

/-- Traversing an edge connects its two primal vertices. -/
theorem primal_edge_connected (M : Map4 n) (d : Dart n) :
    Relation.EqvGen (primalGraph M).Adj
      d.1 (M.edge d).1 :=
  edge_eqvGen M (primalGraph M) (fun d => d.1)
    (fun _ => rfl) (fun _ => rfl) d

/-- Generic transfer along connectivity. If `π` sends an edge step and a rotation
    step of a connected map to `EqvGen r`-related values, then it sends any two
    darts to `EqvGen r`-related values. -/
theorem connected_map_eqvGen {α : Type*} (M : Map4 n)
    (hc : Connected M) (r : α → α → Prop) (π : Dart n → α)
    (hedge : ∀ d, Relation.EqvGen r (π d) (π (M.edge d)))
    (hrot : ∀ d, Relation.EqvGen r (π d) (π (rotate d))) :
    ∀ a b : Dart n, Relation.EqvGen r (π a) (π b) := by
  intro a b
  have h := hc a b
  induction h with
  | rel a b hab =>
      rcases hab with h | h
      · subst b
        exact hedge a
      · subst b
        exact hrot a
  | refl a =>
      exact Relation.EqvGen.refl _
  | symm a b hab ih =>
      exact Relation.EqvGen.symm _ _ ih
  | trans a b c hab hbc ih₁ ih₂ =>
      exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A connected map has a connected primal graph. -/
theorem primalGraph_connected (M : Map4 n)
    (hc : Connected M) :
    (primalGraph M).Connected := by
  have hwalk := connected_map_eqvGen M hc (primalGraph M).Adj
    (fun d => d.1)
    (fun d => primal_edge_connected M d)
    (fun _ => Relation.EqvGen.refl _)
  intro u v
  exact hwalk (u, 0) (v, 0)

/-- Face traversal preserves the associated face. -/
theorem faceIndex_facePerm (M : Map4 n) (d : Dart n) :
    faceIndex M (facePerm M d) = faceIndex M d := by
  apply Subtype.ext
  change faceOf M (facePerm M d) = faceOf M d
  ext a
  simp only [faceOf, Finset.mem_filter,
    Equiv.Perm.sameCycle_apply_left]

/-- Rotating a dart reaches the face on the
    other side of its edge. -/
theorem faceIndex_rotate (M : Map4 n) (d : Dart n) :
    faceIndex M (rotate d) =
      faceIndex M (M.edge d) := by
  have h :
      facePerm M (M.edge d) = rotate d := by
    change rotate (M.edge (M.edge d)) = rotate d
    rw [M.edge_involutive d]
  rw [← h]
  exact faceIndex_facePerm M (M.edge d)

/-- Traversing an edge connects the faces on its two sides in the dual graph. -/
theorem dual_edge_connected (M : Map4 n) (d : Dart n) :
    Relation.EqvGen (dualGraph M).Adj
      (faceIndex M d) (faceIndex M (M.edge d)) :=
  edge_eqvGen M (dualGraph M) (faceIndex M)
    (fun _ => rfl) (fun _ => rfl) d

/-- Every face contains a representative dart. -/
theorem faceIndex_surjective (M : Map4 n) :
    Function.Surjective (faceIndex M) := by
  intro f
  have hf : f.val ∈ Finset.univ.image (faceOf M) :=
    f.property
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hf
  refine ⟨d, ?_⟩
  apply Subtype.ext
  exact hd

/-- A connected map has a connected dual graph,
    independently of its genus. -/
theorem dualGraph_connected (M : Map4 n)
    (hc : Connected M) :
    (dualGraph M).Connected := by
  have hwalk := connected_map_eqvGen M hc (dualGraph M).Adj
    (faceIndex M)
    (fun d => dual_edge_connected M d)
    (fun d => by
      rw [faceIndex_rotate]
      exact dual_edge_connected M d)
  intro f g
  obtain ⟨a, ha⟩ := faceIndex_surjective M f
  obtain ⟨b, hb⟩ := faceIndex_surjective M g
  rw [← ha, ← hb]
  exact hwalk a b

/-- The fiber of an edge index consists of its two darts. -/
theorem edgeIndex_fiber (M : Map4 n) (e : Edge M) :
    Finset.univ.filter
      (fun d : Dart n => edgeIndex M d = e) =
    e.val := by
  have h := edgeOf_fiber M (edgeRep M e)
  rw [edgeOf_edgeRep] at h
  rw [← h]
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hd
    exact congrArg Subtype.val hd
  · intro hd
    exact Subtype.ext hd

/-- Summing over both ends of every edge is equivalent
    to summing over all darts. -/
theorem sum_edge_ends
    {A : Type*} [AddCommMonoid A]
    (M : Map4 n) (f : Dart n → A) :
    (∑ e : Edge M,
      (f (edgeRep M e) + f (M.edge (edgeRep M e)))) =
    ∑ d : Dart n, f d := by
  calc
    _ = ∑ e : Edge M,
          ∑ d ∈ Finset.univ.filter
            (fun d : Dart n => edgeIndex M d = e), f d := by
          apply Finset.sum_congr rfl
          intro e he
          rw [edgeIndex_fiber, ← edgeOf_edgeRep M e]
          simp [edgeOf,
            Ne.symm (M.edge_no_fixed (edgeRep M e))]
    _ = _ :=
      Finset.sum_fiberwise Finset.univ (edgeIndex M) f

theorem card_Face (M : Map4 n) :
    Fintype.card (Face M) = faceCount M := by
  change Fintype.card (↥(faces M)) = (faces M).card
  exact Fintype.card_coe _

/-
Completed from the earlier TODO list:
* the two darts of an edge: `edge_val_eq_pair`;
* connected map gives connected primal graph: `primalGraph_connected`;
* connected map gives connected dual graph: `dualGraph_connected`.

TODO: Every primal vertex has degree four.
      Needs the degree notion on `EndpointGraph` from `GraphTheory.Incidence`.
      Route: the darts at a vertex are in bijection with the edge ends there, using
      `edge_val_eq_pair` and `edgeRep_cases` to place each dart as a tail or head.

TODO: The primal and dual graphs have exactly 2 * n edges.
      Route: `M.edge` is a fixed-point-free involution on the darts, so
      `Fintype.card (Edge M)` is half of `Fintype.card (Dart n)`.
      `edgeIndex_surjective` and `edgeIndex_edge` give the quotient description.

TODO: The dual graph has faceCount M vertices.
      Should be `Fintype.card (Face M) = faceCount M`, by `faceIndex_surjective`
      and the definition of `faceCount` (check how `faceCount` is defined).
-/
end Neuna.CombinatorialMaps
