module

public import QuadDart.GraphTheory.Incidence
/-!
Observations about rank with respect to the incidence matrix.
-/
@[expose] public section

namespace QuadDart.GraphTheory

open Module
open scoped BigOperators

variable {V E : Type*}

/-- Two vertices are joined by an edge. -/
def EndpointGraph.Adj (G : EndpointGraph V E)
    (u v : V) : Prop :=
  ∃ e : E, G.tail e = u ∧ G.head e = v

/-- Every vertex is reachable from every other vertex. -/
def EndpointGraph.Connected (G : EndpointGraph V E) : Prop :=
  ∀ u v : V, Relation.EqvGen G.Adj u v

/-- The transpose incidence matrix as a linear map
    from vertex functions to edge functions. -/
def incidenceTranspose [DecidableEq V] [Fintype V]
    (G : EndpointGraph V E) :
    (V → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
  (incidenceMatrix G).transpose.mulVecLin

theorem incidenceTranspose_apply
    [DecidableEq V] [Fintype V]
    (G : EndpointGraph V E)
    (x : V → ZMod 2) (e : E) :
    incidenceTranspose G x e =
      x (G.tail e) + x (G.head e) := by
  change Matrix.mulVec (incidenceMatrix G).transpose x e = _
  rw [Matrix.mulVec_apply_eq_sum]
  simp [incidenceMatrix, add_mul, ite_mul,
    Finset.sum_add_distrib]

/-- A function whose values agree across every edge
    is constant on a connected graph. -/
theorem constant_of_edge_eq
    {A : Type*}
    (G : EndpointGraph V E)
    (hc : G.Connected)
    (x : V → A)
    (hx : ∀ e : E, x (G.tail e) = x (G.head e)) :
    ∀ u v : V, x u = x v := by
  intro u v
  have h := hc u v
  induction h with
  | rel a b hab =>
      obtain ⟨e, ht, hh⟩ := hab
      rw [← ht, ← hh]
      exact hx e
  | refl a =>
      rfl
  | symm a b hab ih =>
      exact ih.symm
  | trans a b c hab hbc ih₁ ih₂ =>
      exact ih₁.trans ih₂

theorem mem_ker_incidenceTranspose_iff
    [DecidableEq V] [Fintype V]
    (G : EndpointGraph V E)
    (x : V → ZMod 2) :
    x ∈ LinearMap.ker (incidenceTranspose G) ↔
      ∀ e : E, x (G.tail e) = x (G.head e) := by
  have h₂ : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by
    decide
  constructor
  · intro hx e
    have hzero := LinearMap.mem_ker.mp hx
    have he := congrFun hzero e
    change incidenceTranspose G x e = 0 at he
    rw [incidenceTranspose_apply] at he
    exact (h₂ _ _).mp he
  · intro hx
    apply LinearMap.mem_ker.mpr
    funext e
    change incidenceTranspose G x e = 0
    rw [incidenceTranspose_apply]
    exact (h₂ _ _).mpr (hx e)

theorem finrank_ker_incidenceTranspose_connected
    [DecidableEq V] [Fintype V] [Nonempty V]
    (G : EndpointGraph V E)
    (hc : G.Connected) :
    finrank (ZMod 2)
      (LinearMap.ker (incidenceTranspose G)) = 1 := by
  classical
  let r : V := Classical.choice inferInstance
  let C : ZMod 2 →ₗ[ZMod 2] (V → ZMod 2) :=
    { toFun := fun a _ => a
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective C := by
    intro a b hab
    exact congrFun hab r
  have hrange :
      LinearMap.range C =
      LinearMap.ker (incidenceTranspose G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hx
      rw [← ha]
      apply (mem_ker_incidenceTranspose_iff G _).mpr
      intro e
      rfl
    · intro hx
      have he :=
        (mem_ker_incidenceTranspose_iff G x).mp hx
      have hconst := constant_of_edge_eq G hc x he
      apply LinearMap.mem_range.mpr
      refine ⟨x r, ?_⟩
      funext v
      exact hconst r v
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  simp

/-- The incidence matrix of a connected, nonempty
    finite graph has rank one less than its number
    of vertices. -/
theorem incidenceRank_connected
    [Fintype V] [Finite E]
    [DecidableEq V] [Nonempty V]
    (G : EndpointGraph V E)
    (hc : G.Connected) :
    (incidenceMatrix G).rank + 1 =
      Fintype.card V := by
  have hk :=
    finrank_ker_incidenceTranspose_connected G hc
  have h :=
    (incidenceTranspose G).finrank_range_add_finrank_ker
  rw [hk] at h
  unfold incidenceTranspose at h
  rw [Matrix.finrank_range_mulVecLin] at h
  rw [Matrix.rank_transpose] at h
  simpa only [Module.finrank_pi] using h


end QuadDart.GraphTheory
