module

public import Neuna.CombinatorialMaps.FiniteCheckerboard
public import Neuna.CombinatorialMaps.Homology.EulerExactness
public import Neuna.CombinatorialMaps.OrderedBoundary
public import Neuna.GraphTheory.CycleSpace
public import Neuna.CombinatorialMaps.Duality

/-!
# Checkerboard colorings of planar maps

One bit per face, opposite colours across every edge. `checkerboard_exists` proves one exists for a
planar map, through the chain complex rather than the Jordan curve theorem.

The rest of the file is what a consumer of a colouring needs, and it is all local:

* `sectorColour` reads the colour of one of the four sectors at a crossing;
* `Map4.Checkerboard` bundles a colouring with its proof, and `blackEven` records the one bit that
  distinguishes its two kinds of crossing: whether the sectors at ports `0` and `2` are black;
* `Map4.checkerboard?` finds a colouring by finite search, with its result certified and its
  failure equivalent to there being none.

The arbitrary-valence version of the search, used for capped tangle faces, is in
`Neuna.CombinatorialMaps.FiniteCheckerboard`.
-/

@[expose] public section

namespace Neuna.CombinatorialMaps

open Neuna.GraphTheory Homology

/-- Each vertex has four darts, counting both ends of a loop. -/
theorem primalGraph_degree (M : Map4 n) (v : Fin n) :
    (primalGraph M).degree v = 4 := by
  let f : Dart n → ℕ := fun d => if d.1 = v then 1 else 0
  calc
    _ = ∑ d : Dart n, f d := sum_edge_ends M f
    _ = 4 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [f, ZMod.card]

/-- The two faces incident to each edge have different colors. -/
def IsCheckerboard (M : Map4 n) (c : C2 M) : Prop :=
  ∀ d : Dart n,
    c (faceIndex M d) +
    c (faceIndex M (M.edge d)) = 1

/-- Every planar four-valent map admits a checkerboard coloring. -/
theorem checkerboard_exists (M : Map4 n)
    (hp : IsPlanar M) :
    ∃ c : C2 M, IsCheckerboard M c := by
  have hz :
      (fun _ : Edge M => (1 : ZMod 2)) ∈
        LinearMap.ker (boundary1 M) := by
    change (fun _ : Edge M => (1 : ZMod 2)) ∈
      cycleSpace (primalGraph M)
    apply (ones_mem_cycleSpace_iff (primalGraph M)).2
    intro v
    rw [primalGraph_degree]
    decide
  rw [← range_boundary2_eq_ker_boundary1 M hp] at hz
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hz
  refine ⟨c, ?_⟩
  intro d
  have h := congrFun hc (edgeIndex M d)
  rw [boundary2_apply] at h
  exact h

/-- The general rotation map's `Bool`-valued checkerboard is the `ZMod 2` one under
`false ↦ 0`, `true ↦ 1`.

This is what makes the two predicates one notion: the carriers agree definitionally
(`Map4.toRotationMap` keeps the darts and the edge permutation, and `toRotationMap_faces` is `rfl`),
so the only difference left is which values the colouring takes. -/
theorem isCheckerboard_toRotationMap_iff {n : ℕ} (M : Map4 n) (c : Face M → Bool) :
    M.toRotationMap.IsCheckerboard c ↔ IsCheckerboard M fun f => if c f then 1 else 0 := by
  have forward : ∀ p q : Bool, q = !p →
      (if p then (1 : ZMod 2) else 0) + (if q then 1 else 0) = 1 := by decide
  have backward : ∀ p q : Bool,
      (if p then (1 : ZMod 2) else 0) + (if q then 1 else 0) = 1 → q = !p := by decide
  constructor
  · intro h d
    exact forward _ _ (h d)
  · intro h d
    exact backward _ _ (h d)

/-!
## One crossing of a checkerboard

A crossing has four sectors, the sector at port `p` being the face between ports `p - 1` and `p`.
A checkerboard paints opposite sectors alike and neighbouring sectors differently, so one bit --
whether the sectors at ports `0` and `2` are black -- determines the colours of all four. That bit
is what selects the black smoothing: pairing ports `0`--`3` and `1`--`2` leaves the sectors at ports
`0` and `2` in one region, so it joins the black faces exactly when those sectors are black. What
is *not* determined is which colour deserves the name black: the colouring and its complement are
equally good, which is why the bit is a fact about a chosen colouring rather than about the map.
-/

/-- Face colours alternate on rotating one port. -/
theorem checkerboard_color_rotate {n : ℕ} (M : Map4 n) (c : Face M → ZMod 2)
    (hc : IsCheckerboard M c) (d : Dart n) :
    c (faceIndex M (rotate d)) = 1 - c (faceIndex M d) := by
  rw [faceIndex_rotate]
  have h := hc d
  linear_combination h

/-- Two successive rotations are the opposite-port involution. -/
theorem rotate_rotate {n : ℕ} (d : Dart n) : rotate (rotate d) = opposite d := by
  rcases d with ⟨v, p⟩
  simp only [rotate, opposite, Prod.mk.injEq, true_and]
  ring

/-- Opposite face corners have the same colour, including repeated faces. -/
theorem checkerboard_color_opposite {n : ℕ} (M : Map4 n) (c : Face M → ZMod 2)
    (hc : IsCheckerboard M c) (d : Dart n) :
    c (faceIndex M (opposite d)) = c (faceIndex M d) := by
  rw [← rotate_rotate, checkerboard_color_rotate M c hc, checkerboard_color_rotate M c hc]
  ring

/-- A checkerboard colouring of a four-valent map: one colour per face, `0` or `1`, differing
across every arc.

The map does not prefer one colour to the other, so `complement` is a colouring exactly when the
original is; only the difference between adjacent faces carries information. -/
structure Map4.Checkerboard {n : ℕ} (M : Map4 n) where
  /-- The colour of each face. -/
  colour : C2 M
  /-- The two faces at the sides of every arc differ. -/
  valid : IsCheckerboard M colour

namespace Map4.Checkerboard

variable {n : ℕ} {M : Map4 n}

/-- The colour of the sector at a dart: the face between ports `d.2 - 1` and `d.2`. -/
def cornerColour (k : M.Checkerboard) (d : Dart n) : ZMod 2 :=
  k.colour (faceIndex M d)

/-- Whether the sector at a dart is black, the colour `1`. -/
def cornerBlack (k : M.Checkerboard) (d : Dart n) : Bool :=
  k.cornerColour d == 1

/-- Whether the sectors at ports `0` and `2` of a crossing are black.

This is the whole of the crossing: `sectorBlack_rotate` and `sectorBlack_opposite` say that
the other two sectors are the opposite colour. It is the bit that picks the black smoothing. -/
def blackEven (k : M.Checkerboard) (v : Fin n) : Bool :=
  k.cornerBlack (v, 1)

/-- Whether the sector between ports `p` and `p + 1` at a crossing is black. -/
def sectorBlack (k : M.Checkerboard) (v : Fin n) (p : ZMod 4) : Bool :=
  k.cornerBlack (v, p + 1)

/-- One port on, the sector changes colour. -/
theorem cornerBlack_rotate (k : M.Checkerboard) (d : Dart n) :
    k.cornerBlack (rotate d) = !k.cornerBlack d := by
  unfold cornerBlack
  rw [cornerColour, cornerColour, checkerboard_color_rotate M k.colour k.valid d]
  generalize k.colour (faceIndex M d) = z
  revert z
  decide

/-- Two ports on, the sector keeps its colour. -/
theorem cornerBlack_opposite (k : M.Checkerboard) (d : Dart n) :
    k.cornerBlack (opposite d) = k.cornerBlack d := by
  unfold cornerBlack
  rw [cornerColour, cornerColour, checkerboard_color_opposite M k.colour k.valid d]

/-- The sector one port on has the other colour. -/
theorem sectorBlack_rotate (k : M.Checkerboard) (v : Fin n) (p : ZMod 4) :
    k.sectorBlack v (p + 1) = !k.sectorBlack v p := by
  unfold sectorBlack
  rw [show ((v, p + 1 + 1) : Dart n) = rotate (v, p + 1) from rfl, cornerBlack_rotate]

/-- The sector two ports on has the same colour. -/
theorem sectorBlack_opposite (k : M.Checkerboard) (v : Fin n) (p : ZMod 4) :
    k.sectorBlack v (p + 2) = k.sectorBlack v p := by
  unfold sectorBlack
  have hd : ((v, p + 2 + 1) : Dart n) = opposite (v, p + 1) := by
    simp only [opposite, Prod.mk.injEq, true_and]
    ring
  rw [hd, cornerBlack_opposite]

/-- The sectors at ports `0` and `2` are black together, and the other two are white together. -/
theorem sectors_determined (k : M.Checkerboard) (v : Fin n) :
    k.sectorBlack v 0 = k.blackEven v ∧ k.sectorBlack v 2 = k.blackEven v ∧
      k.sectorBlack v 1 = !k.blackEven v ∧ k.sectorBlack v 3 = !k.blackEven v := by
  have h1 : k.sectorBlack v 1 = !k.blackEven v := by
    simpa [blackEven, sectorBlack] using k.sectorBlack_rotate v 0
  have h3 : k.sectorBlack v 3 = !k.blackEven v :=
    (k.sectorBlack_opposite v 1).trans h1
  exact ⟨rfl, k.sectorBlack_opposite v 0, h1, h3⟩

/-- The colouring with both colours exchanged. -/
def complement (k : M.Checkerboard) : M.Checkerboard where
  colour f := 1 - k.colour f
  valid d := by
    have h := k.valid d
    change (1 - k.colour (faceIndex M d)) +
      (1 - k.colour (faceIndex M (M.edge d))) = 1
    have key : ∀ a b : ZMod 2, a + b = 1 → (1 - a) + (1 - b) = 1 := by decide
    exact key _ _ h

/-- Exchanging both colours exchanges each crossing's bit. -/
theorem complement_blackEven (k : M.Checkerboard) (v : Fin n) :
    k.complement.blackEven v = !k.blackEven v := by
  have key : ∀ z : ZMod 2, (1 - z == 1) = !(z == 1) := by decide
  simpa [blackEven, cornerBlack, cornerColour, complement] using key (k.colour (faceIndex M (v, 1)))

end Map4.Checkerboard

/-!
## Finding one
-/

namespace Map4

/-- The faces met by a dart list, in the order they are first met. -/
def orderedFaces {n : ℕ} (M : Map4 n) (darts : List (Dart n)) : List (Face M) :=
  (darts.map (faceIndex M)).dedup

/-- A dart list that covers every dart meets every face. -/
theorem mem_orderedFaces {n : ℕ} (M : Map4 n) (darts : List (Dart n))
    (hd : ∀ d, d ∈ darts) (f : Face M) : f ∈ orderedFaces M darts := by
  obtain ⟨d, _, he⟩ := Finset.mem_image.mp f.property
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨d, hd d, Subtype.ext he⟩)

/-- The `ZMod 2` colourings enumerated on the listed faces, in the arbitrary `false ↦ 0`,
`true ↦ 1` order the search uses. -/
def colorings {n : ℕ} (M : Map4 n) (faces : List (Face M)) : List (C2 M) :=
  (FaceColorSearch.assignments faces).map fun a f => if a f then 1 else 0

/-- A finite map has finitely many colourings, so being a checkerboard is decidable. -/
instance checkerboardDecidable {n : ℕ} (M : Map4 n) (c : C2 M) :
    Decidable (IsCheckerboard M c) :=
  inferInstanceAs (Decidable (∀ d : Dart n,
    c (faceIndex M d) + c (faceIndex M (M.edge d)) = 1))

/-- Find a checkerboard colouring, searching the faces a dart list meets.

The search is complete when the list covers every dart, so failure is a proof that no colouring
exists; a returned colouring is certified by `checkerboard?_valid`. -/
def checkerboard? {n : ℕ} (M : Map4 n) (darts : List (Dart n)) : Option (C2 M) :=
  (colorings M (orderedFaces M darts)).find? fun c => decide (IsCheckerboard M c)

/-- Every colouring the search returns is a checkerboard. -/
theorem checkerboard?_valid {n : ℕ} (M : Map4 n) {darts : List (Dart n)} {c : C2 M}
    (h : M.checkerboard? darts = some c) : IsCheckerboard M c := by
  have ht : decide (IsCheckerboard M c) = true :=
    List.find?_some (p := fun c => decide (IsCheckerboard M c)) h
  exact of_decide_eq_true ht

/-- A `ZMod 2` function agrees with the Boolean assignment that records which of its values are
`1`. This is what carries a colouring into the Boolean enumeration the search runs over. -/
theorem colorings_iff {n : ℕ} (M : Map4 n) (c : C2 M) :
    (fun f => if decide (c f = 1) then (1 : ZMod 2) else 0) = c := by
  funext f
  have hv : ∀ x : ZMod 2, (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by decide
  exact hv (c f)

/-- With a full face list, failure of the search is the absence of any checkerboard. -/
theorem checkerboard?_none_iff {n : ℕ} (M : Map4 n) (darts : List (Dart n))
    (hd : ∀ d, d ∈ darts) :
    M.checkerboard? darts = none ↔ ¬ ∃ c, IsCheckerboard M c := by
  constructor
  · intro h ⟨c, hc⟩
    have hm : c ∈ colorings M (orderedFaces M darts) :=
      List.mem_map.mpr ⟨fun f => decide (c f = 1), FaceColorSearch.mem_assignments _
        (fun f => mem_orderedFaces M darts hd f) _, colorings_iff M c⟩
    exact List.find?_eq_none.mp h c hm (decide_eq_true hc)
  · intro h
    exact List.find?_eq_none.mpr fun c _ hc => h ⟨c, of_decide_eq_true hc⟩

end Map4

end Neuna.CombinatorialMaps
