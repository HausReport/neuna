module

public import QuadDart.GraphSearch
public import QuadDart.GroupTheory.Traversal
public import Std.Data.HashSet

/-!
# Growth and enumeration of knot universes

The two insertions operate directly on QuadDart maps. Connectivity is proved
for each insertion. The proofs in UniversesSoundness and UniversesCompleteness
characterize growth up to isomorphism. The executable report checks finite
levels separately and makes no claim of verified canonicalization.
-/

@[expose] public section

namespace QuadDart

variable {n : ℕ} {M N K : Map4 n}

namespace sameGraphComponent

theorem stay {d : Dart n} : sameGraphComponent M d d := .refl _

theorem cross {d e : Dart n} (h : sameGraphComponent M d e) :
    sameGraphComponent M d (M.edge e) := .trans _ _ _ h (.rel _ _ (.inl rfl))

theorem turn {d e : Dart n} (h : sameGraphComponent M d e) :
    sameGraphComponent M d (rotate e) := .trans _ _ _ h (.rel _ _ (.inr rfl))

theorem join {a b c : Dart n} (h : sameGraphComponent M a b)
    (k : sameGraphComponent M b c) : sameGraphComponent M a c := .trans _ _ _ h k

end sameGraphComponent

/-- All darts at a vertex are mutually reachable. -/
theorem reach_vertex (M : Map4 n) (d : Dart n) (j : ZMod 4) : sameGraphComponent M d (d.1, j) := by
  have h : ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 1 + 1 ∨ b = a + 1 + 1 + 1 := by
    decide
  rcases h d.2 j with h | h | h | h <;> subst h
  · exact .refl _
  · exact sameGraphComponent.stay.turn
  · exact sameGraphComponent.stay.turn.turn
  · exact sameGraphComponent.stay.turn.turn.turn

/-! ## Isomorphism -/

/-- A rotation-preserving bijection carrying the wiring of one map to the other. -/
structure Iso (M N : Map4 n) where
  f : Equiv.Perm (Dart n)
  f_rot : ∀ d, f (rotate d) = rotate (f d)
  f_edge : ∀ d, f (M.edge d) = N.edge (f d)

def Iso.refl (M : Map4 n) : Iso M M :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

def Iso.symm (i : Iso M N) : Iso N M where
  f := i.f.symm
  f_rot d := by apply i.f.injective; simp [i.f_rot]
  f_edge d := by apply i.f.injective; simp [i.f_edge]

def Iso.trans (i : Iso M N) (j : Iso N K) : Iso M K where
  f := i.f.trans j.f
  f_rot d := by simp [i.f_rot, j.f_rot]
  f_edge d := by simp [i.f_edge, j.f_edge]

/-- Rigidity: on a connected map an isomorphism is determined by one dart.
This is why rooted codes work. -/
theorem Iso.rigid (hM : Connected M) (i j : Iso M N) (d : Dart n)
    (h : i.f d = j.f d) (e : Dart n) : i.f e = j.f e := by
  suffices hi : i.f d = j.f d ↔ i.f e = j.f e from hi.mp h
  clear h
  induction hM d e with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · rw [i.f_edge, j.f_edge, N.edge.injective.eq_iff]
    · rw [i.f_rot, j.f_rot]
      exact (rotatePerm n).injective.eq_iff.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

/-- Package a pairing and its two laws as a permutation-backed map. -/
def Map4.ofPairing (f : Dart n → Dart n) (hi : Function.Involutive f)
    (hne : ∀ d, f d ≠ d) : Map4 n :=
  ⟨⟨f, f, hi, hi⟩, hi, hne⟩

@[simp] theorem Map4.ofPairing_apply (f : Dart n → Dart n) (hi hne) (d : Dart n) :
    (Map4.ofPairing f hi hne).edge d = f d := rfl

/-! ## Adding a vertex -/

def old (d : Dart n) : Dart (n + 1) := (d.1.castSucc, d.2)
def new (k : ZMod 4) : Dart (n + 1) := (Fin.last n, k)

theorem dart_cases (x : Dart (n + 1)) : (∃ d, x = old d) ∨ (∃ k, x = new k) := by
  obtain ⟨v, k⟩ := x
  induction v using Fin.lastCases with
  | last => exact .inr ⟨k, rfl⟩
  | cast v => exact .inl ⟨(v, k), rfl⟩

def glue (f : Dart n → Dart (n + 1)) (g : ZMod 4 → Dart (n + 1)) (x : Dart (n + 1)) :
    Dart (n + 1) :=
  Fin.lastCases (motive := fun _ => ZMod 4 → Dart (n + 1))
    g (fun v k => f (v, k)) x.1 x.2

@[simp] theorem glue_old (f : Dart n → Dart (n + 1)) (g) (d) : glue f g (old d) = f d := by
  simp [glue, old]
@[simp] theorem glue_new (f : Dart n → Dart (n + 1)) (g) (k) : glue f g (new k) = g k := by
  simp [glue, new]

@[simp] theorem old_inj (a b : Dart n) : old a = old b ↔ a = b := by
  simp [old, Prod.ext_iff, Fin.ext_iff]
@[simp] theorem new_inj (a b : ZMod 4) : (new a : Dart (n + 1)) = new b ↔ a = b := by
  simp [new]
@[simp] theorem old_ne_new (d : Dart n) (k) : old d ≠ new k := by
  intro h
  have : d.1.val = n := congrArg (fun x => x.1.val) h
  omega
@[simp] theorem new_ne_old (d : Dart n) (k) : new k ≠ old d :=
  fun h => old_ne_new d k h.symm

theorem port_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

/-- Subdivide the edge at `p` and add a loop on one side. -/
def monogon (M : Map4 n) (p : Dart n) : Map4 (n + 1) := by
  refine Map4.ofPairing (glue
    (fun d => if d = p then new 0 else if d = M.edge p then new 1 else old (M.edge d))
    (fun k => if k = 0 then old p else if k = 1 then old (M.edge p)
      else if k = 2 then new 3 else new 2)) ?_ ?_
  · intro x
    have hp := M.edge_no_fixed p
    rcases dart_cases x with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · by_cases h1 : d = p
      · simp +decide [h1]
      by_cases h2 : d = M.edge p
      · simp +decide [h2, hp]
      have h3 : M.edge d ≠ p := fun h => h2 (by rw [← h, M.edge_involutive])
      have h4 : M.edge d ≠ M.edge p := fun h =>
        h1 (by rw [← M.edge_involutive d, h, M.edge_involutive])
      simp [h1, h2, h3, h4, M.edge_involutive d]
    · rcases port_cases k with rfl | rfl | rfl | rfl <;> simp +decide [hp]
  · intro x
    rcases dart_cases x with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · simp only [glue_old]
      split
      · simp
      split
      · simp
      simp [M.edge_no_fixed]
    · rcases port_cases k with rfl | rfl | rfl | rfl <;> simp +decide

/-- Pinch the edges at `p` and `q` together at a new vertex.
Planarity additionally needs `p` and `q` on one face (see `Grown`). -/
def cofacial (M : Map4 n) (p q : Dart n) (hpq : p ≠ q) (he : M.edge p ≠ q) :
    Map4 (n + 1) := by
  refine Map4.ofPairing (glue
    (fun d => if d = M.edge p then new 0 else if d = p then new 1
      else if d = M.edge q then new 2 else if d = q then new 3 else old (M.edge d))
    (fun k => if k = 0 then old (M.edge p) else if k = 1 then old p
      else if k = 2 then old (M.edge q) else old q)) ?_ ?_
  · intro x
    have hp := M.edge_no_fixed p
    have hq := M.edge_no_fixed q
    have he' : M.edge q ≠ p := fun h => he (by rw [← h, M.edge_involutive])
    have hee : M.edge p ≠ M.edge q := fun h =>
      hpq (by rw [← M.edge_involutive p, h, M.edge_involutive])
    rcases dart_cases x with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · by_cases h1 : d = M.edge p
      · simp +decide [h1]
      by_cases h2 : d = p
      · simp +decide [h2, Ne.symm hp]
      by_cases h3 : d = M.edge q
      · simp +decide [h3, he', Ne.symm hee]
      by_cases h4 : d = q
      · simp +decide [h4, Ne.symm he, Ne.symm hpq, Ne.symm hq]
      have flip : ∀ a b, M.edge a = b → a = M.edge b := fun a b h => by
        rw [← h, M.edge_involutive]
      have k1 : M.edge d ≠ M.edge p := fun h =>
        h2 (by rw [flip _ _ h, M.edge_involutive])
      have k2 : M.edge d ≠ p := fun h => h1 (flip _ _ h)
      have k3 : M.edge d ≠ M.edge q := fun h =>
        h4 (by rw [flip _ _ h, M.edge_involutive])
      have k4 : M.edge d ≠ q := fun h => h3 (flip _ _ h)
      simp [h1, h2, h3, h4, k1, k2, k3, k4, M.edge_involutive d]
    · rcases port_cases k with rfl | rfl | rfl | rfl <;>
        simp +decide [hp.symm, he', hee.symm, he.symm, hpq.symm, hq.symm]
  · intro x
    rcases dart_cases x with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · simp only [glue_old]
      repeat' split
      all_goals simp [M.edge_no_fixed]
    · rcases port_cases k with rfl | rfl | rfl | rfl <;> simp +decide

/-! ## Growth preserves connectivity -/

/-- If every old edge can still be traversed, the bigger map is connected. -/
theorem connected_of_extension {M' : Map4 (n + 1)} (hM : Connected M)
    (hedge : ∀ e, sameGraphComponent M' (old e) (old (M.edge e)))
    (p : Dart n) (hp : sameGraphComponent M' (old p) (new 0)) : Connected M' := by
  have lift : ∀ a b, sameGraphComponent M a b → sameGraphComponent M' (old a) (old b) := by
    intro a b h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact hedge _
      · exact .rel _ _ (.inr rfl)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij
  have base : ∀ x, sameGraphComponent M' (old p) x := by
    intro x
    rcases dart_cases x with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · exact lift _ _ (hM p d)
    · exact hp.join (reach_vertex M' (new 0) k)
  exact fun a b => .trans _ _ _ (.symm _ _ (base a)) (base b)

/-- Travel from `a` into the new vertex and out to `b`. -/
theorem reach_through {M' : Map4 (n + 1)} {a b : Dart n} {i j : ZMod 4}
    (hi : M'.edge (old a) = new i) (hj : M'.edge (new j) = old b) :
    sameGraphComponent M' (old a) (old b) := by
  have h1 : sameGraphComponent M' (old a) (new i) := hi ▸ sameGraphComponent.stay.cross
  have h2 := (h1.join (reach_vertex M' (new i) j)).cross
  rwa [show ((new i : Dart (n + 1)).1, j) = new j from rfl, hj] at h2

theorem connected_monogon (hM : Connected M) (p : Dart n) :
    Connected (monogon M p) := by
  have hp := M.edge_no_fixed p
  refine connected_of_extension hM (fun e => ?_) p ?_
  · by_cases h1 : e = p
    · subst h1
      exact reach_through (i := 0) (j := 1)
        (by simp +decide [monogon, Map4.ofPairing])
        (by simp +decide [monogon, Map4.ofPairing])
    by_cases h2 : e = M.edge p
    · subst h2
      rw [M.edge_involutive]
      exact reach_through (i := 1) (j := 0)
        (by simp +decide [monogon, Map4.ofPairing, hp])
        (by simp +decide [monogon, Map4.ofPairing])
    have h := (sameGraphComponent.stay (M := monogon M p) (d := old e)).cross
    simpa +decide [monogon, Map4.ofPairing, h1, h2] using h
  · have h := (sameGraphComponent.stay (M := monogon M p) (d := old p)).cross
    simpa +decide [monogon, Map4.ofPairing] using h

theorem connected_cofacial (hM : Connected M) (p q : Dart n) (hpq : p ≠ q)
    (he : M.edge p ≠ q) : Connected (cofacial M p q hpq he) := by
  have hp := M.edge_no_fixed p
  have hq := M.edge_no_fixed q
  have he' : M.edge q ≠ p := fun h => he (by rw [← h, M.edge_involutive])
  have hee : M.edge p ≠ M.edge q := fun h =>
    hpq (by rw [← M.edge_involutive p, h, M.edge_involutive])
  refine connected_of_extension hM (fun e => ?_) (M.edge p) ?_
  · by_cases h1 : e = M.edge p
    · subst h1
      rw [M.edge_involutive]
      exact reach_through (i := 0) (j := 1)
        (by simp +decide [cofacial, Map4.ofPairing])
        (by simp +decide [cofacial, Map4.ofPairing])
    by_cases h2 : e = p
    · subst h2
      exact reach_through (i := 1) (j := 0)
        (by simp +decide [cofacial, Map4.ofPairing, Ne.symm hp])
        (by simp +decide [cofacial, Map4.ofPairing])
    by_cases h3 : e = M.edge q
    · subst h3
      rw [M.edge_involutive]
      exact reach_through (i := 2) (j := 3)
        (by simp +decide [cofacial, Map4.ofPairing, he', Ne.symm hee])
        (by simp +decide [cofacial, Map4.ofPairing])
    by_cases h4 : e = q
    · subst h4
      exact reach_through (i := 3) (j := 2)
        (by simp +decide [cofacial, Map4.ofPairing, Ne.symm he, Ne.symm hpq, Ne.symm hq])
        (by simp +decide [cofacial, Map4.ofPairing])
    have h := (sameGraphComponent.stay (M := cofacial M p q hpq he) (d := old e)).cross
    simpa +decide [cofacial, Map4.ofPairing, h1, h2, h3, h4] using h
  · have h := (sameGraphComponent.stay (M := cofacial M p q hpq he) (d := old (M.edge p))).cross
    simpa +decide [cofacial, Map4.ofPairing] using h

/-! ## The universes -/

/-- The one-vertex two-loop seed. -/
def figureEight : Map4 1 := adjacentBMap 1

inductive Grown : (n : Nat) → Map4 n → Prop
  | base : Grown 1 figureEight
  | mono {n : Nat} {M : Map4 n} (p : Dart n) : Grown n M → Grown (n + 1) (monogon M p)
  | cof {n : Nat} {M : Map4 n} (p q : Dart n) (hpq : p ≠ q) (he : M.edge p ≠ q) :
      sameFace M p q → Grown n M → Grown (n + 1) (cofacial M p q hpq he)

theorem connected_figureEight : Connected figureEight := by
  intro a b
  have h : a.1 = b.1 := Subsingleton.elim (α := Fin 1) _ _
  have := reach_vertex figureEight a b.2
  rwa [h] at this

theorem Grown.connected {n : Nat} {M : Map4 n} (h : Grown n M) : Connected M := by
  induction h with
  | base => exact connected_figureEight
  | mono p _ ih => exact connected_monogon ih p
  | cof p q hpq he _ _ ih => exact connected_cofacial ih p q hpq he

/-! ## Enumeration and the characterization of growth -/

/-- Vertex-major enumeration in clockwise port order. -/
def darts (n : Nat) : List (Dart n) :=
  (List.finRange n).flatMap fun v => [0, 1, 2, 3].map fun k => (v, k)

def index (d : Dart n) : Nat := 4 * d.1.val + d.2.val

/-- Every grown map is planar. Proved by UniverseGrowth.soundness. -/
def SoundnessStatement : Prop := ∀ n (M : Map4 n), Grown n M → IsPlanar M

/-- Growth covers connected nonempty planar maps. Proved by UniverseGrowth.completeness. -/
def CompletenessStatement : Prop :=
  ∀ n (M : Map4 n), 0 < n → Connected M → IsPlanar M →
    ∃ N, Grown n N ∧ Nonempty (Iso N M)

/-! ## Executable check (tests, not proofs) -/

/-- Darts in discovery order from a root. -/
def order (M : Map4 n) (root : Dart n) : Array (Dart n) := Id.run do
  let around := fun d => #[d, rotate d, rotate (rotate d), rotate (rotate (rotate d))]
  let mut o := around root
  for i in [0:4 * n] do
    if h : i < o.size then
      let e := M.edge o[i]
      if !o.contains e then o := o ++ around e
  return o

def rootedCode (M : Map4 n) (root : Dart n) : List Nat :=
  let o := (order M root).toList
  o.map fun d => o.idxOf (M.edge d)

def codes (M : Map4 n) : List (List Nat) := (darts n).map (rootedCode M)

def canonicalCode (M : Map4 n) : List Nat :=
  (codes M).foldl (fun best c => if best.isEmpty || decide (c < best) then c else best) []

/-- Visit a face once, including singleton faces. -/
def face (M : Map4 n) (d : Dart n) : List (Dart n) :=
  Traversal.bounded (facePerm M) d (4 * n) d

theorem mem_face {d e : Dart n} : e ∈ face M d ↔ sameFace M d e := by
  have h : Function.minimalPeriod (facePerm M) d ≤ 4 * n := by
    have h := (Traversal.nodup_cycle (facePerm M) d).length_le_card
    simpa [Dart, ZMod.card, mul_comm] using h
  rw [face, Traversal.bounded_eq_cycle _ _ _ h, Traversal.mem_cycle]
  rfl

def children (M : Map4 n) : List (Map4 (n + 1)) :=
  (darts n).map (monogon M) ++
  (darts n).flatMap fun p => (face M p).filterMap fun q =>
    if h : index p < index q ∧ p ≠ q ∧ M.edge p ≠ q then
      some (cofacial M p q h.2.1 h.2.2)
    else none

/-- Each executable child has a growth witness, including the face
condition for the two-edge insertion. -/
theorem Grown.child (h : Grown n M) {C : Map4 (n + 1)} (hc : C ∈ children M) :
    Grown (n + 1) C := by
  rcases List.mem_append.mp hc with hm | hf
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
    exact .mono p h
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hf
    obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp hp
    split at he
    · cases he
      exact .cof p q _ _ (mem_face.mp hq) h
    · contradiction

def dedupe (l : List (Map4 n)) : List (Map4 n) :=
  (l.foldl (fun (s : Std.HashSet (List Nat) × List (Map4 n)) M =>
    let c := canonicalCode M
    if s.1.contains c then s else (s.1.insert c, M :: s.2)) ({}, [])).2

/-- Executable planarity test, including disconnected maps. -/
def planarCheck (M : Map4 n) : Bool := faceCount M == n + 2 * graphCount M

theorem planarCheck_iff : planarCheck M = true ↔ IsPlanar M := by
  rw [planarCheck, beq_iff_eq, graphCount_eq, isPlanar_iff_faceCount]

/-- One generation, retaining the first representative of each canonical code. -/
def nextLevel (level : List (Map4 n)) : List (Map4 (n + 1)) :=
  dedupe (level.flatMap children)

/-- Counts for comparison with the book's unrooted and rooted enumeration. -/
def levelStats (level : List (Map4 n)) : ℕ × ℕ × Bool :=
  (level.length, (level.map fun M => (codes M).eraseDups.length).sum, level.all planarCheck)

/-- Run explicitly with `#eval report 4 [figureEight]` to inspect levels 1 through 5. -/
def report : (steps : Nat) → {n : Nat} → List (Map4 n) → IO Unit
  | steps, n, level => do
    let (unrooted, rooted, planar) := levelStats level
    IO.println s!"n={n}: {unrooted} unrooted, {rooted} rooted, planar={planar}"
    match steps with
    | 0 => pure ()
    | s + 1 => report s (nextLevel level)

end QuadDart
