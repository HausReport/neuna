/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Basic
public import Neuna.Representations.Hole
public import Neuna.Representations.Sense
public import Neuna.Representations.CrossingSign

/-!
# The shared trace core

A trace over either layer is a choice at every original crossing, and nothing else: the
source — a link's oriented diagram or a tangle's decorated disk — is fixed and immutable.
Everything that follows from a choice alone, without looking at which kind of source it
sits on, is proved here once.

The one piece of the source such a proof needs is the inherited arrow at an original dart,
so it enters as `incoming : Dart n → Bool` rather than as a structure field. The link layer
passes its own `incoming`; the tangle layer passes the same function composed with the
boundary injection, which is the whole difference between the two.
-/

@[expose] public section
namespace Neuna.Representations
open Neuna.CombinatorialMaps

/-- Adjacent local pairings in the fixed cyclic port frame. The constructor suffixes
name geometric pairings; the A/B branch names are defined once by `TraceSmoothing.a`
and `TraceSmoothing.b`, with A = adjacentB and B = adjacentA. -/
inductive TraceSmoothing where
  /-- Ports (0,1) and (2,3). -/
  | adjacentA
  /-- Ports (0,3) and (1,2). -/
  | adjacentB
  deriving DecidableEq, Fintype

/-- Whether port `p` lies on the overpass, given that the overpass is on ports `0` and `2` when
`overEven` is set and on ports `1` and `3` when it is not.

This one bit is the whole of the over/under data at a crossing: a passage has one over and one
under port, and both passages of a crossing are determined by it. -/
def IsOverPort (overEven : Bool) (p : ZMod 4) : Bool := (p.val % 2 == 0) == overEven

namespace TraceSmoothing

/-- Port pairing delegated to the existing dart-level geometric primitives. -/
def port (s : TraceSmoothing) (p : ZMod 4) : ZMod 4 :=
  match s with
  | .adjacentA => (Neuna.CombinatorialMaps.adjacentA (n := 1) (0, p)).2
  | .adjacentB => (Neuna.CombinatorialMaps.adjacentB (n := 1) (0, p)).2

/-- Fixed A smoothing: swap ports 3/0 and 1/2, independently of over/under data. -/
def a : TraceSmoothing := .adjacentB

/-- Fixed B smoothing: swap ports 3/2 and 0/1, independently of over/under data. -/
def b : TraceSmoothing := .adjacentA

/-- The A branch uses the second adjacent geometric pairing. -/
@[simp] theorem a_eq_adjacentB : a = .adjacentB := rfl

/-- The B branch uses the first adjacent geometric pairing. -/
@[simp] theorem b_eq_adjacentA : b = .adjacentA := rfl

/-- The two branch names select different local pairings. -/
theorem a_ne_b : a ≠ b := by decide

/-- Every resolved local pairing is exactly one of the two named smoothings. -/
theorem a_or_b (s : TraceSmoothing) : s = a ∨ s = b := by
  cases s <;> simp [a, b]

/-- The fixed A smoothing swaps ports 3/0 and 1/2. -/
theorem a_port (p : ZMod 4) : a.port p = 3 - p := rfl

/-- The fixed B smoothing swaps ports 3/2 and 0/1. -/
theorem b_port (p : ZMod 4) : b.port p = 1 - p := rfl

/-- Compatibility is a property of inherited arrows, not topological orientability. -/
def Compatible (s : TraceSmoothing) (incoming : ZMod 4 → Bool) : Prop :=
  ∀ p, incoming (s.port p) = !incoming p

/-- The adjacent choice compatible with a given original four-port arrow assignment. -/
def compatibleChoice (incoming : ZMod 4 → Bool) : TraceSmoothing :=
  if incoming 0 = incoming 1 then .adjacentB else .adjacentA

/-- Collision joints within one original crossing, preserving both original ports. -/
def collisionPorts (s : TraceSmoothing) (incoming : ZMod 4 → Bool) :
    Finset (Finset (ZMod 4)) :=
  (Finset.univ.filter (fun p => incoming (s.port p) = incoming p)).image
    (fun p => {p, s.port p})

/-- Exactly the selected adjacent choice is compatible under the original opposite law. -/
theorem compatible_iff (incoming : ZMod 4 → Bool)
    (h : ∀ p, incoming (p + 2) = !incoming p) (s : TraceSmoothing) :
    s.Compatible incoming ↔ s = compatibleChoice incoming := by
  have finite : ∀ (f : ZMod 4 → Bool), (∀ p, f (p + 2) = !f p) → ∀ s,
      s.Compatible f ↔ s = compatibleChoice f := by
    unfold Compatible
    decide
  exact finite incoming h s

/-- The incompatible choice has two distinct marked joints; the compatible choice has none. -/
theorem collisionPorts_card (incoming : ZMod 4 → Bool)
    (h : ∀ p, incoming (p + 2) = !incoming p) (s : TraceSmoothing) :
    (s.collisionPorts incoming).card = if s = compatibleChoice incoming then 0 else 2 := by
  have finite : ∀ (f : ZMod 4 → Bool), (∀ p, f (p + 2) = !f p) → ∀ s,
      (s.collisionPorts f).card = if s = compatibleChoice f then 0 else 2 := by decide
  exact finite incoming h s

end TraceSmoothing

/-- A smoothing state: a choice at every original crossing, retained or resolved. -/
abbrev Choice (n : ℕ) := Fin n → Option TraceSmoothing

namespace TraceCore
variable {n : ℕ}

/-- Recover the ordered original-edge incidences between consecutive visits of a valid cyclic
joint traversal: each exit is paired with the next entry, wrapping the last exit to the first
entry. Only the supplied list is used; no source wiring is consulted or validated. Empty input
returns empty output, and a singleton joint returns its reversed dart pair. -/
def edgesOfJointVisits (visits : List (Dart n × Dart n)) : List (Dart n × Dart n) :=
  (visits.map Prod.snd).zip ((visits.rotate 1).map Prod.fst)

/-- A cyclic list of joint visits determines exactly
one original edge per joint. -/
@[simp]
theorem edgesOfJointVisits_length
    (visits : List (Dart n × Dart n)) :
    (edgesOfJointVisits visits).length = visits.length := by
  simp [edgesOfJointVisits]

/-- Rotating a cyclic list of joint visits rotates the
recovered edge list by the same amount. -/
theorem edgesOfJointVisits_rotate
    (visits : List (Dart n × Dart n)) (k : ℕ) :
    edgesOfJointVisits (visits.rotate k) =
      (edgesOfJointVisits visits).rotate k := by
  unfold edgesOfJointVisits List.zip
  rw [List.zipWith_rotate_distrib _ _ _ _ (by simp)]
  simp only [← List.map_rotate, List.rotate_rotate,
    Nat.add_comm k 1]

/-- Changing the starting joint of a cyclic traversal
preserves the multiset of recovered edges. -/
theorem edgesOfJointVisits_rotate_multiset
    (visits : List (Dart n × Dart n)) (k : ℕ) :
    (↑(edgesOfJointVisits (visits.rotate k)) :
      Multiset (Dart n × Dart n)) =
    ↑(edgesOfJointVisits visits) := by
  rw [edgesOfJointVisits_rotate]
  exact Multiset.coe_eq_coe.mpr (List.rotate_perm _ _)

/-- Traverse the same cyclic joint list in the opposite
direction, exchanging entry and exit at every joint. -/
def reverseJointVisits
    (visits : List (Dart n × Dart n)) :
    List (Dart n × Dart n) :=
  visits.reverse.map Prod.swap

/-- Reversing traversal twice restores the original visits. -/
@[simp]
theorem reverseJointVisits_involutive
    (visits : List (Dart n × Dart n)) :
    reverseJointVisits (reverseJointVisits visits) = visits := by
  simp [reverseJointVisits, List.map_reverse,
    List.map_map, Function.comp_def]

private theorem rotate_reverse_rotate_one
    {α : Type*} (l : List α) :
    ((l.rotate 1).reverse).rotate 1 = l.reverse := by
  cases l with
  | nil => simp
  | cons a l =>
    simp [List.rotate_cons_succ]

/-- Reversing traversal reverses the recovered edge list,
rotates it by one position, and exchanges the endpoints
of every edge. -/
theorem edgesOfJointVisits_reverse
    (visits : List (Dart n × Dart n)) :
    edgesOfJointVisits (reverseJointVisits visits) =
      ((edgesOfJointVisits visits).reverse.rotate 1).map
        Prod.swap := by
  have hfst :
      (edgesOfJointVisits visits).map Prod.fst =
        visits.map Prod.snd := by
    unfold edgesOfJointVisits
    apply List.map_fst_zip
    simp
  have hsnd :
      (edgesOfJointVisits visits).map Prod.snd =
        (visits.rotate 1).map Prod.fst := by
    unfold edgesOfJointVisits
    apply List.map_snd_zip
    simp
  rw [← List.zip_unzip
    ((edgesOfJointVisits visits).reverse.rotate 1)]
  rw [List.unzip_eq_map, List.zip_swap]
  simp only [List.map_rotate, List.map_reverse, hfst, hsnd]
  unfold edgesOfJointVisits reverseJointVisits
  simp [List.map_rotate, List.map_reverse, List.map_map,
    Function.comp_def, rotate_reverse_rotate_one]

/-- Forget the traversal direction of an edge. -/
def unorderedEdge (e : Dart n × Dart n) :
    Finset (Dart n) :=
  {e.1, e.2}

/-- Exchanging endpoints preserves an unordered edge. -/
@[simp]
theorem unorderedEdge_swap (e : Dart n × Dart n) :
    unorderedEdge e.swap = unorderedEdge e := by
  ext d
  simp [unorderedEdge, or_comm]

/-- The multiset of undirected original edges recovered
from a cyclic list of joint visits. -/
def edgeMultisetOfJointVisits
    (visits : List (Dart n × Dart n)) :
    Multiset (Finset (Dart n)) :=
  ↑((edgesOfJointVisits visits).map unorderedEdge)

/-- Reversing traversal preserves the multiset of
recovered undirected edges. -/
theorem edgeMultisetOfJointVisits_reverse
    (visits : List (Dart n × Dart n)) :
    edgeMultisetOfJointVisits (reverseJointVisits visits) =
      edgeMultisetOfJointVisits visits := by
  unfold edgeMultisetOfJointVisits
  rw [edgesOfJointVisits_reverse, List.map_map]
  have h :
      unorderedEdge (n := n) ∘ Prod.swap =
        unorderedEdge := by
    funext e
    exact unorderedEdge_swap e
  rw [h]
  apply Multiset.coe_eq_coe.mpr
  exact ((List.rotate_perm _ 1).trans
    (List.reverse_perm _)).map unorderedEdge

/-- The multiset of undirected original edges recovered
from a collection of cyclic joint traversals. -/
def edgeMultisetOfCircles
    (circles : List (List (Dart n × Dart n))) :
    Multiset (Finset (Dart n)) :=
  circles.foldr
    (fun visits acc => edgeMultisetOfJointVisits visits + acc)
    0

/-- Permuting the circles preserves the multiset of
recovered undirected edges. -/
theorem edgeMultisetOfCircles_perm
    {circles circles' : List (List (Dart n × Dart n))}
    (h : circles.Perm circles') :
    edgeMultisetOfCircles circles =
      edgeMultisetOfCircles circles' := by
  unfold edgeMultisetOfCircles
  induction h with
  | nil => rfl
  | cons a h ih =>
    simp only [List.foldr_cons, ih]
  | swap a b l =>
    simp only [List.foldr_cons]
    exact add_left_comm _ _ _
  | trans _ _ ih₁ ih₂ =>
    exact ih₁.trans ih₂

/-- A circle contributes exactly one recovered
undirected edge per joint. -/
@[simp]
theorem edgeMultisetOfJointVisits_card
    (visits : List (Dart n × Dart n)) :
    (edgeMultisetOfJointVisits visits).card =
      visits.length := by
  simp [edgeMultisetOfJointVisits]

/-- The number of recovered undirected edges equals
the total number of joints across all circles. -/
theorem edgeMultisetOfCircles_card
    (circles : List (List (Dart n × Dart n))) :
    (edgeMultisetOfCircles circles).card =
      (circles.map List.length).sum := by
  unfold edgeMultisetOfCircles
  induction circles with
  | nil => simp
  | cons c cs ih =>
    simp [ih]




/-- Interior strand pairing, built from the four-port operations.  A retained crossing
pairs opposite ports; a smoothed one pairs the adjacent ports its choice names. -/
abbrev pairing (c : Choice n) (d : Dart n) : Dart n :=
  match c d.1 with
  | none => opposite d
  | some .adjacentA => adjacentA d
  | some .adjacentB => adjacentB d

/-- A retained crossing pairs opposite ports. -/
@[simp] theorem pairing_of_none (c : Choice n) (d : Dart n) (h : c d.1 = none) :
    pairing c d = opposite d := by simp [pairing, h]

/-- An adjacent-A crossing pairs ports one apart. -/
@[simp] theorem pairing_of_adjacentA (c : Choice n) (d : Dart n)
    (h : c d.1 = some .adjacentA) : pairing c d = adjacentA d := by simp [pairing, h]

/-- An adjacent-B crossing pairs ports three apart. -/
@[simp] theorem pairing_of_adjacentB (c : Choice n) (d : Dart n)
    (h : c d.1 = some .adjacentB) : pairing c d = adjacentB d := by simp [pairing, h]

/-- Every local pairing stays at its original crossing. -/
@[simp] theorem pairing_fst (c : Choice n) (d : Dart n) : (pairing c d).1 = d.1 := by
  unfold pairing
  split <;> rfl

/-- Local pairings are involutions for partial as well as complete states. -/
theorem pairing_involutive (c : Choice n) : Function.Involutive (pairing c) := by
  intro d
  cases h : c d.1 with
  | none => simpa [pairing, h, opposite, adjacentA, adjacentB] using opposite_involutive d
  | some s =>
    cases s with
    | adjacentA => simp [pairing, h, adjacentA]
    | adjacentB => simp [pairing, h, adjacentB]

/-- No local pairing identifies a dart with itself. -/
theorem pairing_no_fixed (c : Choice n) (d : Dart n) : pairing c d ≠ d := by
  unfold pairing
  split
  · exact opposite_no_fixed d
  · exact adjacentA_no_fixed d
  · exact adjacentB_no_fixed d

/-- A complete state has an adjacent choice at every original crossing. -/
abbrev Complete (c : Choice n) : Prop := ∀ v, c v ≠ none

/-- No original crossing has been smoothed: the state a diagram itself occupies, and the dual of
`Complete`. The root of a smoothing tree is a diagram; a terminal leaf is `Complete`. -/
abbrev IsDiagram (c : Choice n) : Prop := ∀ v, c v = none

/-- Being a diagram is the same as the constant `none` choice. -/
theorem isDiagram_iff (c : Choice n) : IsDiagram c ↔ c = fun _ => none :=
  ⟨fun h => funext h, fun h v => by rw [h]⟩

/-- A diagram pairs opposite ports at every crossing, so its strands are the source's own. -/
theorem pairing_of_isDiagram (c : Choice n) (h : IsDiagram c) (d : Dart n) :
    pairing c d = opposite d :=
  pairing_of_none c d (h d.1)

/-- Resolve one more original crossing, leaving the others alone. -/
abbrev smooth (c : Choice n) (v : Fin n) (s : TraceSmoothing) : Choice n :=
  Function.update c v (some s)

/-- Smoothing leaves every other original crossing's choice unchanged. -/
@[simp] theorem smooth_choice_of_ne (c : Choice n) (v : Fin n) (s : TraceSmoothing)
    (w : Fin n) (hw : w ≠ v) : smooth c v s w = c w := Function.update_of_ne hw _ _

/-- The resolved crossing now carries exactly the requested local smoothing. -/
@[simp] theorem smooth_choice_self (c : Choice n) (v : Fin n) (s : TraceSmoothing) :
    smooth c v s v = some s := by
  simp [smooth]

/-- Resolving any crossing leaves a state that is no longer a diagram. -/
theorem not_isDiagram_smooth (c : Choice n) (v : Fin n) (s : TraceSmoothing) :
    ¬ IsDiagram (smooth c v s) := by
  intro h
  have hv : smooth c v s v = none := h v
  rw [smooth_choice_self] at hv
  exact (Option.some_ne_none s) hv

/-- An existing local strand pairing is unchanged at the other crossings. -/
theorem smooth_pairing_of_ne (c : Choice n) (v : Fin n) (s : TraceSmoothing)
    (d : Dart n) (hd : d.1 ≠ v) : pairing (smooth c v s) d = pairing c d := by
  simp only [pairing, smooth_choice_of_ne c v s d.1 hd]

/-- Smoothing two distinct crossings is independent of the order. -/
theorem smooth_commute (c : Choice n) (v w : Fin n) (s t : TraceSmoothing)
    (hne : v ≠ w) : smooth (smooth c v s) w t = smooth (smooth c w t) v s := by
  change Function.update (Function.update c v (some s)) w (some t) =
    Function.update (Function.update c w (some t)) v (some s)
  funext u
  by_cases hu : u = v <;> by_cases hu' : u = w <;> simp_all

/-- A collision marks an actual adjacent joint whose inherited arrows agree. -/
abbrev CollisionAt (c : Choice n) (incoming : Dart n → Bool) (d : Dart n) : Prop :=
  c d.1 ≠ none ∧ incoming (pairing c d) = incoming d

/-- Original dart incidences touching collision joints. -/
abbrev collisionDarts (c : Choice n) (incoming : Dart n → Bool) : Finset (Dart n) :=
  Finset.univ.filter (CollisionAt c incoming)

/-- Unordered collision joints, counted once despite their two dart incidences. -/
abbrev collisionJoints (c : Choice n) (incoming : Dart n → Bool) :
    Finset (Finset (Dart n)) :=
  (collisionDarts c incoming).image (fun d => {d, pairing c d})

/-- Total collision joints, rather than their twice-counted port incidences. -/
abbrev collisionCount (c : Choice n) (incoming : Dart n → Bool) : ℕ :=
  (collisionJoints c incoming).card

/-- The colour two equal arrows give a joint: both in is black, both out is white. -/
def holeOfIncoming (b : Bool) : Hole := if b then .black else .white

/-- A joint whose arrows both point in is black. -/
@[simp] theorem holeOfIncoming_black_iff (b : Bool) : holeOfIncoming b = .black ↔ b = true := by
  cases b <;> simp [holeOfIncoming]

/-- A joint whose arrows both point out is white. -/
@[simp] theorem holeOfIncoming_white_iff (b : Bool) : holeOfIncoming b = .white ↔ b = false := by
  cases b <;> simp [holeOfIncoming]

/-- The colour of the collision at one dart, when its joint collides.

Both darts of a collided joint point the same way, so the joint has one colour: `black` when both
point into the crossing, `white` when both point away from it. A joint that does not collide has
no colour, which is why this is an `Option`. -/
abbrev collisionHole (c : Choice n) (incoming : Dart n → Bool) (d : Dart n) : Option Hole :=
  if CollisionAt c incoming d then some (holeOfIncoming (incoming d)) else none

/-- The collisions of a walk, in traversal order: one letter per collided visit. -/
def collisionWordOf (c : Choice n) (incoming : Dart n → Bool) (ds : List (Dart n)) :
    HoleWord :=
  ds.filterMap (collisionHole c incoming)

/-- A visit is a black hole exactly when its joint collides with both arrows pointing in. -/
theorem collisionHole_eq_black_iff (c : Choice n) (incoming : Dart n → Bool) (d : Dart n) :
    collisionHole c incoming d = some .black ↔ CollisionAt c incoming d ∧ incoming d = true := by
  unfold collisionHole
  by_cases h : CollisionAt c incoming d <;> simp [h]

/-- A visit is a white hole exactly when its joint collides with both arrows pointing out. -/
theorem collisionHole_eq_white_iff (c : Choice n) (incoming : Dart n → Bool) (d : Dart n) :
    collisionHole c incoming d = some .white ↔ CollisionAt c incoming d ∧ incoming d = false := by
  unfold collisionHole
  by_cases h : CollisionAt c incoming d <;> simp [h]

/-- Whether a dart sits on the overpass. Over and under are not stored on a source, they are the
port parity: ports `0` and `2` over, `1` and `3` under. -/
def overDart (d : Dart n) : Bool := d.2 == 0 || d.2 == 2

/-- The signed contribution of one visit to the strand it belongs to.

A visit joins two adjacent ports, one over and one under, so the strand turns from one strand of the
crossing onto the other and the sign of that turn is the crossing's sign. Taking the joint from its
underport to its overport sees the same crossing from the other strand, so it takes the opposite
sign. A passage joins opposite ports instead: nothing is turned, and a strand that has not been
smoothed there is not a circle, so a passage contributes nothing. -/
def visitSignAt (incoming : Dart n → Bool) (pair : Dart n → Dart n) (d : Dart n) : Int :=
  let p := (pair d).2
  if p = d.2 + 2 then 0
  else if overDart d then crossingSignWeight incoming d.1
  else -crossingSignWeight incoming d.1

/-- The sense a walk carries.

Any collision makes the strand's sense unreportable, so the walk reports its collisions, in the
order it met them. A walk that meets none is a circle, and its sense is the net sign of its visits,
with `unoriented` when the visits carry both signs and cancel.

The two layers share this rule: `●`/`○` letters are the same letters whether the strand closes
inside a disk or returns to its boundary, and a circle's orientation is the same rotation number
whether the source is a link or a tangle.
-/
def senseOfWalk (word : HoleWord) (sign : Int) : Sense :=
  if word.isEmpty then
    if sign = 0 then .unoriented else .directed (0 < sign)
  else .collided word

/-- A diagram has no collisions: a collision requires a smoothed crossing. -/
theorem not_collisionAt_of_isDiagram (c : Choice n) (incoming : Dart n → Bool)
    (h : IsDiagram c) (d : Dart n) : ¬ CollisionAt c incoming d :=
  fun hc => hc.1 (h d.1)

/-- A diagram touches no collision dart. -/
theorem collisionDarts_eq_empty_of_isDiagram (c : Choice n) (incoming : Dart n → Bool)
    (h : IsDiagram c) : collisionDarts c incoming = ∅ :=
  Finset.filter_false_of_mem fun d _ => not_collisionAt_of_isDiagram c incoming h d

/-- A diagram carries no collision joints at all. -/
theorem collisionCount_eq_zero_of_isDiagram (c : Choice n) (incoming : Dart n → Bool)
    (h : IsDiagram c) : collisionCount c incoming = 0 := by
  simp [collisionCount, collisionJoints, collisionDarts_eq_empty_of_isDiagram c incoming h]

/-- Further smoothing preserves all previously introduced collision identities. -/
theorem collisionJoints_subset_smooth (c : Choice n) (incoming : Dart n → Bool)
    (v : Fin n) (s : TraceSmoothing) (h : c v = none) :
    collisionJoints c incoming ⊆ collisionJoints (smooth c v s) incoming := by
  intro joint hj
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
  have hd' := (Finset.mem_filter.mp hd).2
  have hn : d.1 ≠ v := by
    intro he
    exact hd'.1 (he ▸ h)
  refine Finset.mem_image.mpr ⟨d, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by
      simpa only [CollisionAt, smooth_choice_of_ne c v s d.1 hn,
        smooth_pairing_of_ne c v s d hn] using hd'⟩
  · rw [smooth_pairing_of_ne c v s d hn]

/-- Over `Bool`, differing from the negation is equality. -/
theorem bool_eq_of_ne_not : ∀ a b : Bool, a ≠ !b → a = b := by decide

/-- A resolved crossing names its smoothing. -/
theorem exists_smoothing_of_ne_none {c : Choice n} {v : Fin n} (h : c v ≠ none) :
    ∃ s, c v = some s := by
  cases hh : c v with
  | none => exact absurd hh h
  | some s => exact ⟨s, rfl⟩

/-- A resolved crossing's local pairing moves only the port, and moves it exactly as the
selected smoothing's port map says. -/
theorem pairing_snd_of_some (c : Choice n) (d : Dart n) (s : TraceSmoothing)
    (h : c d.1 = some s) : (pairing c d).2 = s.port d.2 := by
  cases s <;> simp [pairing, h, TraceSmoothing.port, adjacentA, adjacentB]

/-- Collisions are a per-crossing matter: a state has no collision joint anywhere exactly
when every crossing it has resolved carries the smoothing compatible with that crossing's
own inherited arrows. Nothing about the crossing's neighbours enters. -/
theorem collisionFree_iff_compatible (c : Choice n) (incoming : Dart n → Bool) :
    (∀ d, ¬ CollisionAt c incoming d) ↔
      ∀ (v : Fin n) (s : TraceSmoothing), c v = some s →
        s.Compatible (fun p => incoming (v, p)) := by
  constructor
  · intro hfree v s hcv
    by_contra hnot
    obtain ⟨p, hp⟩ := not_forall.mp hnot
    have hpp : incoming (v, s.port p) = incoming (v, p) := bool_eq_of_ne_not _ _ hp
    have hpair : pairing c (v, p) = (v, s.port p) := by
      apply Prod.ext
      · exact pairing_fst c (v, p)
      · exact pairing_snd_of_some c (v, p) s hcv
    apply hfree (v, p)
    refine ⟨?_, ?_⟩
    · rw [hcv]; simp
    · rw [hpair]; exact hpp
  · intro hcomp d hcol
    obtain ⟨hdl, har⟩ := hcol
    obtain ⟨s, hs⟩ := exists_smoothing_of_ne_none hdl
    have hnot := hcomp d.1 s hs d.2
    have hpair : pairing c d = (d.1, s.port d.2) := by
      apply Prod.ext
      · exact pairing_fst c d
      · exact pairing_snd_of_some c d s hs
    rw [hpair] at har
    have hnot' : incoming (d.1, s.port d.2) = !incoming (d.1, d.2) := hnot
    rw [har] at hnot'
    have hb : incoming (d.1, d.2) = !incoming (d.1, d.2) := hnot'
    cases hval : incoming (d.1, d.2) <;> simp [hval] at hb

/-- Resolving every crossing compatibly: the leaf R2 singles out. -/
abbrev compatibleState (incoming : Dart n → Bool) : Choice n :=
  fun v => some (TraceSmoothing.compatibleChoice (fun p => incoming (v, p)))

/-- R2 in the trace language. A complete state is collision-free at exactly one leaf of the
smoothing tree: the one that resolves every crossing compatibly. The bracket's rule "take
the unique collision-free leaf" therefore has a single candidate, whatever the tree. -/
theorem collisionFree_iff_eq_compatibleState (c : Choice n) (incoming : Dart n → Bool)
    (halt : ∀ v p, incoming (v, p + 2) = !incoming (v, p)) (hc : Complete c) :
    (∀ d, ¬ CollisionAt c incoming d) ↔ c = compatibleState incoming := by
  rw [collisionFree_iff_compatible c incoming]
  constructor
  · intro h
    funext v
    obtain ⟨s, hs⟩ := exists_smoothing_of_ne_none (hc v)
    rw [hs]
    congr 1
    exact (TraceSmoothing.compatible_iff _ (halt v) s).mp (h v s hs)
  · intro h v s hs
    have hcv : c v = some (TraceSmoothing.compatibleChoice (fun p => incoming (v, p))) := by
      rw [h]
    rw [hs] at hcv
    have hcs : s = TraceSmoothing.compatibleChoice (fun p => incoming (v, p)) :=
      Option.some.inj hcv
    simpa [hcs] using (TraceSmoothing.compatible_iff _ (halt v) _).mpr rfl

/-- The complete collision-free leaf exists and is unique: the four-leaf tree carries one. -/
theorem existsUnique_collisionFree (incoming : Dart n → Bool)
    (halt : ∀ v p, incoming (v, p + 2) = !incoming (v, p)) :
    ∃! k : Choice n, Complete k ∧ ∀ d, ¬ CollisionAt k incoming d := by
  refine ⟨compatibleState incoming, ⟨fun v => by simp [compatibleState], ?_⟩, ?_⟩
  · rw [collisionFree_iff_compatible _ _]
    intro v s hs
    obtain hcs : TraceSmoothing.compatibleChoice (fun p => incoming (v, p)) = s :=
      Option.some.inj hs
    rw [← hcs]
    exact (TraceSmoothing.compatible_iff _ (halt v) _).mpr rfl
  · intro k hk
    exact (collisionFree_iff_eq_compatibleState k incoming halt hk.1).mp hk.2

/-- An empty set of collided incidences is the same as no collision anywhere. -/
theorem collisionDarts_eq_empty_iff (c : Choice n) (incoming : Dart n → Bool) :
    collisionDarts c incoming = ∅ ↔ ∀ d, ¬ CollisionAt c incoming d := by
  simp [collisionDarts, Finset.eq_empty_iff_forall_notMem]

/-- A collision count of zero is the same as no collided incidence. -/
theorem collisionCount_eq_zero_iff (c : Choice n) (incoming : Dart n → Bool) :
    collisionCount c incoming = 0 ↔ collisionDarts c incoming = ∅ := by
  simp [collisionCount, collisionJoints]

end TraceCore
end Neuna.Representations
