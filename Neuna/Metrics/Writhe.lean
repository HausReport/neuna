/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.CrossingSign
public import Neuna.Representations.GaussDart.Basic
public import Neuna.Representations.GaussCode
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Writhe of signed Gauss codes

Writhe is the sum of oriented crossing signs, counting each crossing once via
its overpass visit. This definition is total on raw data; on malformed data it
is merely an overpass-sign sum. `writhe?` checks the structural precondition.
Cyclic normalization preserves the sum, as does whole-link reversal. For structurally
valid data, mirroring negates it: mirroring exchanges the roles of overpass and
underpass, and validity gives every crossing one visit of each carrying a shared sign.
No planar-realizability, geometric Reidemeister-invariance, or Jones-polynomial
invariance theorem is asserted, and a sign change under mirroring is not by itself a
separation of knot types.
-/

set_option linter.missingDocs true

@[expose] public section

namespace Neuna.Metrics
open Neuna.Representations
open Neuna.Representations.GaussDart
open Neuna.CombinatorialMaps

/-- Writhe as one crossing sign per crossing, read from the arrows: `crossingSignFrom` is the only
place the left/right rule is written, and this sums it once per crossing.

`writhe` below is the same sum taken over a code's overpass visits, and the two agree wherever a
code was read off a diagram: `writhe_toGaussCode` proves it for a based diagram and
`writhe_eq_of_import` for anything `fromGaussCode` accepts. What is not proved is that the visit
list meets each crossing exactly once for an arbitrary diagram; that is the step from the visit sum
below to this one. -/
def writheOfCrossings (incoming : Dart n → Bool) : Int :=
  ((List.finRange n).map fun v => crossingSignWeight incoming v).sum

/--
Sum crossing signs once per overpass visit, avoiding double-counting the two
visits of each well-formed crossing. Empty circles contribute zero. This raw
function does not check validity; use `writhe?` for untrusted diagrams.

The sign is read from the code, not from the arrows, because a code is the level at which a crossing
can be deleted; `writheOfCrossings` is the same `±1` read from the arrows, and `Sign.toInt` is the
only place either becomes a number.
-/
def writhe (D : Diagram) : Int :=
  (((encounters D).filter fun e => decide (e.strand = .over)).map
    fun e => Sign.toInt e.sign).sum

/-- One walk's overpass visits carry its crossings' port signs. -/
private theorem map_filter_walk (B : BasedDiagram) (k : ℕ) (d : Dart B.n) :
    List.map (fun e : Encounter => Sign.toInt e.sign)
        (List.filter (fun e : Encounter => decide (e.strand = .over)) (B.walk k d))
      = List.map (fun d : Dart B.n => crossingSignWeight B.diagram.incoming d.1)
        (List.filter (fun d : Dart B.n => isOver B.diagram d) (B.walkDarts k d)) := by
  rw [BasedDiagram.walk_eq_map_walkDarts, List.filter_map, List.map_map]
  have hpr : ((fun e : Encounter => decide (e.strand = .over)) ∘ B.read) = isOver B.diagram := by
    funext d
    exact BasedDiagram.read_over B d
  rw [hpr]
  congr 1

/-- **Agreement.** Read off a diagram, the code's writhe is the arrow-level sum over the overpass
visits: each visit carries the port sign of the crossing it is at (`BasedDiagram.read_sign`), so a
code that came from a diagram stores no sign the arrows dispute.

This is the sum over the darts the walks actually visit rather than over `writheOfCrossings`:
turning the visit list into one term per crossing needs the walk to meet each crossing once, which
is where the general statement waits. -/
theorem writhe_toGaussCode (B : BasedDiagram) :
    writhe B.toGaussCode
      = ((B.visitDarts.filter fun d => isOver B.diagram d).map
          fun d => crossingSignWeight B.diagram.incoming d.1).sum := by
  have key : ∀ slots : List (Option (Traversal B.n)),
      List.map (fun e : Encounter => Sign.toInt e.sign)
        (List.filter (fun e : Encounter => decide (e.strand = .over))
          (slots.flatMap fun
            | none => []
            | some t => B.walk t.length t.start))
      = List.map (fun d : Dart B.n => crossingSignWeight B.diagram.incoming d.1)
        (List.filter (fun d : Dart B.n => isOver B.diagram d)
          (slots.flatMap fun
            | none => []
            | some t => B.walkDarts t.length t.start)) := by
    intro slots
    induction slots with
    | nil => rfl
    | cons s ss ih =>
      rcases s with _ | t
      · simpa [List.flatMap_cons] using ih
      · rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, List.filter_append,
          List.map_append, List.map_append, map_filter_walk]
        rw [ih]
  rw [writhe, encounters, BasedDiagram.toGaussCode, BasedDiagram.visitDarts, ← List.flatMap_def]
  exact congrArg List.sum (key B.slots)

/-- **Agreement, at the code level.** A well-formed code that imports into a diagram has the same
writhe read from its stored signs and from the crossings' arrows, so the stored sign of a crossing
and `crossingSignFrom` never part company on a code that came from a diagram. -/
theorem writhe_eq_of_import {D : Diagram} {B : BasedDiagram} (h : fromGaussCode D = some B) :
    writhe D
      = ((B.visitDarts.filter fun d => isOver B.diagram d).map
          fun d => crossingSignWeight B.diagram.incoming d.1).sum := by
  rw [← (fromGaussCode_sound h).2]
  exact writhe_toGaussCode B

/-- Return the writhe of structurally valid data, or `none` for a malformed diagram. -/
def writhe? (D : Diagram) : Option Int :=
  if wellFormedCheck D then some (writhe D) else none

/--
Normalization preserves the raw overpass-sign sum by encounter permutation.
This covers every raw diagram, but proves neither geometric R2/R3 invariance
nor that an arbitrary structurally valid code has a planar realization.
-/
theorem writhe_normalize (D : Diagram) : writhe (normalize D) = writhe D := by
  unfold writhe
  exact (((normalize_encounters_perm D).filter _).map _).sum_eq

/-- Occurrences of an element, transported across an involution. -/
private lemma count_map_invol {α : Type} [BEq α] [LawfulBEq α] (f : α → α)
    (hf : ∀ x, f (f x) = x) (y : α) (l : List α) :
    (l.map f).count y = l.count (f y) := by
  rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply, beq_iff_eq]
  constructor
  · intro h; rw [← hf x, h]
  · intro h; rw [h, hf]

/-- Occurrences in a filtered list, split by whether the element passes the filter. -/
private lemma count_filter_ite {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) (y : α)
    (l : List α) : (l.filter p).count y = if p y then l.count y else 0 := by
  by_cases hp : p y = true
  · simp only [hp, ite_true]
    exact List.count_filter hp
  · simp only [hp, Bool.false_eq_true, ite_false, List.count_eq_zero]
    intro hmem
    rw [List.mem_filter] at hmem
    exact hp hmem.2

/-- Two distinct elements together occur at most as often as the list is long. -/
private lemma count_add_count_le_length {α : Type} [BEq α] [LawfulBEq α] {x y : α}
    (h : x ≠ y) (l : List α) : l.count x + l.count y ≤ l.length := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    rw [List.count_cons, List.count_cons, List.length_cons]
    split
    next hx =>
      split
      next hy =>
        rw [beq_iff_eq] at hx hy
        exact absurd (hx.symm.trans hy) h
      next hy => omega
    next hx =>
      split
      next hy => omega
      next hy => omega

/-- A visit is never its own mate, because the strands differ. -/
private lemma mate_ne_self (e : Encounter) : e.mate ≠ e := by
  intro h
  have h2 := congrArg Encounter.strand h
  cases hs : e.strand <;> simp [Encounter.mate, Strand.other, hs] at h2

/-- Taking the mate preserves the crossing label. -/
private lemma mate_crossing (e : Encounter) : e.mate.crossing = e.crossing := by
  cases e with | mk c s g => rfl

/-- Taking the mate twice returns the visit. -/
private lemma mate_self (e : Encounter) : e.mate.mate = e := by
  cases e with | mk c s g => cases s <;> rfl

/--
In a list where every label occurs exactly twice and every mate stays in the list,
each individual visit occurs exactly once.

Two distinct records sharing a label would push the visit count for that label past
two, so neither can repeat. This is a counting fact about lists, not a statement
about diagrams.
-/
private lemma count_eq_one_of_mem {l : List Encounter}
    (hc : ∀ e ∈ l, l.countP (fun f => f.crossing = e.crossing) = 2)
    (hm : ∀ e ∈ l, e.mate ∈ l) {e : Encounter} (he : e ∈ l) : l.count e = 1 := by
  set q : Encounter → Bool := fun f => f.crossing = e.crossing with hq
  have hqe : q e = true := by simp [hq]
  have hqm : q e.mate = true := by simp [hq, mate_crossing]
  have hlen : (l.filter q).length = 2 := by
    rw [← List.countP_eq_length_filter, hq]; exact hc e he
  have hmem_e : e ∈ l.filter q := by rw [List.mem_filter]; exact ⟨he, hqe⟩
  have hmem_m : e.mate ∈ l.filter q := by rw [List.mem_filter]; exact ⟨hm e he, hqm⟩
  have h1 : 0 < (l.filter q).count e := by rw [List.count_pos_iff]; exact hmem_e
  have h2 : 0 < (l.filter q).count e.mate := by rw [List.count_pos_iff]; exact hmem_m
  have h3 : (l.filter q).count e + (l.filter q).count e.mate ≤ (l.filter q).length :=
    count_add_count_le_length (x := e) (y := e.mate) (mate_ne_self e).symm _
  rw [hlen] at h3
  have hone : (l.filter q).count e = 1 := by omega
  rw [← hone] at *
  exact (List.count_filter hqe).symm

/-- Under the same hypotheses, the occurrence count is one exactly on membership. -/
private lemma count_eq_ite {l : List Encounter}
    (hc : ∀ e ∈ l, l.countP (fun f => f.crossing = e.crossing) = 2)
    (hm : ∀ e ∈ l, e.mate ∈ l) (y : Encounter) :
    l.count y = if y ∈ l then 1 else 0 := by
  by_cases h : y ∈ l
  · simp only [h, ite_true]; exact count_eq_one_of_mem hc hm h
  · simp only [h, ite_false]; exact List.count_eq_zero.mpr h

/-- Membership of a visit and of its mate agree when the list is closed under mates. -/
private lemma mate_mem_iff {l : List Encounter} (hm : ∀ e ∈ l, e.mate ∈ l) (g : Encounter) :
    (g.mate ∈ l) ↔ (g ∈ l) := by
  constructor
  · intro h
    have := hm g.mate h
    rwa [mate_self g] at this
  · intro h; exact hm g h

/-- A mate is an underpass exactly when the original visit is an overpass. -/
private lemma mate_strand_under {g : Encounter} :
    ((g.mate).strand = Strand.under) ↔ (g.strand = Strand.over) := by
  cases g with | mk c s g => cases s <;> simp [Encounter.mate, Strand.other]

/--
Under structural validity the underpass visits, mapped to their mates, are a
rearrangement of the overpass visits: each crossing supplies exactly one of each.

This is what makes the overpass-only writhe a crossing-wise sum, and so what allows
mirroring to negate it. It says nothing about planar realization.
-/
private lemma filter_under_mate_perm {l : List Encounter}
    (hc : ∀ e ∈ l, l.countP (fun f => f.crossing = e.crossing) = 2)
    (hm : ∀ e ∈ l, e.mate ∈ l) :
    ((l.filter (fun e => decide (e.strand = .under))).map Encounter.mate).Perm
      (l.filter (fun e => decide (e.strand = .over))) := by
  rw [List.perm_iff_count]
  intro g
  rw [count_map_invol Encounter.mate mate_self g]
  simp only [count_filter_ite, count_eq_ite hc hm, mate_mem_iff hm, mate_strand_under]

/--
Negating a sign negates its integer weight.
-/
private lemma Sign.toInt_neg (s : Sign) : Sign.toInt s.neg = -Sign.toInt s := by
  cases s <;> rfl

/--
Taking the mate preserves the integer weight, since it leaves the sign alone.
-/
private lemma Sign.toInt_mate (e : Encounter) :
    Sign.toInt e.mate.sign = Sign.toInt e.sign := rfl

/--
The sum of a pointwise-negated list is the negation of the sum.
-/
private lemma sum_map_neg (f : Encounter → ℤ) (l : List Encounter) :
    (l.map (fun e => -f e)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/--
Reversal does not change the writhe, because it only permutes encounters and the
overpass sum is a sum over that permutation.

This is a statement about raw data. It does not prove that reversing a knot's
orientation preserves any invariant beyond this sum.
-/
theorem writhe_reversed (D : Diagram) : writhe (reversed D) = writhe D := by
  unfold writhe
  exact ((((encounters_reversed_perm D).filter _).map _)).sum_eq

/--
Mirroring negates the writhe of a structurally valid diagram.

Mirroring swaps every strand and negates every sign, so the overpasses of the mirror
are the underpasses of the original with opposite signs. The two role sums agree
because structural validity gives every crossing exactly one overpass and one
underpass visit carrying one shared sign, so the writhe is well defined and flips.

Negative writhe does not by itself separate a knot from its mirror image: that is a
Reidemeister-level question this module does not model. The hypothesis is needed --
on malformed data the overpass sum is not a crossing-wise sum, and the result can
fail.
-/
theorem writhe_mirror {D : Diagram} (hD : WellFormed D) : writhe (mirror D) = -writhe D := by
  have hc : ∀ e ∈ encounters D, (encounters D).countP (fun f => f.crossing = e.crossing) = 2 :=
    fun e he => (hD.2 e he).2.1
  have hm : ∀ e ∈ encounters D, e.mate ∈ encounters D := fun e he => (hD.2 e he).2.2
  have hperm := filter_under_mate_perm hc hm
  have hP : ((fun e : Encounter => decide (e.strand = Strand.over)) ∘ Encounter.mirror)
      = fun e => decide (e.strand = Strand.under) := by
    funext e; cases e with | mk c s g => cases s <;> rfl
  have hW : ((fun e : Encounter => Sign.toInt e.sign) ∘ Encounter.mirror)
      = fun e => -Sign.toInt e.sign := by
    funext e; cases e with | mk c s g => simpa [Encounter.mirror] using Sign.toInt_neg g
  have expand : writhe (mirror D)
      = (((encounters D).filter (fun e => decide (e.strand = .under))).map
          (fun e => -Sign.toInt e.sign)).sum := by
    simp only [writhe, encounters_mirror, List.filter_map, List.map_map, hP, hW]
  have hSame : (((encounters D).filter (fun e => decide (e.strand = .under))).map
        (fun e => Sign.toInt e.sign)).sum
      = ((((encounters D).filter (fun e => decide (e.strand = .under))).map
          Encounter.mate).map (fun e => Sign.toInt e.sign)).sum := by
    simp only [List.map_map, Function.comp_def, Sign.toInt_mate]
  have hM : ((((encounters D).filter (fun e => decide (e.strand = .under))).map
        Encounter.mate).map (fun e => Sign.toInt e.sign)).sum
      = (((encounters D).filter (fun e => decide (e.strand = .over))).map
          (fun e => Sign.toInt e.sign)).sum :=
    (hperm.map (fun e => Sign.toInt e.sign)).sum_eq
  rw [expand, sum_map_neg, hSame, hM]
  rfl

end Neuna.Metrics
