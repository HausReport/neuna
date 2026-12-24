/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.Representations.Tangle.Sign
public import Neuna.Representations.TangleCodeIO

/-!
# Reading a tangle code off a tangle

`toCode` walks the strands of a `Tangle` and reports them as a tangle code, the direction
opposite to `parseTangleCode`.  A strand is an orbit of `d ↦ opposite (edge d)` on
interior darts, so walking is: from a boundary end take the edge inwards, and from an
interior dart cross the passage to the opposite port and then take the edge.

Three things come out of it beyond the code itself.  It derives the codes of the examples
instead of taking them on trust.  It discharges the parity argument of §3 of
`docs/tangle-code-grammar.md`: the arrow at the far boundary end is always the negation of
the arrow at the near one, so the two primes of an open strand agree
(`incoming_walk_inr` gives exactly that).  And it is the half of the round trip that was
missing, since the ports it reports are the ones the source actually uses rather than a
canonical relabelling.

Two things it does not do.  Closed strands are not reported: they need a canonical port
relabelling and a rotation, and no example needs them yet.  And the ports reported are not
canonical in the sense of §6, because that is a normal form for a code rather than a
property of a tangle.
-/

@[expose] public section

namespace Neuna.Representations
open Neuna.CombinatorialMaps

/-- From an interior dart, cross the passage and take the edge. -/
def stepInterior {n m : ℕ} (T : Tangle n m) (d : Dart n) : TangleDart n m :=
  T.edge (.inl (opposite d))

/-- Crossing a passage and then an edge flips the arrow twice, so it preserves it. -/
theorem incoming_stepInterior {n m : ℕ} (T : Tangle n m) (d : Dart n) :
    T.incoming (stepInterior T d) = T.incoming (.inl d) := by
  simp [stepInterior, T.incoming_edge, T.incoming_opposite]

/--
Walk along a strand, collecting interior darts, and stop at the first boundary end.

The fuel is the dart count, which is enough: the walk visits distinct interior darts
until it reaches a boundary one.
-/
def walk {n m : ℕ} (T : Tangle n m) :
    ℕ → TangleDart n m → List (Dart n) × TangleDart n m
  | 0, d => ([], d)
  | fuel + 1, .inr b =>
    match T.edge (.inr b) with
    | .inr b' => ([], .inr b')
    | .inl d => walk T fuel (.inl d)
  | fuel + 1, .inl d =>
    match T.edge (.inl (opposite d)) with
    | .inr b => ([d], .inr b)
    | .inl d' =>
      let r := walk T fuel (.inl d')
      (d :: r.1, r.2)

/-- A walk that starts at an interior dart ends with the same arrow it started with. -/
theorem incoming_walk_inl {n m : ℕ} (T : Tangle n m) (d : Dart n) (fuel : ℕ) :
    T.incoming (walk T fuel (.inl d)).2 = T.incoming (.inl d) := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    simp only [walk]
    split
    · rename_i b hb
      have h1 : T.incoming (.inr b) = !T.incoming (.inl (opposite d)) := by
        rw [← hb]; exact T.incoming_edge _
      rw [h1, T.incoming_opposite]
      simp
    · rename_i d' hd
      have h : T.incoming (.inl d') = T.incoming (.inl d) := by
        rw [← hd]; exact incoming_stepInterior T d
      rw [ih d', h]

/-- A walk that starts at a boundary end ends with the opposite arrow. -/
theorem incoming_walk_inr {n m : ℕ} (T : Tangle n m) (b : Fin (2 * m)) (fuel : ℕ) :
    T.incoming (walk T (fuel + 1) (.inr b)).2 = !T.incoming (.inr b) := by
  simp only [walk]
  split
  · rename_i b' hb
    have := T.incoming_edge (.inr b)
    rw [hb] at this
    simpa using this
  · rename_i d hd
    rw [incoming_walk_inl T d fuel]
    have h1 : T.incoming (.inl d) = !T.incoming (.inr b) := by
      rw [← hd]; exact T.incoming_edge _
    exact h1

/-- The label at a boundary index: indices run counterclockwise and labels clockwise from
`a`, so index `i` is the label at position `2m - i`. -/
def labelOfIndex (m : ℕ) (b : Fin (2 * m)) : Label :=
  let p := (2 * m - b.val) % (2 * m)
  ⟨Char.ofNat (97 + p % 26), p / 26⟩

/-- The `End` where a word starts: the prime is the arrow. -/
def startEnd {n m : ℕ} (T : Tangle n m) (b : Fin (2 * m)) : End :=
  ⟨labelOfIndex m b, T.incoming (.inr b)⟩

/-- The `End` where a word finishes: the prime is the negation of the arrow. -/
def finishEnd {n m : ℕ} (T : Tangle n m) (b : Fin (2 * m)) : End :=
  ⟨labelOfIndex m b, !T.incoming (.inr b)⟩

/-- The crossing visit recorded at an interior dart. -/
def visitAt {n m : ℕ} (T : Tangle n m) (d : Dart n) : Visit :=
  ⟨(d.2.val % 2 == 0) == T.over d.1, d.1.val + 1, signOf T d.1⟩

/-- The open words of a tangle, one per strand, each reported from its lower endpoint. -/
def openWords {n m : ℕ} (T : Tangle n m) : List TangleStrand :=
  (List.finRange (2 * m)).filterMap fun b =>
    match (walk T (4 * n + 2 * m + 1) (.inr b)).2 with
    | .inr b' =>
      if b.val < b'.val then
        some (.open (startEnd T b) (finishEnd T b')
          ((walk T (4 * n + 2 * m + 1) (.inr b)).1.map (visitAt T)))
      else none
    | .inl _ => none

/-- The code of a tangle, up to closed strands and canonical port relabelling. -/
def toCode {n m : ℕ} (T : Tangle n m) : TangleCode := openWords T

/-- The two primes of an open word agree, which is the parity argument of §3. -/
theorem openWord_primes_agree {n m : ℕ} (T : Tangle n m) (b b' : Fin (2 * m))
    (h : (walk T (4 * n + 2 * m + 1) (.inr b)).2 = .inr b') :
    (startEnd T b).primed = (finishEnd T b').primed := by
  have h1 := incoming_walk_inr T b (4 * n + 2 * m)
  rw [h] at h1
  simp only [startEnd, finishEnd]
  rw [h1]
  simp

end Neuna.Representations
