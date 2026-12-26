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

The over/under letters and the crossing signs come from an explicit over assignment, since a
`Tangle` does not store one.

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

open Neuna.Clean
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

/-- The crossing visit recorded at an interior dart, under an explicit over assignment. -/
def visitAt {n m : ℕ} (T : Tangle n m) (overChoice : Fin n → Bool) (d : Dart n) : Encounter :=
  Encounter.ofOver ((d.2.val % 2 == 0) == overChoice d.1) (d.1.val + 1) (signOf T overChoice d.1)

/-- The open words of a tangle, one per strand, each reported from its lower endpoint. -/
def openWords {n m : ℕ} (T : Tangle n m) (overChoice : Fin n → Bool) : List TangleStrand :=
  (List.finRange (2 * m)).filterMap fun b =>
    match (walk T (4 * n + 2 * m + 1) (.inr b)).2 with
    | .inr b' =>
      if b.val < b'.val then
        some (.arc (startEnd T b) (finishEnd T b')
          ((walk T (4 * n + 2 * m + 1) (.inr b)).1.map (visitAt T overChoice)))
      else none
    | .inl _ => none

/-- The rotation of the free circle a smoothed kink leaves behind.

A kink is a loop edge joining two adjacent ports of one crossing.  The strand travels that
edge from the end whose arrow points away from the crossing to the end whose arrow points
toward it, then returns through the crossing along the smoothing arc.  Ports are numbered
clockwise, so the round trip is clockwise exactly when the travel along the edge runs in the
direction of increasing port number, that is when the lower port's arrow points inwards.
-/
def kinkRotation {n m : ℕ} (T : Tangle n m) (d : Dart n) : Option Neuna.Clean.Circle :=
  match T.edge (.inl d) with
  | .inl d' =>
    if d'.1 = d.1 ∧ d'.2 = d.2 + 1 then
      some (if T.incoming (.inl d) then Neuna.Clean.Circle.positive
        else Neuna.Clean.Circle.negative)
    else none
  | .inr _ => none

/--
The sense a smoothed kink's free circle carries.

A kink whose loop edge joins ports `q` and `q + 1` is closed by the smoothing that pairs the
other two ports: `adjacentA` when `q` is even, `adjacentB` when it is odd. That closing joint
is the only joint on the resulting circle, so the circle is directed exactly when the
smoothing agrees with the arrows there, and otherwise it carries exactly one conflict.

Counterclockwise is `true`, matching `+` in the code. An
edge that is not a kink is not a circle at all and supplies no sense, which is `unoriented`
rather than `collided`: nothing was measured for it to disagree with.

The incompatible branch is not exercised by any fixture in `Tests`; both example curls close
at a compatible smoothing, so they stay directed.
-/
def kinkSense {n m : ℕ} (T : Tangle n m) (d : Dart n) : Sense :=
  match kinkRotation T d with
  | none => .unoriented
  | some c =>
    let s : TraceSmoothing := if d.2.val % 2 = 0 then .adjacentA else .adjacentB
    match ([0, 1, 2, 3] : List (ZMod 4)).find? fun p =>
        decide (T.incoming (.inl (d.1, s.port p)) = T.incoming (.inl (d.1, p))) with
    | none => .directed (c == Neuna.Clean.Circle.positive)
    | some p => .collided [TraceCore.holeOfIncoming (T.incoming (.inl (d.1, p)))]

/-- The direction a code writes for a smoothed kink: counterclockwise is `true`. A kink that
closes at a conflicting smoothing writes no direction, since it has none to write. -/
def kinkForward {n m : ℕ} (T : Tangle n m) (d : Dart n) : Option Bool :=
  (kinkSense T d).toOption

/-- The free circles of a tangle, carrying whatever sense they were given.  A directed circle
writes its sign, an unoriented one writes nothing, and one whose arrows conflict writes `?`. -/
def freeCircleWords {n m : ℕ} (T : Tangle n m) : List TangleStrand :=
  (List.finRange T.freeCircles).map fun i => .closed (T.circles.get i) []

/-- One step along a closed strand: the passage, then the edge. -/
def closedStep {n m : ℕ} (T : Tangle n m) (d : Dart n) : TangleDart n m :=
  T.edge (.inl (opposite d))

/-- The darts of the closed strand through `start`, or `none` when the walk reaches the boundary,
in which case the strand through `start` is an arc.

The walk stops on either dart of the starting passage, because a passage is one visit and its two
darts lie in the two halves of the walk. -/
def closedOrbit {n m : ℕ} (T : Tangle n m) (start : Dart n) : ℕ → Dart n → Option (List (Dart n))
  | 0, _ => none
  | fuel + 1, d =>
    match closedStep T d with
    | .inr _ => none
    | .inl next =>
      if next = start ∨ next = opposite start then some [d]
      else (closedOrbit T start fuel next).map fun ds => d :: ds

/-- The interior darts the open words already used. -/
def arcDarts {n m : ℕ} (T : Tangle n m) : List (Dart n) :=
  (List.finRange (2 * m)).flatMap fun b =>
    match (walk T (4 * n + 2 * m + 1) (.inr b)).2 with
    | .inr b' => if b.val < b'.val then (walk T (4 * n + 2 * m + 1) (.inr b)).1 else []
    | .inl _ => []

/-- The closed strands: the words of the strands that never reach the boundary. -/
def closedWords {n m : ℕ} (T : Tangle n m) (overChoice : Fin n → Bool) (visited : List (Dart n)) :
    List (Dart n) → List TangleStrand
  | [] => []
  | d :: ds =>
    if d ∈ visited then closedWords T overChoice visited ds
    else
      match closedOrbit T d (4 * n) d with
      | none => closedWords T overChoice visited ds
      | some orbit =>
        .closed Circle.unoriented (orbit.map (visitAt T overChoice))
          :: closedWords T overChoice (visited ++ orbit ++ orbit.map (opposite)) ds

/-- The code of a tangle: its open strands, its closed strands, and its free circles.

Ports are the source's own rather than canonical in the sense of §6. The closed strands are the
strands that never reach the boundary; at a tangle every crossing is still a crossing, so those
words carry encounters and no marker. -/
def toCode {n m : ℕ} (T : Tangle n m) (overChoice : Fin n → Bool) : TangleCode :=
  openWords T overChoice ++ closedWords T overChoice (arcDarts T) (interiorDarts n)
    ++ freeCircleWords T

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
