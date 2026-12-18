/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Neuna.CombinatorialMaps.Alternating

/-!
# Kauffman — On Knots, Exercise 2.3

## Exercise

> Prove: Any universe is the projection of an alternating
> knot or link.

A universe is a planar 4-valent graph. An alternating
diagram is one in which successive crossings alternate
between overpasses and underpasses along each component.

## Formalization

We represent universes as combinatorial maps (`Map4`),
with planarity expressed through connectivity and Euler
characteristic.

## Geometric proof

Since every vertex of a universe has even degree, its
edges can be partitioned into edge-disjoint simple cycles.

Each cycle is homeomorphic to a circle. By the Jordan
curve theorem, it separates the plane into an interior
and an exterior.

Initially color the entire plane white. For each cycle,
reverse the colors of all faces lying in its interior.

Since every edge belongs to exactly one cycle, the two
faces adjacent to any edge receive opposite colors.
Thus the universe admits a checkerboard coloring.

At each crossing, assign the overpass and underpass
consistently with the checkerboard coloring. Along each
component, successive crossings then alternate between
over and under.

## Formal proof

The current state of Mathlib makes the geometric proof
above difficult to formalize.  We take an alternative
approach that isn't exactly a walk in the park, but is
doable.

Rather than invoking the Jordan curve theorem, we work
with the cellular chain complex of the combinatorial map,
with coefficients in the field of two elements.

1. Since every vertex has even degree, the sum of all
   edges is a 1-cycle.
2. With k graph components, Euler characteristic 2k and the
   incidence rank bounds imply that first homology vanishes.
3. Consequently, the sum of all edges is the boundary
   of some collection of faces.
4. Coloring those faces black and the remaining faces
   white gives a checkerboard coloring.
5. The checkerboard coloring induces an alternating
   crossing assignment.

This approach avoids constructing a geometric realization
of the combinatorial map or invoking the Jordan curve
theorem.

## References

* [Kauffman1987], Chapter II, Exercise 2.3, pp. 12–13.
-/

public section

namespace Examples.KauffmanExercise23

open Neuna.CombinatorialMaps

/-- Every planar universe admits an alternating crossing
assignment. [Kauffman1987, Exercise 2.3]. -/
theorem alternating_assignment_exists
    (M : Map4 n) (hp : IsPlanar M) :
    ∃ a : CrossingAssignment n, IsAlternating M a :=
  Neuna.CombinatorialMaps.alternating_assignment_exists M hp

/-- On a connected nonempty universe, the alternating assignment is unique
up to globally exchanging over and under. -/
theorem alternating_assignment_exists_unique
    (M : Map4 n) (hp : IsPlanar M) (hn : 0 < n) (hc : Connected M) :
    ∃ a : CrossingAssignment n, IsAlternating M a ∧
      ∀ b, IsAlternating M b →
        ∃ c : ZMod 2, ∀ d, b.label d = a.label d + c :=
  Neuna.CombinatorialMaps.alternating_assignment_exists_unique M hp hn hc

end Examples.KauffmanExercise23
