> **Archived.** These experiments were archived from `Examples/exp/` because they no longer
> elaborate: they name `Neuna.Clean.OrientedDiagram` fields (`freeCircles`, `over`) that the
> library has since removed. The commands below are kept as a record of how the experiment was
> driven; they do not run against the current library. `Tests/` and the library supersede it.

# Dart traces and smoothing experiments

From the Neuna project root, run

```sh
lake build Examples.exp.Experiment   # no longer buildable; kept for the record
lake env lean --run saveme/exp/Experiment.lean
lake env lean --run saveme/exp/Experiment.lean left 2
lake env lean --run saveme/exp/Experiment.lean hopf 1
lake env lean --run saveme/exp/Experiment.lean '[[O7+U7+],[]]' 7
```

The first argument selects right, left, hopf or a signed Gauss code.
The second is a crossing label. The defaults are right and 1.
Use small inputs because the experiment enumerates alternative parents.

## Persistent resolutions

```sh
lake env lean --run saveme/exp/Experiment.lean left trace 2A 1B 3A undo 3B
lake env lean --run saveme/exp/Experiment.lean hopf trace 2B 1A
```

After `trace`, give a crossing label followed by A or B for each step.
Use `undo` to return to the preceding state. Resolving a crossing twice
without undoing its first choice is an error. In the first example the
3A branch ends in two circles. Back up and take 3B to get one.

`ResolutionTrace B` in [Trace.lean](Trace.lean) keeps the original based
diagram B fixed. Each step changes only the pairing of four ports.
For example, `(2.1↝0)` enters crossing 2 at port 1 and leaves at port 0.
Circuit order may run against inherited arrows. Each circuit lists the
zero-based input component slots contributing its edges. Original empty
slots contribute to the counts but have no dart row. Newly free circles
still have rows because their resolved crossings retain their darts.

The theorem `ResolutionTrace.undo_push` proves that popping a fresh choice
restores the previous trace. This relies on retaining B. It does not prove
that two reduced, reoriented Gauss children determine their parent.

## Reading the single-crossing report

* The first dart of each connected piece seeds a black face. Swapping
  colors on a piece leaves the A and B choices unchanged.
* For imported Gauss codes, port 0 is the incoming overpass. Ports increase
  clockwise. A pairs 01 and 23. B pairs 03 and 12. A corner between
  successive ports belongs to the face departing at the second port.
* Dart circuits keep the old edge wiring and change the local passage
  permutation. A parenthesized pair records passage through a splice.
  Original free circles have no darts. The circuit arrows show a chosen
  tracing direction, even when inherited arrows conflict.
* The signed children come from Neuna's Gauss smoother. The dart comparison
  checks cyclic over/under words with labels, allowing reversal and component
  permutation. It does not check signs. The marker descriptions follow
  [Kauffman's discussion](https://homepages.math.uic.edu/~kauffman/FKT.pdf).
  No global marker state or starred regions are selected here.

## Two inverse experiments

The search tries either sign and either first role at the missing crossing.
It cuts two consecutive circles for a split, or tries every seam and insertion
slot for a merge. Both children must match on replay. Results distinguish
normalized codes, retaining labels and component order. Each candidate shows its face count, total genus and planarity.
All candidates are displayed. For either trefoil and any crossing only
one candidate is planar. For either Hopf crossing four of eight are planar.
These are counts of codes, with no quotient by link equivalence.

The direct inverse uses the preserving child (A for positive, B for negative).
The record stores the first erased encounter, the two original component
indices, the merge seam and the rotations needed to undo normalization.
For a split the indices agree and the seam is unused. For a merge only one
rotation is needed. All indices are zero-based. The second erased encounter
is the mate of the first. Recovery checks both children and compares the
normalized parent with the input. No surviving word is stored in the record.

These are executable checks. General correctness, minimality of the record
and recovery modulo diagram isomorphism remain open in this experiment.
