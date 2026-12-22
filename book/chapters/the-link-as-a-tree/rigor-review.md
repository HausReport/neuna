# The Link as a Tree: rigor and consistency review

## Mathematical changes

Decorated traces are the primary objects. Original darts, edge involution,
port/vertex associations, orientations, marked smoothing joints, and original
circle identities persist. Geometric traces and reduced graphs are explicit
forgetful representations. A complete collision-bearing component is an
orientable circle with incompatible inherited arrows.

A consolidated notation table distinguishes original and reduced edges,
graph/strand/reduced-graph components, original/all crossing-free circles,
faces, and collisions. Collision annotations record counts rather than full
decorations. Conditional reconstruction restores original opposite pairings;
it does not recover discarded crossing assignments or spatial links.

The depthwise binomial theorem allows adaptive selection and recovers the leaf
law. Boundary cases include the zero-crossing root/leaf, disconnected objects,
and nested versus unnested original circles. Existing loops and parallel
edges are retained, as are isolated Tait vertices.

The ordinary-dual section is now included in the chapter. Its projection,
auxiliary vertices, empty case, and disconnected limitations are explicit.
The smoothing compatibility proof now checks endpoint consistency along each
paired incidence and transitively through coalesced edge classes. Its conclusion
is an isomorphism preserving remaining crossing incidences, not equality of
collision-decorated traces or full plane embeddings.

## Corrected or qualified statements

| Statement | Correction or qualification | Reason |
| --- | --- | --- |
| Commuting primal smoothings | Literal combinatorial equality relative to the same original data; geometric realizations up to planar isotopy | Small-arc choices are not literal geometric equality |
| Reconstruction | Restore opposite pairings using retained original data; crossing/embedding recovery conditional | Universe data and diagram data differ |
| Collision-free versus orientable | Every complete circle is orientable; inherited arrows need not orient it | Collisions obstruct the assignment, not topological orientability |
| Collision distribution | Added binomial(k,j) nodes at depth k with 2j collisions | Pascal recurrence works with adaptive selection |
| Tree order independence | Fixed complete states are order independent; intermediate decorated trees need not be | Adaptive rules can select different vertices |
| R1 factorization | Identity of state statistics; outcomes retain their collision decorations | O[2] is not the collision-free decorated unknot |
| Original circles | Count q0 separately from all current circles q | Permutation cycles omit original circles only |
| Ordinary dual counts | Use geometric faces and auxiliary vertices on all free circles | Separate component dart orbits do not encode nesting |
| Dual smoothing compatibility | Added endpoint consistency argument; retain crossing incidences | Counts alone cannot establish graph isomorphism |
| Ordinary-dual noninjectivity | Establish path shape from lobe/exterior incidences | Connected multigraph counts alone are insufficient |
| Tait graph assertions | Concern explicitly abstract/embedded projections; retain isolated face vertices | Neither a single nor a paired abstract graph recovers all decorations |

## Regression checks

Independent enumeration of original edge and local pairing involutions on
closed coherently oriented two-strand braids gave:

| Example | Incompatible crossings: component collision multisets (multiplicity) |
| --- | --- |
| One R1 curl | 0: {0,0} (1); 1: {2} (1) |
| Standard Hopf | 0: {0,0} (1); 1: {2} (2); 2: {2,2} (1) |
| Standard trefoil | 0: {0,0} (1); 1: {2} (3); 2: {2,2} (3); 3: {2,2,2} (1) |

For n independent local R1 curls on one oriented unknot, the proof records
O[2m]O[0]^(n-m), c=n+1-m, and o=2m. This gives x(x+y)^n and
c+o/2=n+1. These formulas are restricted to the independent-curl family.
Zero-crossing one/two-circle examples have P=x/x^2. Nested and unnested pairs
agree in these counts and remain distinct in retained plane placement.

## Unresolved questions and boundaries

- No collision cancellation or transport equivalence is defined. Any such
  quotient needs a separate definition and proof of compatibility.
- The current reconstruction statement is relative to retained original data;
  characterize what can be recovered after particular labels are forgotten.
- Determine which component collision multisets are realized in general.
- The ordinary dual compatibility theorem here concerns abstract multigraphs
  with crossing incidences. Full embedded compatibility requires a richer
  embedding contract, especially for disconnected primal graphs.
- R2/R3 invariance, discriminating power, and sign-sensitive specializations
  remain research questions. No new invariance arguments were introduced.
- None of this review constitutes a new Lean formalization or a claim of
  kernel verification of the manuscript proofs.

## Validation

The chapter preview compiles with LuaLaTeX. Local references are checked after
repeat compilation; references to other chapters and bibliography require the
full book context. Full-book compilation is checked separately below when run.

Validation completed: repeated full-book LuaLaTeX compilation produced 270 pages
with no undefined-reference or multiply-defined-label warnings in the final
engine log. The 39-page chapter preview has no overfull-box warnings in its
final run. No bibliography or index regeneration was requested for this review.

## Further consequences: tree duals and first Seifert step

Added the simplification f*=v-c_red+1, the characterization of tree duals,
and its complete-trace corollary, including the empty trace. Rooting at the
exterior face records circle containment; labeled containment also retains
circle-to-dual-edge associations. This representation forgets collisions.

Added the first-step merge theorem using componentwise collision parity,
the sharpened positive-distance bound, the revised permitted-count table,
and [y]P=n*x^(c(Seifert)-1) for n>0. The n=0 coefficient is stated separately
as zero. These results preserve the distinction between complete-state
changes and smoothing a partial trace: the first-step theorem changes an
already complete state's local pairing rather than smoothing a remaining
crossing. The bound is necessary, not a claim that every permitted count
is realized by each universe.

## Fixed-collision support and checkerboard independence

Added checkerboard independence of N_U and P_U via the identity on actual
local pairing assignments, and removed it from the unresolved topic list.
The reconstruction theorem now explicitly retains epsilon in its hypotheses.

Extended the three-Seifert-circle table through distance ten, with k<=n
stated explicitly. The upper bound remains k+1 for positive k; the text
explains the first merge and the later positivity/parity lower-bound pattern.

Added the fixed-collision no-gaps theorem: exchange connectivity of k-subsets,
the Hamming bound, and layer parity give support {a_k,a_k+2,...,b_k}.
Singleton layers k=0 and k=n and the empty universe are included. The support
corollary for N_U(k,j) does not assert realization of every universally
permitted count or determine the universe-specific extrema/multiplicities.
The existing dual notation and preview reference conventions are unchanged.
