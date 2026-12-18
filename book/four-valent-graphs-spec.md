# Chapter I proposal — Useful Properties of Four-Valent Graphs

**Status** Proposed editorial change. Scope is the book. No Lean changes are required.

## Decision and placement

Add a short synthesis section after “The Edge Involution” and immediately before “From Graphs to Combinatorial Maps”. Create `chapters/foundations/four-valent-graphs.tex` and insert its input in `chapters/foundations.tex`. Use the heading above and label `sec:four-valent-graphs`. Update the chapter introduction to mention the synthesis.

A reader at this point knows degrees, Eulerian circuits, orientations and darts. The section should answer one question in about three pages. **What can we infer from four ends at each vertex before we choose a cyclic order?** Preserve the current final section as the transition to Chapter II. Keep its port diagram, Lean listing and closing remark there.

## Editorial rule

Teach each general result where its proof belongs. Collect the named four-valent consequences here, each with a short derivation or reference. Keep the first encounter with the trefoil in each earlier topic. Readers should be able to work those examples without looking ahead. Use labels throughout because the numbering will change.

## Section sequence

### 1. Count ends, then edges

Let $G$ be a finite multigraph on $n$ vertices. Allow parallel edges, loops and disconnected graphs. A loop has two ends at its vertex. For a directed graph take total degree, so a directed loop contributes one to each of indegree and outdegree. Four-valent means total degree four throughout. A simple graph is covered as a special case. No embedding is assumed.

Give the two short counting corollaries together. Counting incidences by vertex and by edge gives
\[
  4n=\sum_v\deg(v)=2|E|,\qquad |E|=2n,\qquad |D|=4n.
\]
Cite the general regular edge count and dart count. The formulas include the empty graph. Recall the trefoil’s $3,6,12$ counts in one sentence.

### 2. Count the ends on one side of a cut

Define $E(S)$ as the edges with both ends in $S\subseteq V$ and $\delta_G(S)$ as those with exactly one end in $S$. Distinguish this notation from minimum degree $\delta(G)$. Count edge identities, so parallel edges contribute separately. Internal loops count once in $E(S)$ and never cross. For a directed graph first forget the arrows.

Prove a local version of handshaking by sorting incidences at vertices of $S$:
\[
  4|S|=\sum_{v\in S}\deg(v)=2|E(S)|+|\delta_G(S)|.
\]
The two terms on the right count internal ends and crossing ends. Taking $S=V$ recovers the opening count. Every cut has even size, including cuts of size zero. Point out that the parity argument needs only even degrees.

Define a bridge as an edge whose deletion, retaining all vertices, increases the component count. If $e$ were a bridge, take $S$ to be the vertex set of one newly separated piece of its original component. Then $\delta_G(S)=\{e\}$, a contradiction. This proof works for disconnected graphs. A nontrivial cut in a connected graph therefore has at least two edges. Four-valence does not raise that bound to four.

**One new figure.** Draw two vertices joined by two distinct parallel edges, with one loop at each vertex. Shade one vertex and its loop. Mark both edges crossing the boundary. Label the count $4=2\cdot1+2$. Ask what happens on deleting one joining edge, then both. This example makes the bound sharp and tests the loop convention. A trefoil singleton cut has size four, so the trefoil alone would conceal the sharp case.

### 3. Traverse and orient

* For a connected four-valent graph, apply Euler’s theorem to obtain an Eulerian circuit. Connected already requires a nonempty vertex set in this chapter. For a disconnected graph apply the theorem separately to each component. The empty graph contributes no circuits.
* Any undirected four-valent graph admits a balanced orientation. Cite the even-degree orientation theorem. Give the construction in one sentence by directing a circuit in each component. Every visit pairs an arrival with a departure, hence two edges enter and two leave at each vertex, counting a loop once each way.
* For directions already assigned, four-valence alone does not imply balance. Under weak connectivity a directed Eulerian circuit exists exactly when each vertex has two arrivals and two departures. Cite directed Euler’s theorem. In the figure, orient both joining edges the same way to get degrees $1$ in and $3$ out at one vertex. Reverse one joining edge to restore balance.
* In the balanced case sum outdegree minus indegree over $S$. Internal contributions cancel, leaving $|\delta^+(S)|=|\delta^-(S)|$. Define these as the outgoing and incoming edges across the cut. The total is even. Each direction can have odd count, as the two-edge cut shows.

### 4. Return to the strand question

Close with the trefoil figure already introduced in the Eulerian section. At vertex $0$ an arrival along $z_1$ can continue along $z_2$ on the displayed Eulerian circuit. The displayed strand continues along $x_2$. Ask which graph datum could distinguish those choices. A balanced orientation also allows both incoming ends to be opposite. Following a strand requires one incoming and one outgoing end in each opposite pair. Leave the definition of rotation and the formal strand permutation to the following development.

## Source changes and reference ownership

All paths below are relative to the book. The first five rows refer to `chapters/foundations/`.

| Source | Action |
| --- | --- |
| handshaking-lemma.tex | Move `cor:four-regular-edge-count` with its label. Keep `cor:regular-edge-count` and the early trefoil example. In `figures/foundations/trefoil.tex` use $2|E|=3\cdot4$ from general handshaking so the example stays self-contained. |
| darts.tex | Move `cor:four-regular-dart-count` with its label. Retain the general $kn$ corollary and dart definitions. |
| balanced-directed-multigraphs.tex | Move `cor:balanced-four-regular` with its label. Keep the general balance discussion and the warning about crossing compatibility. |
| eulerian-graphs.tex | Move `cor:four-regular-eulerian` with its label. Fold the unlabelled nonempty four-regular cycle corollary into the synthesis as a consequence of cycle decomposition. Retain the general even-regular theorem, directed Euler theorem, balanced orientation proof, cycle examples and strand-splitting picture. Retain the two-regular results used to explain strands. |
| connectivity.tex | Keep the current component definition. Define cuts and bridges at first use in the new section and index both terms. |
| chapters/combinatorial-maps/planarity.tex | Move `prop:four-valent-no-bridges` to Chapter I and state it for graphs. Keep the label and replace the original proof with a reference applied to the underlying graph. Retain the plane bridge/dual loop theorem and the planar dual looplessness corollary here. Cite the new count results where the four-valent genus calculation begins. |
| chapters/knot-universe/knot-universes.tex | Use the count corollaries for the first two identities in `prop:universe-incidence-counts`. Keep the planar face count separate. The existing `cor:universe-no-bridges` can cite the relocated proposition directly. |

Suggested new labels are `def:edge-cut`, `prop:four-valent-cut-parity`, `def:graph-bridge`, `cor:four-valent-balanced-orientation`, `cor:balanced-cut-flow` and `fig:four-valent-two-edge-cut`. Preserve the general orientation result `cor:balanced-orientation-exists` in its current location.

## Acceptance checks

1. Read the early trefoil examples in sequence. None requires a result first proved in the new section. The chapter still ends by motivating cyclic order.
2. Test the claims on the empty graph, a vertex with two loops, the two-edge cut picture with both orientations, the trefoil, and two disjoint trefoils. Check that the last example gives two component circuits and no single Eulerian circuit. Make no claim of planarity, a prescribed orientation or a single strand from valence alone.
3. Build the full book from the book directory with `latexmk -g -lualatex -interaction=nonstopmode -halt-on-error main.tex`. Check for duplicate labels, unresolved references and new layout warnings. Verify Chapter II’s dual-loop argument and Chapter III’s universe results link to the relocated statements.
4. Inspect the new cut figure at reading size and in grayscale. Check the contents, list of figures, index entries and chapter transition. If building the isolated Chapter I preview, check external chapter references separately against the full build.
