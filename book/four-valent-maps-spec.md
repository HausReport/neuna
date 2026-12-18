# Chapter II proposal — Four-Valent Maps

**Status** Proposed reorganization of the book. No Lean changes.

## Recommendation

Keep the trefoil, the one-vertex maps and the four-port diagrams in the places where readers first use them. Reorganize the end of Chapter II around three questions.

| Proposed section | Reader’s question |
| --- | --- |
| II.10 Planarity | Can this map be drawn in the plane with its given rotations? |
| II.11 Checkerboard Coloring | Can we give the two sides of every edge different colors? |
| II.12 Four-Valent Maps | What does degree four let us infer from the wiring alone? |

The current Planarity section has eighteen subsections. The general computational test comes six subsections after the last general edge bound. The four-valent face count, deficit and coloring results are separated from one another, although Chapter III uses them together. Make the closing section a place to compute with a map and find those results. Avoid a second survey of Chapter II.

## Source layout and moves

In the chapter driver, follow the existing planarity input with two new inputs for checkerboard-coloring.tex and four-valent-maps.tex in chapters/combinatorial-maps/. Use the existing section label sec:map-planarity and the new labels sec:map-checkerboard and sec:four-valent-maps. Preserve all existing statement, exercise, figure and subsection labels. The numbers below describe the present manuscript only.

### II.10 Planarity

* Keep II.10.1–9, including duality, binary cycle spaces and general edge bounds. The binary machinery supplies the later algebraic coloring proof. Retain the existing optional reading route around it.
* Bring II.10.16, “A Computational Planarity Test”, directly after the edge bounds. Retain the algorithm, the indexed-array assumptions and the linear-time proof here. End with the general criterion $\chi=2\kappa$.
* Transfer only the closing paragraph about fixed four-port rotation and supplying a single involution to the opening of II.12. Explain there that the port labels already encode the rotation.
* Fix the closing transition in face-degrees.tex. It currently promises a section on duality. Point to the planarity section and its duality subsection, where the construction actually appears.

### II.11 Checkerboard Coloring

* Move II.10.13–15 together. Start with the geometric argument for plane maps of even degree and the count of colorings. Keep the binary proof and positive-genus obstruction as optional subsections. Keep the one-vertex torus example and the trefoil comparison figure beside the obstruction.
* Retain the general theorem thm:face-bicoloring-count here. Move the two corollaries cor:genus-zero-four-valent-colorability and cor:genus-zero-four-valent-coloring-count, including the proof, to II.12. They follow from the elementary argument, so readers can use them before learning homology.
* Place ex:planarity-checkerboard-linear-system here with its full prompt. It concerns the general boundary matrix. Keep the color-class degree exercise intact in II.12 because its final question applies the four-valent edge count.
* Close with a reminder that positive genus permits a coloring obstruction. A particular positive-genus map may still be colorable.

### II.12 Four-Valent Maps

Use the existing proofs as the body of this section. Add only a short opening calculation, a worked comparison and transitions. Aim for no more than one extra page overall.

1. **From wiring to genus.** Adapt II.10.10 and retain subsec:planarity-four-valent-maps. Start with Chapter I’s two counts and the fixed-rotation representation of II.6. For $n$ vertices write $F$ for the number of face cycles, $\kappa$ for graph components and $g$ for the sum of their genera. Count cycles of $\phi=\sigma\circ\alpha$ and find components using both permutations. Derive
   \[
      |D|=4n,\quad |E|=2n,\quad \chi=F-n,\quad
      F=n+2\kappa-2g.
   \]
   Retain the genus formula, parity, planarity criterion and connected specialization. Keep the trefoil computation. Mention the empty map explicitly. Use $F=n+2$ only for connected planar maps.
2. **Small faces.** Preserve II.10.11 and its componentwise result. Use the average face degree to explain why a nonempty planar four-valent map must have a face of degree at most three. Cite the earlier face handshaking result. Keep this short proof before the stronger deficit bound.
3. **The face deficit.** Preserve II.10.12, its distribution identity, bounds and examples. Distinguish the general formula $\sum_f(4-\deg f)=8(\kappa-g)$ from the connected planar value $8$. Add the trefoil check below. Retain the octahedron and one-vertex examples because they test different hypotheses.
4. **Dual edges and face colors.** Group cor:planar-four-valent-dual-loopless from II.10.10 with the two relocated coloring corollaries. Cite Chapter I’s no-bridges proposition for the first result and the even-degree coloring theorem for the others. Explicitly distinguish a loopless dual from a bipartite dual. Looplessness alone does not prove colorability. The $2^\kappa$ count refers to named colors on combinatorial faces, independently per graph component.
5. **Exercises.** Retain subsec:planarity-exercises. Keep the six exercises from ex:planarity-face-count-bounds through ex:planarity-monogon-bigon-free, with their hints, followed by ex:planarity-face-color-class-degree. Leave ex:four-valent-average-face-degree in II.9 as preparation for the small-face proof. Link back to it when using the average.
6. **From Planar Maps to Knot Universes.** Retain subsec:planar-maps-to-universes as the last subsection. Replace its catalogue of chapter topics with the two choices after an edge crossing. Turning once traces a face, $\phi=\sigma\circ\alpha$. Turning twice follows a strand, $\psi=\sigma^2\circ\alpha$. Preserve the trefoil strand picture and both directed walks. Leave the general reversal-pair argument and definition of strand components to Chapter III.

## Worked comparison

Use the existing trefoil pictures. Ask readers to predict what changes if they take two disjoint copies. Count face cycles componentwise, including one exterior cycle per copy.

| Map | $n$ | $\kappa$ | $F$ | $g$ | Total deficit | Face bicolorings |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Trefoil shadow | 3 | 1 | 5 | 0 | 8 | 2 |
| Two disjoint trefoil shadows | 6 | 2 | 10 | 0 | 16 | 4 |
| Opposite-pair one-vertex map $M_O$ | 1 | 1 | 1 | 1 | 0 | 0 |

For one trefoil, three bigons and two triangles give $3(4-2)+2(4-3)=8$. For two copies the plane drawing has nine complementary regions but ten face cycles. For $M_O$ the single face meets itself across an edge. This explains the zero in the last column independently of the genus calculation. Place the table after the coloring corollaries, where every column has been justified.

## Keep the earlier teaching examples

Leave the port convention, the Map4 listing, chord diagrams, face-tracing panels and local face-degree identities in II.6–9. Readers need concrete permutations before they can use an abstract genus formula. Keep the trefoil in the opening section. Update the reading guide in why-maps.tex so a first pass follows the computational test, geometric coloring argument and II.12. Point readers interested in the obstruction to the algebraic subsections of II.11.

## Acceptance checks

* Compare old and new label inventories. Each existing label should occur exactly once. Use symbolic references and update prose such as “this section” after moving blocks.
* Check the eight existing exercises at the end of Planarity are accounted for, one in II.11 and seven in II.12. Keep hints with their prompts.
* Confirm that Chapter III still links to thm:four-valent-planarity-criterion, thm:four-valent-face-deficit and cor:planar-four-valent-three-small-faces. Check the Chapter I no-bridges reference and the distinction between graph components and strands.
* Verify the comparison table, the empty map and the one-vertex adjacent-pair map. The empty map has zero faces and one empty coloring. The adjacent-pair map has three faces, genus zero and two colorings.
* Build the full book with latexmk using LuaLaTeX, nonstop mode and halt-on-error. Inspect the contents, reading guide, comparison table, figure placement and final transition in the rendered PDF. Check for unresolved references, duplicate labels and new overflow warnings. If producing a Chapter II preview, check references to Chapter I against the full book.
