# GeneralizedTwistedDrawings: Plane Hamiltonian Subdrawings in Generalized Twisted Drawings

Pure-kernel Lean 4 formalization (`v4.35.0`, Mathlib `v4.35.0`, targeted imports) proving that Conjecture 1 of Helena Bergold, Stefan Felsner, Meghana M. Reddy, and Manfred Scheucher (*Using SAT to study plane Hamiltonian substructures in simple drawings*, [arXiv:2305.09432v1](https://arxiv.org/abs/2305.09432)) holds for all generalized twisted drawings of `K_n` (`n ≥ 3`), and resolving Open Problem 2 of Oswin Aichholzer, Alfredo García, Javier Tejel, Birgit Vogtenhuber, and Alexandra Weinberger (*Twisted Ways to Find Plane Structures in Simple Drawings of Complete Graphs*, [arXiv:2203.06143v1](https://arxiv.org/abs/2203.06143); *Discrete Comput. Geom.* 2024, `doi:10.1007/s00454-023-00610-0`) for all even `n ≥ 4`.

Companion page: https://mathdiscoveries.org/results/arxiv-2305-09432-using-sat-to-study-plane-hamilt-prove

> **Status & AI Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` will take place in the Palomar submission pipeline after submission.

## Scope

For every `n ≥ 3` and every generalized twisted drawing `D` of `K_n` (in its polar ray-monotone plane representation around the origin with poles `O` and `Z`), this package proves unconditionally that:

1. The largest possible number of edges in a plane subdrawing of `D` is `2n - 3` (upper bound and attainment).
2. For either pole `P ∈ {O, Z}`, at least one vertex is incident with the cell of `P`; every vertex `v` incident with the cell of `P` has either `1` or `2` uncrossed incident edges; and for every choice of an uncrossed edge `vw` at `v`, there exists a `2n - 3`-edge plane subdrawing `E` whose abstract graph is a triangulation of a convex `n`-gon (containing a plane Hamiltonian cycle `cyc`) with `deg_E(v) = 2`, `vw` and `vx` on `cyc`, and `vwx` forming a triangular face of `E` containing `P`.
3. For `n ∈ {5, 6}`, every locally-`T_5` simple crossing system on `Fin n` admits a `2n - 3`-edge crossing-free Hamiltonian subdrawing (unconditional via exhaustive verification of all `132` normalized six-vertex crossing tables).
4. For general `n ≥ 5`, every locally-`T_5` simple crossing system admits a `2n - 3`-edge crossing-free Hamiltonian subdrawing, parameterized for `n ≥ 7` solely by weak-isomorphic realizability (`CrossingsIso D.crossSystem C`) as a generalized twisted drawing (supplied for simple drawings by Theorem 1 of Aichholzer et al., [arXiv:2508.16178v1](https://arxiv.org/abs/2508.16178), together with the equivalence of matching crossings and equal or inverse rotation systems).

Conjecture 1 of Bergold et al. (`arXiv:2305.09432v1`) for unrestricted simple drawings of `K_n` remains open and is outside the scope of this formalization.

Lean proves 10 of the 13 claims in full, including 3 of 5 main claims. One more main claim, the five-vertex corollary (`C3b`), is proved given, for `n ≥ 7`, a generalized twisted drawing with the same crossing pairs, which Aichholzer et al. (arXiv:2508.16178v1, published in GD 2025) supply for simple drawings. The two remaining entries concern the transfer from five-set crossings to actual rotations and the unconditional corollary for simple drawings. The 11 comparisons include the conditional version of that corollary.

## Compared Theorems (`Challenge.lean` vs. `Solution.lean`)

All 11 compared theorems (4 core + 7 auxiliary) are proved in `Solution.lean` and the `GeneralizedTwistedDrawings` library with zero `sorry` outside `Challenge.lean` stubs (which intentionally hold 11 Palomar Comparator `sorry` placeholders), zero `native_decide`, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only across all 118 explicitly listed `#print axioms` queries in `GeneralizedTwistedDrawings/Verify.lean`. Ten of the eleven compared theorems have zero external hypotheses; only `five_vertex_corollary` (`C3b`) takes the realization hypothesis `hReal` for `n ≥ 7`:

| Claim | Declaration | Role | Summary |
|---|---|---|---|
| **C1** | `GeneralizedTwistedDrawings.generalized_twisted_pole_triangulation` | core | Strengthened pole-vertex uncrossed-edge (`1` or `2` uncrossed edges) and `2n - 3`-edge plane Hamiltonian polygon-triangulation theorem with prescribed degree-2 pole vertex `v`, uncrossed edge `vw` on the cycle, and pole triangular face `vwx` (`n ≥ 3`, unconditional). |
| **C2** | `GeneralizedTwistedDrawings.generalized_twisted_max_plane_edges` | core | Exact maximum size `|E| ≤ 2n - 3` for every plane subdrawing of `D` and attainment by a `2n - 3`-edge plane polygon triangulation (`n ≥ 3`, unconditional). |
| **C3a** | `GeneralizedTwistedDrawings.five_vertex_corollary_five_and_six` | core | Every locally-`T_5` crossing system on `n ∈ {5, 6}` vertices admits a `2n - 3`-edge crossing-free Hamiltonian subdrawing (unconditional). |
| **C3b** | `GeneralizedTwistedDrawings.five_vertex_corollary` | core | Five-vertex corollary (`n ≥ 5`): unconditional for `n ∈ {5, 6}` and parameterized for `n ≥ 7` by the realization hypothesis `hReal` (supplied for simple drawings by `arXiv:2508.16178v1`, Theorem 1 and the rotation equivalence on p. 2). |
| **A1** | `GeneralizedTwistedDrawings.t5_rotations_unique_and_cut_rows` | auxiliary | Classification of the two constant sign assignments and exact enumeration of all `12` surviving cut rows and their crossing identities (unconditional). |
| **A2** | `GeneralizedTwistedDrawings.polar_gt_structure` | auxiliary | Geometric structure of polar generalized twisted drawings (`n ≥ 3`): pole-cell vertex incidence, pole separation by every triangle, unique 4-vertex crossing, and local `T_5` property (unconditional). |
| **A3** | `GeneralizedTwistedDrawings.pole_vertex_uncrossed_edges_combinatorial` | auxiliary | Acyclicity of the cut digraph at a valid neighbor cut, sink-to-uncrossed-edge bijection, and `1 ≤ |uncrossedNeighbors C v| ≤ 2` (`n ≥ 3`, unconditional). |
| **A4** | `GeneralizedTwistedDrawings.six_vertex_normalized_tables_witness` | auxiliary | Exact enumeration of all `132` normalized locally-`T_5` six-vertex crossing tables and explicit `9`-edge crossing-free Hamiltonian subdrawing witnesses for each (unconditional). |
| **A1b** | `GeneralizedTwistedDrawings.t5_rotations_canonical` | auxiliary | Canonical lists up to cyclic shifts and simultaneous reversal |
| **A5** | `GeneralizedTwistedDrawings.PolarGTDrawing.polar_cut_is_valid_neighbor_cut` | auxiliary | A valid neighbor cut at each pole-cell vertex |
| **W1** | `GeneralizedTwistedDrawings.ray_drawing_polar_input` | auxiliary | Increasing angular parametrizations, crossing equivalence and access at each pole |

For the five-vertex corollary at orders at least seven, the passage from simple drawings to the realization hypothesis is external. Matching crossings on each five-set give equal or inverse rotations. Theorem 1 gives a generalized twisted realization and the reverse direction of the rotation equivalence gives matching crossings on the whole drawing. See [pp. 2–3](https://arxiv.org/pdf/2508.16178v1#page=2). Geometric witnesses in Lean use a triangle, and the witnesses for C3a, C3b and A3 use the abstract crossing system of `T_5`.

W1 starts in the punctured plane expressed in unit direction and positive radius. The Cartesian change of coordinates is explained in the manuscript. The Lean input requires continuous injective arcs, the two ray conditions, and simplicity with local separation at crossings. It does not assume radial functions or access paths ending at boundary vertices.

## Architecture

- `Challenge.lean`: Self-contained Palomar specification defining all 36 project-local mathematical objects (`cycNext`, `CrossSystem`, `IsTwisted4On`, `LocallyTwisted5`, `IsSimpleEdgeSet`, `IsPlaneEdgeSet`, `IsHamiltonianCycle`, `IsPolygonTriangulation`, `edgeDegree`, `IsUncrossed`, `uncrossedNeighbors`, `Pole`, `PolarGTDrawing`, `radAt`, `edgesCross`, `crossSystem`, `OnVertex`, `OnEdge`, `OnEdgeSet`, `OnDrawing`, `InPoleRegion`, `IncidentWithPoleCell`, `TriangleSeparatesPoles`, `IsPoleTriangularFace`, `CrossingsIso`, `standardT5Crosses`, `cyclicAfter`, `t5RimOrder`, `IsConsistentT5Rotation`, `IsT5SurvivingCut`, `IsValidNeighborCut`, `cutDigraphEdge`, `IsNormalizedLocallyTwisted6`, RayDrawing, RayDrawing.crosses, RayDrawing.boundary) and the 11 theorem stubs (`C1`, `C2`, `C3a`, `C3b`, `A1`, `A1b`, `A2`, `A3`, `A4`, `A5`, `W1`).
- `Solution.lean`: Thin entry point re-exporting `GeneralizedTwistedDrawings`.
- `GeneralizedTwistedDrawings/Defs.lean`: Core definitions matching `Challenge.lean` identically.
- `GeneralizedTwistedDrawings/TwistedFive.lean`: Pure-kernel verification of `T_5` rotation uniqueness and all `12` surviving cut rows (**A1**, **A1b**).
- `GeneralizedTwistedDrawings/UncrossedEdge.lean`: Cut-digraph acyclicity, sink bijection, and `1` or `2` uncrossed edges at a cut vertex (**A3**).
- `GeneralizedTwistedDrawings/PolarGeometry.lean`: Continuous polar topology, 1D-IVT pole separation, unique 4-vertex crossings, radial inversion symmetry, and local `T_5` structure (**A2**).
- `GeneralizedTwistedDrawings/PolarCut.lean`: Continuous crossing parity (`edgeSetAboveParity`), cut-sector geometry at a pole-cell vertex, and construction of a valid neighbor cut for every pole-cell vertex.
- `GeneralizedTwistedDrawings/Induction.lean`: Vertex-deletion induction, corridor accessibility from the pole, pole triangular face update, and proof of **C1**.
- `GeneralizedTwistedDrawings/EulerBound.lean`: Finite slab-gap dual graph (`Gap E`), combinatorial Euler inequality, Eulerian face-boundary parity (`≤ 2` faces of side-degree `3`), and proof of **C2**.
- `GeneralizedTwistedDrawings/FiveVertex.lean`: Exhaustive pure-kernel enumeration of all `132` normalized six-vertex locally-`T_5` tables and explicit `9`-edge witnesses (**A4** and **C3a**).
- `GeneralizedTwistedDrawings/Main.lean`: Assembly of **C3b** (`five_vertex_corollary`).
- RayInput.lean through RayProof.lean give the direction and radius representation, conversion and path equivalences.
- `GeneralizedTwistedDrawings/Sanity.lean`: Concrete witnesses (`emptyCS`, `t5CS`, `linearPolarGT3`), canonical `∃ binders, True` hypothesis-satisfiability witnesses for all 8 quantified compared theorems, and affirmative + negative tests covering all 36 definitions.
- `GeneralizedTwistedDrawings/Verify.lean`: Explicit `#check` and `#print axioms` audit covering all 118 explicitly listed public theorems in the `GeneralizedTwistedDrawings` library.

## Prior Work

- Helena Bergold, Stefan Felsner, Meghana M. Reddy, and Manfred Scheucher, *Using SAT to study plane Hamiltonian substructures in simple drawings*, [arXiv:2305.09432v1](https://arxiv.org/abs/2305.09432) (2023). Originating paper posing Conjecture 1 (plane Hamiltonian subdrawing on `2n - 3` edges in every simple drawing of `K_n`).
- Oswin Aichholzer, Alfredo García, Javier Tejel, Birgit Vogtenhuber, and Alexandra Weinberger, *Twisted Ways to Find Plane Structures in Simple Drawings of Complete Graphs*, [arXiv:2203.06143v1](https://arxiv.org/abs/2203.06143); *Discrete Comput. Geom.* 71 (2024), 40–66, `doi:10.1007/s00454-023-00610-0`. Introduces generalized twisted drawings, proves plane Hamiltonian paths for all `n` and plane Hamiltonian cycles for odd `n`, and states the cycle question as Conjecture 19 in the preprint and Open Problem 2 in the journal.
- Oswin Aichholzer, Alfredo García, Javier Tejel, Birgit Vogtenhuber, and Alexandra Weinberger, *Characterizing and Recognizing Twistedness*, [arXiv:2508.16178v1](https://arxiv.org/abs/2508.16178); GD 2025, *LIPIcs* 357, 25:1–25:17, `doi:10.4230/LIPIcs.GD.2025.25`. Combinatorial 5-tuple characterization of generalized twisted rotation systems for `n ≥ 7` (Theorem 1 together with the rotation equivalence supplies, for simple drawings, the realization hypothesis `hReal` in the `n ≥ 7` branch of `five_vertex_corollary`).
- Alfredo García, Javier Tejel, Birgit Vogtenhuber, and Alexandra Weinberger, *Empty Triangles in Generalized Twisted Drawings of `K_n`*, [arXiv:2208.05819v1](https://arxiv.org/abs/2208.05819) (2022). Structural properties of generalized twisted drawings (Lemma 1; reproved directly from polar axioms in `PolarGeometry.lean`).
- Oswin Aichholzer, Joachim Orthaber, and Birgit Vogtenhuber, *Towards Crossing-Free Hamiltonian Cycles in Simple Drawings of Complete Graphs*, [arXiv:2303.15610v2](https://arxiv.org/abs/2303.15610); *Computing in Geometry and Topology* 3(2) (2024), `doi:10.57717/cgt.v3i2.47`. Restricted simple drawing classes and the twisted-drawing nesting convention (Section 2).
- Helena Bergold, Stefan Felsner, Meghana M. Reddy, Joachim Orthaber, and Manfred Scheucher, *Plane Hamiltonian Cycles in Convex Drawings*, [arXiv:2403.12898v2](https://arxiv.org/abs/2403.12898); *Discrete Comput. Geom.* 76 (2026), 670–697, `doi:10.1007/s00454-025-00752-3`. Proves the `2n − 3`-edge statement for convex drawings (abstract and introduction read in arXiv v2).
- Oswin Aichholzer, Joachim Orthaber, and Birgit Vogtenhuber, *Separable Drawings: Extendability and Crossing-Free Hamiltonian Cycles*, [arXiv:2410.09922v2](https://arxiv.org/abs/2410.09922); *J. Graph Algorithms Appl.* 29(3) (2026), 79–109, `doi:10.7155/jgaa.v29i3.3004`. Theorem 10 proves the `2n − 3`-edge statement for separable drawings. The twisted drawing of `K_5` is not separable (both statements read in the published version).
- Helena Bergold and Manfred Scheucher, *Investigating Simple Drawings of `K_n` using SAT*, [arXiv:2504.02650v1](https://arxiv.org/abs/2504.02650) (2025). In [Section 5.1, pp. 8–9](https://arxiv.org/pdf/2504.02650v1#page=8), Theorem 5.2 verifies the existence of a plane Hamiltonian cycle in generalized twisted drawings through `n = 13`. Theorem 5.6 verifies the stronger statement with `2n − 3` edges for all simple drawings through `n = 9`. We checked both theorem statements and their descriptions of the SAT computations.
- Elsa Omaña-Pulido and Eduardo Rivera-Campo, *A Note on Maximal Plane Subgraphs of the Complete Twisted Graph Containing Perfect Matchings*, [arXiv:2507.02711v2](https://arxiv.org/abs/2507.02711); *Boletín de la Sociedad Matemática Mexicana* 32(2) (2026), article 84, `doi:10.1007/s40590-026-00916-y`. Lemma 2 of the preprint describes all maximal plane subgraphs of the twisted drawing `T_n`. Each of them therefore has `2n − 3` edges, so for `T_n` itself the count is not new.
- Alexandra Weinberger and Ji Zeng, *What Induces Plane Structures in Complete Graph Drawings?*, [arXiv:2603.05208v1](https://arxiv.org/abs/2603.05208) (2026). States Rafla's cycle statement as a conjecture in March 2026. Its theorems concern plane structures under weaker crossing rules.

## Build and Verification

```bash
lake build GeneralizedTwistedDrawings Challenge Solution
lake build GeneralizedTwistedDrawings.Sanity GeneralizedTwistedDrawings.Verify
```

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
