# A plane Hamiltonian polygon graph of maximum size

## Scope and inputs

The target is Conjecture 1 of Bergold, Felsner, Reddy and Scheucher,
[*Using SAT to study plane Hamiltonian substructures in simple drawings*,
v1, pp. 3 and 8](https://arxiv.org/pdf/2305.09432v1#page=8).

> Every simple drawing of \(K_n\) with \(n\ge 3\) contains a plane Hamiltonian subdrawing on \(2n-3\) edges.

We prove this for generalized twisted drawings. The cycle assertion alone
answers [Open Problem 2 of Aichholzer, García, Tejel, Vogtenhuber and
Weinberger](https://pmc.ncbi.nlm.nih.gov/articles/PMC10771619/). Their
Theorem 1.5 gives the odd-order cycle and a path for both parities.
The proof here uses the rotation at a vertex incident with a pole cell.

We work in the representation of target.md. Induced complete subdrawings
inherit the same ray conditions and the same poles. We use two published
facts, restricted to actual generalized twisted drawings.

1. Each pole cell is incident with a vertex. On any four vertices there is
   a crossing, and the poles occupy opposite cells incident with that
   crossing in the four-vertex restriction. See García, Tejel, Vogtenhuber
   and Weinberger, [*Empty Triangles in Generalized Twisted Drawings of*
   \(K_n\), Lemma 1, parts 2–3](https://arxiv.org/pdf/2208.05819#page=4).
   Also, every triangle separates the poles, directly by the three proper
   crossings of its boundary by the common ray, or by part 1 of that lemma.
2. Every five-vertex restriction is the twisted type \(T_5\). See
   Aichholzer et al., [*Characterizing and Recognizing Twistedness*, p. 3,
   paragraph after Theorem 1](https://arxiv.org/pdf/2508.16178#page=3).
   Thus it admits labels \(0,\ldots,4\) for which the crossing on each
   \(a<b<c<d\) is \(ad\) with \(bc\). This nesting convention for the
   twisted drawing is also given in [Aichholzer, Orthaber and Vogtenhuber,
   Section 2, p. 5:8](https://www.cgt-journal.org/index.php/cgt/article/download/47/31/316#page=8).

Here are details of the four-vertex geometry we use. For a crossing of two
independent edges, their union on the sphere is a tree with four leaves.
Cutting along it gives a disk with the leaves in alternating order from the
two edges. The other four edges join consecutive leaves and their interiors
avoid the tree by simplicity. Opposite sides cannot cross, since their ends
do not alternate on the disk boundary and they could cross at most once.
Thus there is exactly one crossing. The four sides form a quadrilateral
with the two crossing diagonals on the same side of it. At each corner
the rotation of its three neighbors is the cyclic quadrilateral order
with that corner omitted, with the same orientation convention at all
four corners. This follows by drawing the four spokes from the crossing
inside the quadrilateral disk. The four small cells at the crossing
are bounded by a side and two half-diagonals.

## 1. Linear order at a pole

Fix either pole \(P\), a vertex \(v\) incident with its cell, and a sector
at \(v\) of this cell. Cut the cyclic order of the other vertices at that
sector. Letters \(a<b<c<d\) in the following argument denote positions in
this linear order, independently of any labels used for \(T_5\).

For \(a<b<c\), exactly one of \(va,vb,vc\) crosses the edge between the
other two neighbors. In the restriction to \(v,a,b,c\), the sector
containing the cut still belongs to the cell of \(P\). It is a small
corner at the crossing by input 1, so one bounding edge of this sector
is a crossing diagonal at \(v\). The bounding edges are \(va,vc\).
Consequently the crossing spoke is \(va\) or \(vc\). Record \(L\) or \(R\),
respectively, as \(s(a,b,c)\).

For four neighbors let the word be
\[
   s(a,b,c)\ s(a,b,d)\ s(a,c,d)\ s(b,c,d).
\]
The following table gives all possibilities allowed by \(T_5\) and the
preceding exclusion of a middle spoke. The first two columns are local
\(T_5\) labels. The last column is the crossing on the four neighbors,
with \(N=ad\mathbin{\times}bc\) and \(S=ab\mathbin{\times}cd\).

| \(v\) | \(abcd\) | word | crossing |
|---|---|---|---|
|0|1234|RRRR|N|
|0|3214|LRRR|S|
|0|4123|LLLR|S|
|0|4321|LLLL|N|
|1|0432|RRRL|S|
|1|2340|RLLL|S|
|3|2104|RLLL|S|
|3|4012|RRRL|S|
|4|0321|LLLR|S|
|4|0123|LLLL|N|
|4|1230|LRRR|S|
|4|3210|RRRR|N|

For completeness, here is a derivation that needs only the crossings.
For each four-set of local labels \(i<j<k<l\), the rim order is
\(i,j,l,k\) up to reversal. A simultaneous list of rotations, in order of
the vertices \(0,1,2,3,4\), is
\[
  1234,\quad 0234,\quad 0341,\quad 0421,\quad 0321.
\]
Indeed restriction to each four-set gives the reversed rim orders after
omitting the center of each rotation. To see uniqueness up to simultaneous
reversal, mark each four-set where the orientation differs from this list.
At each vertex the number of marks on four-sets containing it is even.
In fact any two cyclic orders on four neighbors differ by adjacent swaps,
and each swap reverses precisely the two triples containing the swapped
pair. Each vertex is omitted from just one four-set, so the indicator of
that set being marked equals the parity of the total number of marks.
All indicators are equal. Triple orders determine a cyclic order by
fixing its first element. This proves the claimed uniqueness.

For each listed rotation take its four cyclic shifts and the four shifts
of its reversal. On each triple of the shift, sort the three labels and
\(v\) together, then pair the extremes and pair the middle two. The partner
of \(v\) is the crossing spoke's other endpoint. Discard a shift if that
partner ever occurs in the middle of the triple in the shift. This gives
the table, with no surviving shift at label 2. For example at \(v=1\)
with order \(0432\), the partners are \(3,2,2,4\), giving \(RRRL\).
The Lean theorem `t5_rotations_unique_and_cut_rows` in
[TwistedFive.lean](../GeneralizedTwistedDrawings/TwistedFive.lean)
proves that only the two constant choices of rim orientation are
consistent and that exactly twelve cuts survive.

## 2. An uncrossed edge at every such vertex

The middle two letters in each row agree. Thus for any \(i<j\) with at
least one intervening neighbor, \(f(i,j)=s(i,k,j)\) is independent of
\(i<k<j\). For two choices use the row on the two endpoints and both
choices. The table also gives, for every \(a<b<c<d\),
\[
\begin{aligned}
 f(a,c)=f(b,d)&\ \Longrightarrow\ f(a,d)=f(a,c), \tag{1}\\
 \text{the crossing on }a,b,c,d
   &=\begin{cases}N & f(a,c)=f(b,d),\\ S & f(a,c)\ne f(b,d).\end{cases} \tag{2}
\end{aligned}
\]

Make a directed graph on the neighbors. Join every nonconsecutive pair
\(i<j\) by an arrow \(i\to j\) for \(L\) and \(j\to i\) for \(R\).
The tail is the crossing spoke's endpoint for every intervening choice.
In particular an outgoing arrow witnesses a crossing of that spoke.
Conversely every crossing of a spoke occurs on some triple, and the
exclusion of the middle spoke gives an outgoing arrow at its endpoint.
The sinks correspond exactly to uncrossed edges at \(v\).

We prove acyclicity. A directed triangle would have indices \(a<c<e\)
with \(f(a,c)=f(c,e)=X\) and \(f(a,e)=Y\ne X\). Choose \(a<b<c<d<e\),
possible because the two shorter pairs are joined. Applying (1) to
\(a,b,c,e\) and \(a,c,d,e\) forces \(f(b,e)=f(a,d)=Y\). On \(a,b,c,d\)
it then forces \(f(b,d)=Y\). Now (2) on the five four-sets in lexicographic
order gives \(S,S,N,S,S\), namely
\[
 ab\times cd,\quad ab\times ce,\quad ae\times bd,\quad
 ac\times de,\quad bc\times de.
\]
No edge crosses three others on these five vertices. In \(T_5\) the edge
joining the extreme labels crosses all three edges on the middle labels,
contradicting input 2.

A shortest directed cycle has no chord, since either direction of a chord
shortens it. On \(m\ge5\) ordered vertices the first vertex has at most
one nonneighbor among them, whereas a chordless cycle requires \(m-3\).
On four vertices \(a<b<c<d\), the two missing diagonals must be disjoint
consecutive pairs, necessarily \(ab\) and \(cd\). A directed cycle in the
remaining complete bipartite graph requires \(f(a,c)=f(b,d)\ne f(a,d)\),
contrary to (1). There are no loops or opposite arrows.

A finite nonempty acyclic directed graph has a sink. Any two sinks must
be consecutive, so there are at most two. This argument also covers two
neighbors (no arrows) and three neighbors (one arrow).

## 3. Inserting a degree-two vertex

We prove the more precise assertion in target.md by induction on \(n\).
For \(n=3\) use the entire triangle. Suppose \(n\ge4\) and fix any
uncrossed edge \(vw\) at the specified \(v\). In \(D-v\), \(w\) is
incident with the cell of \(P\). Indeed the sector at \(v\) is accessible
from \(P\) through its cell, and after deletion we can continue through
the former position of \(v\) along the former arc \(vw\) up to \(w\).
This route meets no remaining edge before \(w\).

Apply Section 2 in \(D-v\) to choose an uncrossed edge there at \(w\).
Induction with this choice gives a plane graph \(H\) on the remaining
vertices with \(2(n-1)-3\) edges, a Hamiltonian cycle \(C\), and a
triangular face \(wxy\) containing \(P\), with \(wx,wy\) both on \(C\).
The former position of \(v\) is in this open face by the same access
argument. The other pole is outside it by triangle separation.

On \(v,w,x,y\) exactly one spoke at \(v\) crosses the triangle boundary.
It cannot be \(vw\). Rename \(x,y\) if necessary so that \(vx\) is the
second spoke avoiding the boundary. Both these arcs stay in the open
face except for their final endpoints, since each starts inside and can
meet a boundary edge only at its endpoint or by a proper crossing.
Add \(vw,vx\), retaining \(wx\). The two arcs cut off a triangular face
\(vwx\) in the old face, with the other part a quadrilateral. The triangle
must separate the poles, so the triangular face contains \(P\).

Replace \(wx\) on \(C\) by \(wvx\). This uses every vertex exactly once,
uses both new edges, and leaves \(v\) of degree two in the enlarged graph.
The graph has \(2n-3\) edges. Abstractly the cycle is the polygon boundary
in the inductive triangulation, and attaching a triangle along its side
\(wx\) gives a triangulation with the new cycle as boundary. The given
plane embedding need not put all vertices on one face. This completes
the induction, with either pole and every specified uncrossed choice.
Input 1 provides a starting vertex.

## 4. Optimality

In any connected plane subdrawing on \(k\ge3\) vertices every face boundary
walk has length at least three. A walk of length two would require parallel
edges or a single bridge traversed in both directions with both endpoints
of degree one. A walk of length three is a triangle, and its facial side
contains a pole by separation. Hence at most two faces have length three,
including the possibility that both sides of one triangle are faces.
For \(m\) edges and \(F\) faces,
\[
 2m\ge4F-2=4(2-k+m)-2,\qquad m\le2k-3 .
\]
Components of size two have one edge. Summing over components of size
at least two and allowing isolated vertices gives the same bound \(2n-3\)
on the whole drawing (trivial if there are no edges).

## 5. The five-vertex formulation

At order five the hypothesis gives \(T_5\) itself. For \(n\ge7\), use
[Theorem 1 of *Characterizing and Recognizing Twistedness*](https://arxiv.org/pdf/2508.16178#page=3).
The table derivation above shows that the five-set crossings force the
twisted rotations up to reflection. Thus all five-vertex rotation systems
are generalized twisted, and the theorem gives a generalized twisted
realization of the whole rotation system. Equal rotations give the same
crossing pairs (see p. 2 of the same reference). Hence the selected edges
transfer to the original drawing. At order five the same transfer uses
just equality of crossing pairs with the standard twisted drawing.

The cited characterization explicitly excludes order six. Here is a
separate finite check of the corollary in that case. A table assigns a
crossing pair to each four-set. Relabel the first five vertices \(0,\ldots,4\)
in twisted order. For each of the five remaining five-sets try every
ordering up to reversal (60 choices), assigning nested crossings on its
four-sets. Reject precisely when an existing entry disagrees. Induction on
the number of processed sets shows that the resulting complete tables
cover every allowed drawing, since its local orders survive all agreement
tests. No realizability test is needed for this superset.

There are 132 distinct complete tables with this normalization. For each,
try all cycles starting at 0 up to reversal, skipping any containing a
crossing pair. Try every three-element subset of the nine edges outside
that cycle until the union contains no listed crossing pair. All 132 tables
have such a union. The Lean theorem `six_vertex_normalized_tables_witness`
in [FiveVertex.lean](../GeneralizedTwistedDrawings/FiveVertex.lean)
proves the count and the existence of a plane nine-edge set containing
a Hamiltonian cycle for every normalized table. Only this last
six-vertex supplement needs the finite search. The proof for generalized
twisted drawings works uniformly for all orders.
