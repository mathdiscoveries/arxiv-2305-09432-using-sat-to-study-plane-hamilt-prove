# Plane Hamiltonian subdrawings in generalized twisted drawings

For an integer \(n\ge3\), \(K_n\) has \(n\) vertices and one edge between
each pair of distinct vertices. In a **simple drawing** on the plane or
sphere the vertices are distinct points. Edges are Jordan arcs between their
endpoints, with no vertex in their interiors. Two edges meet at most once,
either at a common endpoint or at a proper crossing, and no three edges cross
at one point. A **plane subdrawing** selects vertices and edges in their given
positions with no crossing between selected edges. It is **Hamiltonian** here
if it contains a simple cycle visiting all \(n\) vertices. An edge is
**uncrossed** if no edge of the entire drawing crosses it.

Bergold, Felsner, Reddy and Scheucher, [arXiv:2305.09432v1,
Conjecture 1](https://arxiv.org/pdf/2305.09432v1#page=8), ask for such a
plane Hamiltonian subdrawing with exactly \(2n-3\) edges in every simple
drawing of \(K_n\). The theorem below concerns a special class.

Call a drawing **generalized twisted** if, up to a homeomorphism, it has a
plane representation with a point \(O\) off the drawing such that every ray
from \(O\) meets each edge at most once and some ray from \(O\) crosses
every edge in its interior. Work on the sphere by adjoining the point
\(Z\) at infinity in this representation. Call \(O,Z\) the poles. A cell is
a component of the complement of the drawing, with all edges included.
Incidence with a cell means belonging to its boundary. A face of a plane
subdrawing is a component of the complement of that subdrawing.

## Theorem

For every \(n\ge3\) and every generalized twisted drawing of \(K_n\),
the largest number of edges in a plane subdrawing is \(2n-3\), and a
plane Hamiltonian subdrawing attains this maximum. Its abstract graph
can be chosen to be a triangulation of a polygon on all \(n\) vertices
(the graph of the sides and nonintersecting triangulating diagonals of
an abstract convex \(n\)-gon).

More precisely, for either pole \(P\) in any such representation and
every vertex \(v\) incident with the cell of \(P\), there are one or two
uncrossed edges incident with \(v\). For **each** choice of one such edge,
the maximizing polygon graph and its Hamiltonian cycle can be chosen with
\(v\) of degree two, the chosen edge on the cycle, and the face containing
\(P\) a triangle whose two edges at \(v\) are on the cycle.

In particular this answers the plane Hamiltonian cycle question for
generalized twisted drawings, including even \(n\ge4\), in
[Aichholzer et al., Open Problem 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC10771619/).

## Five-vertex corollary

For every \(n\ge5\), a simple drawing of \(K_n\) has a plane Hamiltonian
subdrawing with exactly \(2n-3\) edges if it satisfies the following
condition. For every five-element subset there is an ordering of its
vertices such that, for every four of them \(a<b<c<d\) in this order,
the only crossing pair on those four vertices is \(ad,bc\). The ordering
may depend on the subset.
