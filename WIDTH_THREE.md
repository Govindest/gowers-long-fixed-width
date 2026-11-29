# Rectangular Gowers–Long conjecture with first width three

Let \(F(a,b,c)\) be the maximum length of a sequence of points in \([a]\times[b]\times[c]\) in which every earlier point is strictly smaller than each later point in at least two coordinates. We prove \(F(3,b,c)^2\le 3bc\) for all positive \(b,c\). The exact finite optimization below also computes \(F(3,b,c)\). This verifies the rectangular bound when at least one side has size at most three, using the easy width-one case and the width-two argument below. The all-width theorem remains open. [Gowers–Long, Conjecture 1.8 and §6](https://arxiv.org/pdf/1609.08688)

## Equality graph

Write a point as \(v=(x_v,y_v,z_v)\). In each \(x\)-slice both \(y\) and \(z\) strictly increase in sequence order. Two points sharing one coordinate are strictly ordered in their other two. In particular, points in different \(x\)-slices that share \(y\) or \(z\) occur in order of increasing \(x\).

**Slice restriction.** A point cannot share \(y\) with one point and share \(z\) with another point in the same other \(x\)-slice. Suppose \(v\) shares \(y\) with \(u\) and \(z\) with \(w\), with \(x_u=x_w\ne x_v\). If \(u=w\), the two points share two coordinates, impossible. If \(x_u<x_v\), the tied-coordinate comparisons give \(z_u<z_v=z_w\) and \(y_w<y_v=y_u\). This contradicts monotonicity within their slice. The case \(x_u>x_v\) reverses both inequalities and gives the same contradiction.

Make a graph on the sequence points, with edges joining points with a common \(y\) or \(z\), marked by the coordinate shared. With only three \(x\)-slices, every group of three sharing \(y\) contains all slices. The slice restriction prohibits a \(z\)-edge incident to any of them, so the triangle is an isolated component. The same holds for three sharing \(z\). After removing these components, each vertex has at most one edge of each mark. Paths and cycles therefore alternate between \(y\)- and \(z\)-edges. Two consecutive edges use both marks, and the slice restriction forces the three \(x\)-values on their vertices to be distinct. Consequently the \(x\)-values repeat with period three along every path.

**No path on five vertices.** If a four-vertex subpath starts at \(x=2\), it ends there as well. Interchange \(y\) and \(z\) if needed so the marks are \(y,z,y\). The middle two vertices have \(x=1\) and \(x=3\). If their \(x\)-values increase, the equal-\(z\) edge gives \(y_1=y_2<y_3=y_4\), while the two equal-\(y\) edges give \(z_1>z_2=z_3>z_4\). The decreasing case reverses both signs. Neither is possible in slice 2.

In a path on five vertices, the first two \(x\)-values therefore cannot be 2. By reversing all three rank orders and reversing the sequence if needed, the \(x\)-sequence along the path is \(1,3,2,1,3\). Exchange \(y,z\) so the shared coordinates are \(y,z,y,z\). The edge comparisons give
\[
y_1=y_2>y_3=y_4,\quad y_4<y_5,\quad
z_1<z_2=z_3,\quad z_3>z_4=z_5.
\]
The pairs in slices 1 and 3 give \(z_4<z_1\) and \(y_5<y_2\), respectively. Thus vertex 1 must precede vertex 3 by their \(x,z\)-comparison, vertex 3 must precede vertex 5 by \(x,y\), and vertex 5 must precede vertex 1 by \(y,z\). This is impossible. Any cycle has length divisible by both 2 and 3 and contains a five-vertex path, so there is no cycle among the remaining components.

## Bound and exact optimization

Up to exchanging \(y,z\), the triples \((m_i,b_i,c_i)\) of vertex count and axis support sizes of possible components are
\[
(1,1,1),\ (2,1,2),\ (3,2,2),\ (4,2,3),\ (3,1,3).
\]
The last type is an isolated equality triangle. For a path the axis support equals its vertex count minus the number of edges of that mark because each equality group has size two. Each type satisfies \(m_i^2\le3b_ic_i\). Axis supports of different components are disjoint, so Cauchy–Schwarz gives
\[
m=\sum_i m_i\le \sqrt{3}\sum_i\sqrt{b_ic_i}
\le\sqrt{3\sum_i b_i\sum_i c_i}\le\sqrt{3bc}.
\]

These types and both orientations can actually be concatenated. Examples for the listed types, in sequence order, are
\[
\begin{array}{l}
(1,1,1);\\
(1,1,1),(2,1,2);\\
(1,1,1),(2,1,2),(3,2,2);\\
(1,1,1),(1,2,2),(2,1,3),(3,2,3);\\
(1,1,1),(2,1,2),(3,1,3).
\end{array}
\]
The fourth example has \(y\)-edges joining vertices 1 and 3, and 2 and 4, and a \(z\)-edge joining vertices 3 and 4. Across components, use disjoint increasing intervals in both \(y,z\). Therefore \(F(3,b,c)\) equals the maximum sum of item lengths when packing the listed items and their transposes into total axis capacities \(b,c\). In particular \(F(3,n,n)\le 8n/5\), attained when \(5\mid n\) by concatenating pairs of transposed four-point items. In fact \(F(3,n,n)=\lfloor8n/5\rfloor\) for every \(n\), and the exact two-variable closed form and packing proof are in the [independent catalogue notes](https://lefttosolve.com/p/Arxiv.1609.08688.maximalLength_le_strong/agent.txt#1-gowerslong-2-increasing-triples). The upper bound follows since every item has \(b_i+c_i\ge5m_i/4\).

In width two, the slice restriction gives components of at most two vertices. Each satisfies \(m_i^2\le2b_ic_i\), giving the width-two bound. The same packing argument gives the exact \(F(2,b,c)=\min(2b,2c,\lfloor2(b+c)/3\rfloor)\): use \(\lfloor m/2\rfloor\) items \((2,1,2)\) or \((2,2,1)\) and one singleton when \(m\) is odd. The three capacity inequalities allow this packing.

## Research direction

The argument isolates the obstruction in coordinate-equality components. For arbitrary first width, the same graph splits the bound into connected components by Cauchy–Schwarz. A local width-\(a\) inequality \(m_i^2\le a b_i c_i\) for every component would imply the full rectangular conjecture. A violating connected component would give a finite counterexample. In width at least four, equality cliques can attach to other components and the path argument no longer applies.

This proof is a restricted-width result and has no separate registered target identified. A prior-art search for the restricted-width formula and approach is in progress. No claim about the complete registered Gowers–Long statement follows.
