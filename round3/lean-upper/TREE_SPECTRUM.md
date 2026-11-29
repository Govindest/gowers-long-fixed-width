# The width-four rectangular bound

For a 2-increasing sequence using at most four first-coordinate labels, let \(A\) be its zero–one row–column incidence matrix. We prove \(\|A\|_{2\to2}\le2\) by reducing to five finite excluded incidence shapes. Consequently
\[
F(4,b,c)^2\le 4bc
\]
for arbitrary nonnegative \(b,c\), by taking the two vectors of ones. This argument uses uniform weights on the first-coordinate labels.

## Incidence and branch restrictions

The [width-four argument](../../width4/REPORT.md) shows the components are isolated cycles and trees. A degree-four vertex forces all its neighbors to have degree one. Every other tree has maximum degree three. For each edge, the labels other than its own at its two endpoints are disjoint, so the endpoint degrees sum to at most five. Thus degree-three vertices cannot be adjacent.

Two degree-three vertices at distance two form an isolated component with four leaves. It suffices to take two such rows, \(A<B\), with shared column \(z\) at labels \(i<j\). The two-lane restriction makes \(j\) the missing label at \(A\) and \(i\) the missing label at \(B\). The shared column has degree two. A common label \(d\) between \(i\) and \(j\) would have column at least \(z\) in row \(A\) and at most \(z\) in row \(B\), contrary to its lane order. Hence \(j=i+1\).

Any extension occurs at one of four leaf columns. By reversal of all ranks it suffices to take the column \(w\) of a common label \(d\) at \(A\). A new point in column \(w\) has to be \((j,C,w)\) by the two-lane restriction. If \(d>j\), then \(w>z\), so the \(j\)-lane comparison forces \(C>B\), and the column comparison forces \(C<A\). If \(d<i\), then \(w<z\) and \(A<C<B\) by the same two comparisons. The \(d\)-point in row \(B\) has a column \(w'\) with \(w<w'<z\). Thus
\[
(d,B,w')<_2(i,A,z)<_2(j,C,w)<_2(d,B,w')
\]
by the coordinate pairs \((x,z),(x,y),(y,z)\). This directed triangle rules out chronology. Axis exchange handles two degree-three columns.

## Five finite obstruction shapes

Write \(T(a,b,c)\) for the tripod with one common endpoint and arms of positive edge lengths \(a,b,c\). Write \(P_s^+\) for a path of \(s\) edges with two distinct new leaves at each end and one of those four leaves extended by one further edge. Bipartite exchange has no effect on admissibility. The required forbidden incidence subgraphs are
\[
T(2,2,3),\quad T(1,3,4),\quad T(1,2,6),\quad P_3^+,\quad P_4^+.
\]

1. A path has adjacency spectral radius at most two by the bound on its maximum degree. A degree-four star has eigenvalue two with center mass two and leaf masses one. An incidence cycle is 2-regular.
2. A tree with exactly one degree-three vertex has shape \(T(a,b,c)\). Sort \(a\le b\le c\). Avoiding the three tripods forces either \(a=b=c=2\), \(a=b=1\), \(a=1,b=2,c\le5\), or \(a=1,b=c=3\). In each case \((a+1)^{-1}+(b+1)^{-1}+(c+1)^{-1}\ge1\). Give the center mass one and a vertex at distance \(i\) along an arm of length \(a\) mass \(1-i/(a+1)\), and similarly on the other arms. The sum of neighbor masses is at most twice the vertex mass everywhere.
3. If a tree contains three degree-three vertices, take their median. This is one of the three or a fourth degree-three vertex. Distinct branch vertices are pairwise at distance at least three, since the distance-two case is isolated. Two of the paths from the median to distinct branch vertices can each extend by one edge beyond their endpoints. These two arms of length at least four and the third arm of the median contain \(T(1,3,4)\).
4. With exactly two degree-three vertices at distance \(s\), the tree is their joining path with two arms at each end. If the four arms all have length one, assigning mass two along the joining path and mass one at the four tips gives an eigenvector of eigenvalue two. Otherwise \(s=2\) is impossible by isolation. For \(s=3,4\) the tree contains \(P_s^+\). For \(s\ge5\), take one edge on the short arm at the endpoint with the extra extension, two on the extended arm, and six in the direction of the other endpoint and beyond. These form \(T(1,2,6)\).

For any finite nonnegative adjacency matrix \(B\), the existence of \(v>0\) with \(Bv\le2v\) bounds its spectral radius by two. Diagonal scaling by \(v\) makes all row sums at most two. The bipartite adjacency matrix of the component has spectral radius equal to the operator norm of its rectangular incidence matrix. The different components use disjoint row and column supports, so the global norm is their maximum.

## Exact certificates

The selected rows and columns of an incidence subgraph are all distinguishable by their ranks. Compress each set of ranks in order. Thus every potential chronological realization of a forbidden subgraph appears in the finite checks. There are three implementations.

- [Direct chronological enumeration](rectangular_certificate.py) assigns orders of rows and columns, then assigns the labels one at a time. For each partial assignment, the majority relation fixes a unique required order if realizable. A new point must insert after all its predecessors and before all its successors. [Log](rectangular-check.log)
- [Second direct enumeration](../wider/spectral_shape_check.py) assigns the labels first, discarding violations of the two-lane restriction. An equality on one projected axis fixes a precedence relation between ranks in the other. For each row ordering, a label equality fixes further column precedences. These necessary conditions exhaust the comparable cases. The tournament is chronological precisely when its indegrees are distinct, by successively removing the vertex of indegree zero. The five shapes have 16, 18, 76, 16 and 8 comparable ranked configurations, respectively, all cyclic. [Log](../wider/spectral_shape_check.log)
- [SAT check](tree_screen.py) uses the prior strict-majority encoder. Its results agree on all five shapes. [Log](tree-screen.jsonl)

The geometric-mean rectangle bound is computer-assisted. The exact square-side theorem and the additive rectangle bound have separate complete Lean proofs. The finite shape exclusions and spectral argument currently lack a Lean formalization and a priority audit. The weighted cube condition would additionally require arbitrary first-coordinate weights.
