# Width four, exact square-side bound

Let \(F(a,b,c)\) be the maximum length of a sequence in \([a]\times[b]\times[c]\) in which every earlier point is strictly smaller than each later point in at least two coordinates. We prove
\[
 F(4,n,n)=2n-(n\bmod 2)
\]
for every nonnegative \(n\), and \(F(4,b,c)\le b+c\) for unequal sides. The conjectured \(F(4,b,c)^2\le4bc\) for unequal sides is not established here. The full cube conjecture is a distinct open target. The proof below is mathematical, with finite Python corroboration. Priority is provisional. [Gowers–Long, Conjecture 1.8 and §6](https://arxiv.org/pdf/1609.08688)

## The incidence graph is a pseudoforest

Use a bipartite graph on the occupied \(y,z\) ranks. Each point is an edge between its two ranks, labelled with \(x\in[4]\). Two points cannot share two coordinates, so the graph is simple. Every vertex has at most one edge of any label. Two points sharing one coordinate must have compatible strict orders on the other two. In particular chronological order inside an \(x\)-lane is strict coordinatewise increase in \(y,z\).

The two-lane restriction says that no point shares \(y\) with one point and \(z\) with another in the same different \(x\)-lane. If both other points have smaller \(x\), the point sharing \(y\) has smaller \(z\) and the point sharing \(z\) has smaller \(y\), giving an inversion in their common lane. The case of larger \(x\) reverses both comparisons.

The 2-core of a connected component has no vertex of degree 4, since the other endpoints of the four edges would each have degree 1 in the core by the restriction. If a core \(y\)-vertex \(Y\) has degree 3, write its labels as \(a_1<a_2<a_3\) and neighboring ranks \(Z_1<Z_2<Z_3\). Each \(Z_i\) has one additional edge labelled with the one missing label \(d\), leading to a \(y\)-rank \(Y_i\). By the common lane \(d\), \(Y_1<Y_2<Y_3\). The order at \(Z_i\) forces \(Y_i>Y\) if \(a_i<d\) and \(Y_i<Y\) if \(a_i>d\). Thus \(d\) is extreme. If \(d=4\), an additional edge from \(Y_1\) in the core has smaller label than 4 and hence \(z<Z_1\). But its label occurs at \(Y<Y_1\) with \(z\ge Z_1\), contradicting lane order. The case \(d=1\) follows by reversing all rank orders and sequence. The same proof exchanges \(y,z\). Therefore the nonempty 2-core is 2-regular. Leaf pruning preserves connectivity of a nonempty core, so each connected component has at most one cycle. Thus a component with \(m\) points on \(b,c\) ranks has \(m\le b+c\), and equality requires a cycle.

## Cycle structure and exclusion of switches

Consider the points of any simple incidence cycle alone. Along its edges in traversal order, ties alternate in \(y,z\). The two neighbors of any point have distinct labels by the two-lane restriction, different from its own label. Partition the labels into low \(\{1,2\}\) and high \(\{3,4\}\).

Call a point exceptional if both neighbors are in the other group. Suppose it has low label \(a\). Its neighbors have labels 3 and 4. Exchange \(y,z\) if needed to write
\[
 p=(a,L,M),\quad q=(3,L,B),\quad v=(4,H,M),\qquad B>M,\quad H>L.
\]
Let \(b\) be the other low label. The other neighbor of \(q\) shares its column \(B\) and has label \(b\) or 4. The other neighbor of \(v\) shares its row \(H\) and has label \(b\) or 3. That second neighbor cannot have label 3: its \(z\) is less than \(M<B\), yet its \(y\) is \(H>L\), contrary to sharing the lane of \(q\). It therefore has label \(b\). If the other neighbor of \(q\) also had label \(b\), its \(y\) would be below \(L<H\) and its \(z=B>M\), again inverting the lane. Therefore the other neighbor of \(q\) has label 4 and \(v\) is also exceptional. Reversing rank orders and sequence gives the dual rule for an exceptional high point. Applied to \(v\), it shows that its label-2 neighbor has its other neighbor in label 1. Thus \(a=1\), since if \(a=2\) its other neighbor is \(q\) with label 3. Dually any exceptional high point has label 4 and is adjacent to an exceptional low point of label 1.

Exceptional points are paired along shared coordinates of label type \(\{1,4\}\). Call these edges switches in the equality graph on the cycle's points. Mark all same-group edges and all switches. Every point is incident to precisely one marked edge: a regular point cannot have two same-group neighbors because the neighbors' labels must differ, and an exceptional point has its single switch. Thus the marked and unmarked edges alternate, so the marked edges all belong to the same axis. If one switch exists, exchange \(y,z\) to make that axis \(z\). Every cycle row contains exactly one low and one high point. Every cycle column is either a low-low pair, a high-high pair, or a switch. The switch rule forces the row mates of \(p=(1,L,M)\) and \(v=(4,H,M)\) to be
\[
 q=(3,L,B_0),\quad t=(2,H,a_0),\qquad a_0<M<B_0,\quad L<H.
\]

We now rule out switches by strict descent. Starting at \(g=q\), consider a point \(g=(3,U,B)\) with \(U\le L\) and \(B>M\). Its column is high-high, with partner \(s=(4,S,B)\) satisfying \(S>H\) by lane 4 order against \(v\). Let \(w\) be the low row mate of \(s\), in column \(A<B\). If \(A>M\), then \(g<_2 v<_2 w<_2 g\) by \(x,y\), by \(y,z\), and by \(x,z\). A chronological sequence excludes such a directed triangle. The switch column \(M\) is already filled, so \(A<M\). Lane 1 order against \(p\) excludes label 1 for \(w\), hence \(w=(2,S,A)\) and \(A>a_0\) by lane 2 order against \(t\). Its column is low-low. Its partner is \(u=(1,U',A)\) with \(U'<L\) by comparison with \(p\) in lane 1. The high row mate \(g'\) of \(u\) has column \(B'>A>a_0\). If \(B'<M\), then \(p<_2 t<_2 g'<_2 p\) by \(x,y\), by \(x,z\), and by \(y,z\). Equality \(B'=M\) is excluded by occupancy. Thus \(B'>M\). Lane 4 order against \(v\) excludes label 4 for \(g'\), since \(U'<H\) but \(B'>M\). This yields another point \(g'=(3,U',B')\) of the required type.

The first iteration from \(q\) has \(U'<L\), hence \(B'<B_0\) by lane 3. At every subsequent iteration, the high-high partner's row \(S\) decreases strictly as \(B\) decreases (lane 4). Its low mate's column \(A\) decreases (lane 2), and its low-low partner's row \(U'\) decreases (lane 1), forcing the next \(B'\) to decrease (lane 3). This is an infinite descent of integer columns \(B>M\), a contradiction. Thus every incidence cycle has no switch.

A switch-free cycle, exchanging axes if necessary, has low/high pairs in each row and same-group pairs in each column. The low columns each have two low points, while the number of low points equals the number of rows. Thus the number of rows is even. A simple incidence cycle has the same number of rows and columns, and each of the four labels occurs half as many times as there are rows.

## Each cycle is isolated

Orient a switch-free cycle so every row is low/high and each column is low-low or high-high. An extra low mark sharing a cycle row has the other low label. If this extra label is larger than the existing low label, the shared row requires a higher column for the extra mark. But the existing low's column mate is in the extra's lane and lies in a later row, requiring a lower column for the extra mark. For smaller extra label both comparisons reverse. High extra marks are excluded similarly.

Suppose an extra mark \(v\) shares a low-low cycle column \(Z_0\). Its label must be high and its row is above both rows already at \(Z_0\). Let \(q\) be the high row mate of either low point in the column, so \(z(q)>Z_0\). If \(q\) has the same label as \(v\), their lane order fails. Otherwise let \(r\) be the high-high column mate of \(q\), in the lane of \(v\). If \(x(v)=3\), then \(r\) is below \(q\) in \(y\), thus below \(v\), but its \(z\) is above \(Z_0=z(v)\), contradicting their lane order. In the remaining case \(x(v)=4,\ x(q)=3\), the row of \(r\) is above \(v\) because \(z(r)>z(v)\). The low row mate \(u\) of \(r\) has row above both original low points at \(Z_0\), one of which lies in the lane of \(u\), so \(Z_0<z(u)<z(r)=z(q)\). Consequently \(q<_2 v<_2 u<_2 q\) by \(x,y\), by \(y,z\), and by \(x,z\). This is impossible. Reversal excludes an extra point sharing a high-high column. Thus every cycle is isolated in the whole incidence graph.

## Sharp bound and construction

If \(2n\) points fit in \(n\) rows and \(n\) columns, the pseudoforest inequality implies that all ranks on both sides are used and all components are unicyclic. Isolation says each is a cycle. Their support sizes are even, so \(n\) must be even.

For the lower bound, concatenate \(\lfloor n/2\rfloor\) copies of
\[
 (1,1,1),\ (2,1,2),\ (3,2,1),\ (4,2,2)
\]
on successive disjoint intervals of \(y,z\) ranks. Every cross-block comparison increases in both \(y,z\). For odd \(n\), append one point in the final unused row and column. This gives \(2n-(n\bmod2)\) points.

## Chronology, reproducibility and scope

The two-lane restriction applies to 2-comparable sets too. Switch exclusion and isolation use the absence of directed 2-comparability triangles. For illustration, \((1,3,2),(2,1,3),(3,2,1)\) form a 2-comparable directed cycle, so admit no chronology. The exact bound here concerns 2-increasing sequences.

The cycle_screen.py program searches simple incidence cycles. Lengths 4, 8, 12 and 16 have witnesses. Lengths 6, 10 and 14 have none, agreeing with the proof. The separate verify.py program checks constructions, isolated cycle examples and exact maxima for \(1\le n\le10\) using the earlier Pareto-pruned bitmask program. These are numerical checks of the mathematical proof.

Provenance: developed the width-4 pseudoforest, switch and isolation arguments in this isolated subagent round. The parent independently checked the arguments and investigated tree components and weighted tensor refutations in parallel. Both reused the shared two-lane restriction. On unequal sides, an isolated cycle meets the desired local \(m^2\le4bc\) with equality; connected trees require an additional support-imbalance bound. No leases or publications.
