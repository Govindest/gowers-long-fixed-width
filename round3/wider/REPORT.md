# Width five and fixed-width limits

Let \(F(k,b,c)\) be the maximum length of a sequence in \([k]\times[b]\times[c]\) in which every earlier triple is strictly smaller in at least two coordinates than every later one. The incidence graph has rows and columns indexed by the second and third coordinates. A triple is an edge labelled with its first coordinate. Chronology means a single order realizes every required comparison. This is the order in Gowers and Long's paper. [Gowers–Long](https://arxiv.org/abs/1609.08688)

## A width-five upper bound from the chronology of nearby branches

**Proposition.** For all positive \(b,c\),
\[
F(5,b,c)\le \left\lfloor\frac65(b+c)\right\rfloor.
\]
The proof uses the exhaustive local integer certificate [paired_finite.py](paired_finite.py), with [recorded output](paired_finite.log). No SAT solver is needed for this proposition.

The projection onto each pair of axes is injective, since equality in two coordinates makes two points incomparable. In particular an incidence vertex has at most one edge of a given label. For an edge \(yz\), the other labels at \(y\) and the other labels at \(z\) are disjoint: if each had an edge of label \(d\), then the two \(d\)-edges have incompatible row and column ranks. If the central label is \(x<d\), both \(d\)-edges are later along their common coordinate with the central edge. Their remaining two coordinates are respectively \((y,z')\) with \(z'>z\) and \((y',z)\) with \(y'>y\), so they are incomparable with each other. The case \(x>d\) reverses both inequalities and has the same conclusion. Hence the endpoint degrees sum to at most six.

Take the 2-core, obtained by deleting vertices of degree at most one until none remain. A vertex of degree five cannot survive, since its incident neighbors must all be leaves by the endpoint degree inequality. If a row \(y\) had degree four in the 2-core, its incident labels \(a_1<\cdots<a_4\) would meet columns \(z_1<\cdots<z_4\). Each column must have an edge of the missing label \(d\), by label disjointness. Let those four edges meet rows \(u_1,\ldots,u_4\), necessarily strictly increasing because their columns increase in the same label. Comparing at column \(z_i\) gives \(u_i>y\) when \(a_i<d\), and \(u_i<y\) when \(a_i>d\). Thus \(d\) is extreme. Simultaneously reverse all three axis orders and the chronological order to take \(d=5\). Any further edge at row \(u_1\) would have a label \(a_j\) and meet a column smaller than \(z_1\), because the same row meets \(z_1\) at label 5. Its comparison to the original \(a_j\)-edge fails since \(u_1>y\) and \(z_j\ge z_1\). Thus \(u_1\) is a leaf in the core, a contradiction. The column argument exchanges the axes. The maximum degree in the core is three. This argument was recorded in Round 2. [Previous construction and degree argument](../../round2/CONSTRUCTIONS.md)

Suppose an edge joins two degree-three vertices of the core. Let its label be \(x\), and let the other labels at its row and column be \(a_1<a_2\) and \(b_1<b_2\), respectively. The five labels are distinct. Extend each of these four arms by one edge of the core. Each continuation of an \(a\)-arm must have its label among \(\{b_1,b_2\}\), by disjointness at the \(a\)-edge. Likewise each continuation of a \(b\)-arm has an \(a\)-label. The continuations give four distinct edges because on a given side they are incident to distinct columns or rows, respectively, and the two sides have disjoint continuation labels.

The resulting nine triples have the following row and column symbols. The position order here is solely for specifying incidence.
\[
R=(0,0,0,1,2,3,4,1,2),\quad C=(0,1,2,0,0,1,2,3,4).
\]
Any coincidences between differently named row symbols or differently named column symbols can first be split into distinct ranks. Refining tied ranks while preserving all strict inequalities preserves chronology, because every pair already has two strict inequalities in its chronological direction. The refinement leaves intact each equality specified by a shared symbol. This justifies checking strict orders of the five symbols on each axis.

The checker enumerates \(5\binom42 2^4=480\) label tuples, and all permutations of the five symbols on each of the last two axes. Comparisons on an axis tied by the incidence pattern can be used to filter permutations. For each remaining set of ranked triples, the checker rejects an incomparable pair. The surviving pair directions make a tournament. There is a realizing chronological order precisely when the indegrees are all distinct. Indeed in a transitive tournament these are \(0,\ldots,8\). In the converse direction the degrees must be those nine integers, so delete the degree-zero vertex and continue inductively. Under this exhaustive check the only accepted profiles are transposes of each other. In one orientation the accepted ranks, numbered from 0 to 4 on the last two axes, are
\[
(3,2,2),\ (2,2,0),\ (4,2,4),\ (1,1,2),\ (5,3,2),\
(1,0,0),\ (5,4,4),\ (4,1,3),\ (2,3,1).
\]
A second checker independently allows weak rank orders directly and performs topological deletion instead of the tournament-degree test. It recovers exactly two chronological profiles, both with strict ranks, and confirms the same outer endpoint restrictions. Of its 93,856 rank assignments passing the tied-axis filters, 320 are pairwise comparable but cyclic. [Independent checker](paired_independent.py) · [Output](paired_independent.log)

Every consecutive rank inequality on the second and third axes is already forced before refining ties. On the row axis, the neighboring rank pairs \(0,1\) and \(3,4\) have points with the same first label and distinct column ranks. The pairs \(1,2\) and \(2,3\) have points in column 2. On the column axis, the pairs \(0,1\) and \(3,4\) have points with the same first label and distinct row ranks. The pairs \(1,2\) and \(2,3\) have points in the same row. This proves that the nine-point normal form also holds without any refinement.

The four outer endpoints of the continued arms are row ranks 0 and 4 and column ranks 1 and 3. At each, the checker adds one point for each possible label, and each possible rank of the other coordinate relative to the existing five ranks. A rank can tie one of the five existing ranks or be in one of their six complementary intervals. The checker represents these 11 cases with ranks 1 through 11 after doubling and shifting the five ranks. It checks chronology by the same tournament criterion. In the displayed profile the allowed additional labels at those four endpoints are respectively 4, 2, 1 and 5. At each endpoint, at most one additional edge is possible because the additional label is unique. In particular each outer endpoint has degree two in the full core.

The center edge of any adjacent degree-three pair has label 3 by the exhaustive normal form. A degree-three vertex has at most one incident edge with that label. So the graph induced by the degree-three vertices is a matching with isolated vertices. Each of the four immediate neighbors of a matched pair other than the two matched vertices has degree two. Its second edge joins an outer endpoint of degree two, so it neighbors only one degree-three vertex. Thus if \(s\) and \(t\) are the numbers of isolated and matched degree-three vertices, respectively, there are at least \(2t\) distinct degree-two neighbors dedicated to the matched vertices, and at least \(3s/2\) further degree-two vertices, counting at most two isolated-vertex incidences per vertex. With \(v_3=s+t\), we have \(v_2\ge 2t+3s/2\ge 3v_3/2\). The handshake lemma bounds the edge density of the core by
\[
\frac{2v_2+3v_3}{2(v_2+v_3)}\le\frac65.
\]
An empty core also satisfies the edge bound. Restoring vertices deleted outside the core restores at most one edge per vertex. Finally the incidence graph has at most \(b+c\) vertices.

## Sharp fixed-width asymptotic reductions

Put \(\alpha_k=\lim_{n\to\infty}F(k,n,n)/n\). The limit exists because concatenating sequences in disjoint and successively ordered last-axis intervals gives superadditivity. Also \(F(k,n,n)\le kn\) by projection injectivity. Fekete's lemma then gives the supremum formula below. In fact
\[
\alpha_k=\sup_{n\ge1}F(k,n,n)/n
         =\sup_{b,c\ge1}2F(k,b,c)/(b+c).
\]
For the second equality, each square is a rectangle. Conversely, concatenate a rectangle and its transpose in the last two axes using successive disjoint intervals in those axes and the same first-axis labels. This gives a square block of side \(b+c\) and twice the original length.

Consequently \(24/11\le\alpha_5\le12/5\). The lower bound is the Round 2 square block. For any \(k\ge5\), apply the rectangle proposition to each five-subset of the first-axis labels and double count. Every triple is counted in \(\binom{k-1}4\) subsets, giving \(\alpha_k\le12k/25\). This improves the upper bound \(k/2\) obtained by slicing into four-subsets, with the cube-scale target still open.

The Round 2 lower construction gives \(\alpha_k\ge\sqrt{k}-O(k^{-1/2})\). To see the error precisely, let \(r\) be a closest integer to \(\sqrt k\), write \(k=qr+s\) with \(0\le s<r\), and take \(r-s\) blocks of width \(q\) and \(s\) blocks of width \(q+1\). The sum of reciprocals of the block widths is
\[
S=\frac{r^2}{k}+\frac{s(r-s)}{q(q+1)k}.
\]
The construction gives \(2r/(1+S)\). The difference between this and \(2r/(1+r^2/k)\) is \(O(k^{-1/2})\) since \(r,q\asymp\sqrt{k}\) and \(s(r-s)\le r^2/4\). The latter expression differs from \(\sqrt k\) by exactly \(\sqrt k(r-\sqrt k)^2/(r^2+k)\). [Round 2 construction](../../round2/CONSTRUCTIONS.md)

Taking lexicographic tensor products gives \(\alpha_{k\ell}\ge\alpha_k\alpha_\ell\). The first differing factor contributes at least two strict coordinate inequalities and hence determines those inequalities for the coordinate words. Monotonicity in \(k\) also holds. These facts prove
\[
\beta:=\lim_{k\to\infty}\frac{\log\alpha_k}{\log k}
       =\sup_{k\ge2}\frac{\log\alpha_k}{\log k}.
\]
Indeed for any fixed \(a\ge2\), write \(a^j\le k<a^{j+1}\). The ratio for \(k\) is at least \(\frac{j}{j+1}\frac{\log\alpha_a}{\log a}\), and the global supremum is an upper bound.

The cube conjecture is equivalent to \(\beta=1/2\). The cube bound implies the rectangular bound \(F(k,b,c)^2\le kbc\) by multiplying a sequence and both of its cyclic rotations, as in Gowers–Long. Hence \(\alpha_k\le\sqrt k\). Conversely this inequality for \(\alpha_k\) implies \(F(k,k,k)\le k\alpha_k\le k^{3/2}\). Combined with the lower construction, these implications prove the asserted equivalence. In particular a uniform asymptotic estimate \(\alpha_k\le k^{1/2+o(1)}\) would already solve the exact cube conjecture. [Gowers–Long, §6](https://arxiv.org/pdf/1609.08688)

## Asymmetric entropy and the chronological obstruction

For a distribution \(P\) on any finite 2-increasing sequence let \(X,Y,Z\) denote its coordinates. Then
\[
\beta=\sup_{P:H(X)>0}\frac{2H(P)-H(Y)-H(Z)}{2H(X)}.
\]
For the lower inequality, take \(P\) rational by continuity, and form the fixed-composition class of coordinate words of length \(N\). Its number \(M_N\) of triples is \(\exp(NH(P)+O(\log N))\). The three axes can be embedded in the marginal type classes, with cardinalities \(A_N,B_N,C_N\) having logs \(NH(X)+O(\log N)\) and analogously. The sequence remains 2-increasing by ordering lexicographically in the original sequence order and giving the marginal word classes lexicographic axis ranks. Tensor this class with its transpose in \(Y,Z\), giving width \(A_N^2\), square side \(B_NC_N\) and length \(M_N^2\). This yields the claimed inequality after taking logs, dividing by \(2\log A_N\) and taking the limit. For the reverse inequality take \(P\) uniform on a near-optimal width-\(k\) square with \(m>n\). Each of \(H(Y),H(Z)\) is at most \(\log n\), \(H(X)\le\log k\), and \(H(X)>0\) by projection injectivity. The entropy ratio is at least \(\log(m/n)/\log k\). The cases \(\alpha_k=1\) contribute zero to the supremum and require no square with \(m>n\). This argument builds on the asymmetric type-class method in the earlier entropy report. [Earlier type-class and weighted formulation](../../ENTROPY.md)

The same product proof applies to the Round 2 relaxation with five local support exclusions and pairwise comparability. The ten-edge obstruction gives \(H(Y)=H(Z)=\log5,\ H(P)=\log10,\ H(X)=-2(3/10)\log(3/10)-2(2/10)\log(2/10)\). Thus its thin-width exponent is at least \(\log2/H(X)=0.5073693895\ldots\). The coordinate-word class inherits all the support exclusions by their product closure. The order witness is the missing hypothesis in the relaxation. The unrelaxed exponent remains undecided. [Relaxation seed, directed triangle and closure](../../round2/RELAXATION.md)

In fact the central-label constraint used for the width-five upper fails even when all five of the round 2 support exclusions are added to pairwise comparability. The profile
\[
(2,0,2),(1,0,0),(4,0,3),(3,2,2),(5,3,2),
(3,1,0),(5,4,3),(4,2,4),(1,3,1)
\]
has center label 2 and the prescribed nine-edge incidence. Its minimum support sizes for one through six edges are \((3,5,7,8,10,11)\), as checked directly over all subsets. It is pairwise comparable and contains the directed triangle formed by \((2,0,2),(3,1,0),(1,3,1)\) in that order. Thus the chronological step is independent of the five exclusions in this local argument. [Exact check](paired_independent.py)

There is a weighted sharpening for the isolated width-four incidence cycles. Orient a switch-free cycle so each row has one low and one high label and each column has only low labels or only high labels, as in the full width-four proof. For nonnegative label weights \(u_1,\ldots,u_4\), put the edge weight \(u_x\) at its incidence cell. The low columns have disjoint row supports and all have squared norm \(u_1^2+u_2^2\). The matrix restricted to low columns thus has operator norm \(\|(u_1,u_2)\|_2\). For the high columns the norm is \(\|(u_3,u_4)\|_2\). Applying the triangle inequality and Cauchy–Schwarz to the two blocks yields operator norm at most \(\|u\|_2\). Components use disjoint row and column supports, so any width-four violation of the weighted cube criterion reduces to a tree component. [Width-four cycle structure](../../width4/REPORT.md)

## Additional computations and open step

- Running the exact chronological search on \(F(5,11,11)\) gives 24 with 1,720,056 dynamic-programming states. Its pruning and witness check come from the existing catalogue. Thus the \(24/11\) block has the optimal length at its own square size. [Exact log](width5_n11_exact.txt)
- The exact incidence SAT encoder tested 55 simple bipartite theta subdivision types through 19 edges. It found 16 satisfiable and 39 unsatisfiable. The smallest witness \((4,4,4)\) gives 12 triples in a \(5\times5\times6\) box. [Generator](bicyclic.py) · [Results](theta-through19.jsonl)
- The same encoder ruled out its 396 listed shapes of three disjoint four- or six-cycles, joined by two bridges of lengths at most six and using at most 23 edges. The middle attachment distances tested were one and two. A separate screen found all 168 listed bipartite subdivisions of cubic four-vertex kernels through 18 edges unsatisfiable, after symmetry and elimination using excluded bicyclic subgraphs. These SAT outcomes have no independently checked refutation trace. [Three-cycle screen](three-circuits-through23.jsonl) · [Cubic kernel generator](tricyclic.py) · [Cubic kernel screen](tricyclic-through18.jsonl)

The finite data suggest testing whether a width-five core component can have three independent cycles. The current proof of \(12/5\) uses only degree restrictions and adjacent branch chronology. It supplies no classification of components with more distant branching, no exact width-five asymptotic coefficient and no resolution of the cube conjecture. The proposition and asymptotic statements are mathematical research records without a priority audit or Lean formalization.
