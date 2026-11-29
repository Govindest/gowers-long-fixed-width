# Local forbidden configurations do not imply the Gowers–Long exponent

**Attribution update.** Gowers and Long's first grid in §3.3 is the ten-point seed below, and they already amplify it by distortion and products. See [the primary-source follow-up](../round4/priority/PRIORITY_FOLLOWUP.md). The refinement concerns retaining the local support exclusions.

Let a tripartite 3-uniform hypergraph have no group of \(k\) distinct edges on at most \(v\) vertices for \((v,k)=(4,2),(6,3),(7,4),(9,5)\). The first condition is linearity. The 2-increasing setting has all these properties. For \((9,5)\) see Gowers–Long Proposition 4.10; for \((6,3)\) see Loh's induced matching in §2.2. A linear \((6,3)\)-free hypergraph is \((7,4)\)-free, or one can use the classification of grids of total width at most seven in Gowers–Long. [Gowers–Long](https://arxiv.org/pdf/1609.08688) · [Loh](https://arxiv.org/abs/1505.07312)

We prove that this relaxation admits a family with \(n^{1.506587\ldots+o(1)}\) edges on three parts of size at most \(n\). This gives a benchmark for the proof program. It does not disprove a bound on chronologically ordered triples. This note makes no claim to priority or to an improvement on the best bound for the separate Brown–Erdős–Sós problem.

## Exact seed

Take the 10 edges of a cycle on the second and third axes, with five vertices in each part. In cyclic order give the edges first-coordinate labels
\[
1,2,3,1,4,2,1,3,2,4.
\]
More precisely, edge \(i\), indexed \(0\le i<10\), is
\[
(x_i,\, 1+(\lfloor(i+1)/2\rfloor\bmod5),\,1+\lfloor i/2\rfloor).
\]
No adjacent labels or labels at distance two agree, and every five consecutive edges use all four labels. Any set of \(k\le5\) edges has second/third-axis support \(k+c\), where \(c\) is its number of path components in the cycle. A component of length two uses two labels and a component of length at least three uses at least three. For \(k=5\), when \(c=1\) the component uses four labels; when \(c=2\) one component has length at least three; when \(c=3\) at least one has length at least two. This establishes at least ten vertices in each case, including \(c\ge4\). The same counting for \(k=2,3,4\) gives minima \(5,7,8\), respectively. The independent exact script also checks all subsets and obtains the complete vector \((3,5,7,8,10)\) at \(k=1,\ldots,5\).

The first-axis multiplicities are \((3,3,2,2)\); both other axes have degree two at every vertex. Thus \(H_X<\log4\) for the uniform edge distribution, and \(H_Y=H_Z=\log5\). With \(H_E=\log10\), the entropy defect \(2H_E-H_X-H_Y-H_Z\) is positive.

## Closure under direct products

On each axis take coordinate pairs. A product edge consists of one edge from each factor. For any \(k\le5\) distinct product edges, group by their first-factor edges. If there are \(j\) groups, their top coordinates span at least \(v(j)\), where \(v(1),\ldots,v(5)=(3,5,7,8,10)\).

In a group of size \(s\), the lower edges are distinct, so they add at least \(v(s)-3\) new vertices beyond one per top coordinate. In using two non-single groups, their top edges share at most one coordinate. If at least one group is a double, at most one new vertex from that group is counted twice. This is because a double contributes at most one new vertex per top coordinate. Adding singleton groups preserves the lower bound from the union of top coordinates. The following table proves the product property; the partitions into one group or only singleton groups follow directly from the factors.

| \(k\) | Remaining partitions of group sizes | Lower bounds |
|---|---|---|
| 3 | \(2+1\) | \(5+2=7\) |
| 4 | \(3+1,\ 2+2,\ 2+1+1\) | \(5+4=9,\ 5+2+2-1=8,\ 7+2=9\) |
| 5 | \(4+1,\ 3+2,\ 3+1+1,\ 2+2+1,\ 2+1+1+1\) | \(5+5=10,\ 5+4+2-1=10,\ 7+4=11,\ 7+2+2-1=10,\ 8+2=10\) |

All these properties are hereditary under edge deletion. Cycling the axes preserves them as well.

## Type classes and a finite certificate

In the \(10t\)-fold power of the seed take all words with each of the ten edges appearing exactly \(t\) times. The type class contains \(M=(10t)!/(t!)^{10}\) edges. Its first axis has at most \(A=(10t)!/((3t)!^2(2t)!^2)\) coordinates, and each other axis has at most \(B=(10t)!/(2t)!^5\). Take a product with both cyclic rotations. This has three equal part sizes at most \(n=AB^2\) and \(M^3\) edges, with all the original exclusions. By Stirling's formula, along this family
\[
\lim_{t\to\infty}\frac{\log M^3}{\log(AB^2)}
=\frac{3\log 10}{\log10+2\log5-\frac35\log3-\frac25\log2}
=1.506587359\ldots .
\]

The finite comparison \(M^2>AB^2\) reduces to \(\binom{2t}{t}^{10}>A\). This holds already for \(t=90\), verified using exact integers. The type-class construction does not require choosing axis orders.

## Reproduction and independent audit

Run `python3 verify_relaxation.py` in the [independent review directory](width4-review/). It checks support sizes, the width-four obstructions and the seed. The exact finite factorial comparison is checked by `finite_relaxation_certificate.py` here. [Independent review](width4-review/REVIEW.md) · [Certificate](finite_relaxation_certificate.py)

## Stronger obstruction preserving 2-comparability

The [width-four priority audit](../priority/WIDTH_FOUR_PRIORITY.md) supplied a different seed with the same three marginal distributions up to label permutations:
\[
(1,1,1),(2,1,3),(4,2,3),(1,2,2),(3,5,2),
(4,5,5),(2,3,5),(1,3,4),(4,4,4),(3,4,1).
\]
All 45 pairs are comparable under \(<_{2}\), and the support minima for \(k=1,\ldots,6\) are \((3,5,7,8,10,11)\). The seed contains the directed triangle \((1,3,4)<_2(3,4,1)<_2(4,2,3)<_2(1,3,4)\), which rules out a chronological ordering. The first coordinate counts are \((3,2,2,3)\), with uniform degree two on the other axes.

Lexicographic coordinate encoding in a direct product preserves 2-comparability. The first distinct factor of two words already has a strict orientation on at least two axes, and its contribution decides those two coordinate orders. The \((10,6)\) exclusion is also product-closed together with the earlier exclusions. For six chosen edges, the cases of one group or six singleton groups are immediate. The remaining partitions give these support bounds.

| Group sizes | Support lower bound |
|---|---|
| \(5+1,\ 4+2,\ 3+3\) | \(5+7=12,\ 5+5+2-1=11,\ 5+4+4-2=11\) |
| \(4+1+1,\ 3+2+1,\ 2+2+2\) | \(7+5=12,\ 7+4+2-1=12,\ 7+6-2=11\) |
| \(3+1+1+1,\ 2+2+1+1\) | \(8+4=12,\ 8+2+2-1=11\) |
| \(2+1+1+1+1\) | \(10+2=12\) |

For \(3+3\) each group adds at most two vertices beyond the baseline in the one possible shared top coordinate. For \(2+2+2\), if the top vertices span \(U\ge7\) then the \(9-U\le2\) top identifications can each reduce the six added vertices by at most one. These are the only additional overlap cases. The same type-class calculation now supplies 2-comparable sets of size \(n^{1.506587359\ldots+o(1)}\) with all five local exclusions. In particular an invocation of the 2-comparable structure together with the local 2-increasing \((9,5)\) exclusion still cannot prove the exponent.

This seed also gives an exact chronology comparison in width four. The pseudoforest upper bound \(G(4,b,c)\le b+c\) proved in the [width-four report](../width4/REPORT.md) uses only pairwise 2-comparability. The ten-cycle with \(b=c=5\) can be concatenated with any number of the four-point square blocks on disjoint successive axis intervals. Hence the 2-comparable maximum is \(G(4,n,n)=2n\) for odd \(n\ge5\), and for even \(n\) using square blocks alone. The exceptional small positive sides \(n=1,3\) give \(1,5\): projection injectivity handles \(n=1\), and Gowers–Long Proposition 4.10 excludes six triples in \(4+3+3=10\) vertices. This uses chronology to explain the difference from \(F(4,n,n)\), even though the new lower construction for the relaxed class is pairwise comparable. No priority claim is made for this comparable-set evaluation. [Exact seed check](finite_relaxation_certificate.py) · [Lean 4.33.1 certificate](lean/RelaxedSeed.lean) · [Gowers–Long Proposition 4.10](https://arxiv.org/pdf/1609.08688)

The four declarations in the Lean certificate check the pairwise comparison, explicit directed triangle, all bounded subconfiguration counts, and exact factorial arithmetic. The proof of tensor closure and the asymptotic comparison are in the mathematical argument above.
