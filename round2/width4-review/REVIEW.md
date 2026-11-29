# Independent audit of the width-four proof

The mathematical argument in [the width-four report](../../width4/REPORT.md) proves \(F(4,n,n)=2n-(n\bmod 2)\), and \(F(4,b,c)\le b+c\) for unequal sides. I independently reconstructed the proof and found no gap.

- In the 2-core, a vertex of degree three forces all three neighboring vertices to use the fourth label. The row comparison in that lane forces the missing label to be extreme. With the missing label 4, the other edge incident to the first new row contradicts its own lane's order against the original degree-three row. The reversal exchanges the two extremes.
- In a simple cycle, an exceptional low point must pair with an exceptional high point via a \(1,4\) tie. Applying the reversed local rule to its label-4 neighbor rules out label 2 for the original low point. Every point has one marked edge, so the marked edges all use the same coordinate.
- In the switched-cycle descent, both claimed directed triangles follow from the indicated strict comparisons. The next column is strictly between the switch column and the current column. After the first step this follows by following the decreasing ranks through lanes 4, 2, 1, 3 in that order. Hence the process cannot recur indefinitely.
- With no switches, the low points fill exactly half the columns in pairs of distinct low labels. This implies even cycle side widths. The attachment contradiction covers rows and both kinds of columns. In the low-low-column case with extra label 4, the low row mate of the other label-4 point has its rank strictly above the original low column by lane order. This gives the required directed triangle.
- Attaining \(2n\) forces every component to use as many edges as vertices, hence each is an isolated cycle. The parity obstruction and the four-point construction give the exact square-side bound, including \(n=0\).

## A tree restriction beyond the square-side theorem

Let a connected width-four incidence tree have side sizes \(b,c\) and \(m=b+c-1\) edges. Any degree-four vertex isolates its star. More generally, call the \(x\)-values of the edges at a \(y\)-vertex its colors. If two rows \(Y<Y'\) share a column at colors \(i<j\), they cannot have a common color \(k\in[i,j]\). At such a color, the column of the edge in row \(Y\) would be at least the shared column, and the column in row \(Y'\) would be at most it, contrary to lane order. This includes the endpoints \(k=i,j\). The claim about degree four follows by taking the other row's shared color.

Except for a degree-four star, all side degrees are at most three. Project adjacency to the \(y\)-side on degree-three vertices, connecting rows that share a column. If \(Y<Y'\) are adjacent, their missing colors are \(j\) and \(i\), respectively, by the preceding observation. Since every other color is present in both rows, \(j=i+1\). At a row with missing color \(h\), a neighbor of missing color \(h+1\) must use the one column of its edge of color \(h+1\), and have the fixed color \(h\) at that column. Thus there is at most one such neighbor, and at most one with missing color \(h-1\).

In fact the degree-three adjacency components have size at most two. Otherwise consecutive vertices of a path can be arranged \(Y_A<Y_B<Y_C\) with missing colors \(h+2,h+1,h\), by the preceding degree and rank properties. The shared column of \(A,B\) is the column of color \(h+1\) at \(A\) and of color \(h+2\) at \(B\). The shared column of \(B,C\) is the column of color \(h\) at \(B\) and of color \(h+1\) at \(C\). The first shared column therefore exceeds the second, contradicting lane order between \(A,C\) at common color \(h+1\). The same conclusion holds on the \(z\)-side. This is a mathematical proof of the infeasibility of the saturated three-center path, with either axis as the center axis.

Write \(b_i\) for the count of degree-\(i\) vertices on the \(y\)-side of a nonstar connected tree, and assume \(b\le c\). Deleting all \(b_1\) leaves and all \(b_2\) degree-two vertices on that side leaves at most \(b_2+1\) components, since removing a degree-two vertex can increase the component count by at most one. Each component containing degree-three rows realizes exactly one component of their projected adjacency. Thus \(b_3\le2(b_2+1)\). A direct count gives
\[
m^2-4bc=(b_3-b_1)^2-4b.
\]
Also \(c-b=1+b_3-b_1\) implies \(b_3-b_1\ge-1\). Consequently no violating tree can have smaller side \(b\le7\) or \(b=9\), since \(b_3-b_1\le\left\lfloor(2b+2)/3\right\rfloor\). In particular \(b=8\) is the smallest side size now permitted by this estimate, and can violate only with \(b_3=6,b_2=2,b_1=0\). This count does not rule out unrestricted \(b,c\).

## Audit of the forbidden-configuration relaxation

The specified width-\((4,5,5)\) cycle has edges
\[
(x_i,\,\lfloor(i+1)/2\rfloor\bmod5,\,\lfloor i/2\rfloor),\qquad
x=(1,2,3,1,4,2,1,3,2,4).
\]
The exact script checks all \(k\)-subsets for \(1\le k\le5\); the smallest union vertex counts are \(3,5,7,8,10\), respectively. This is linear and excludes configurations of three triples on six or fewer vertices, four triples on seven or fewer vertices, and five triples on nine or fewer vertices.

These union-count conditions persist under coordinatewise tensor product. Group a set of at most five distinct product triples by their top triple. The top triple groups already give the requisite lower bound for their group count. A group of size 2, 3, or 4 then adds at least 2, 4, or 5 vertices beyond its three top vertices. For two nonsingleton groups in a partition of at most five, one group has size two. The top triples share at most one coordinate, and a double group contributes at most one extra at any one coordinate, so at most one extra is overcounted. The potentially tight partitions are \(2+2\) giving \(5+2+2-1=8\), \(3+2\) giving \(5+4+2-1=10\), \(2+2+1\) giving \(7+2+2-1=10\), \(2+1+1+1\) giving \(8+2=10\), and \(4+1\) giving \(5+5=10\). A single group or all singleton groups use the original lower bounds directly.

For the uniform law, the \(x\)-counts are \(3,3,2,2\) and the other two axes have each count 2, so the entropy excess is \(\log4-H(X)>0\), approximately 0.0201355. Taking the rational type class in lexicographic products and then the product of its three cyclic rotations gives relaxed cube examples with exponent tending to \(3\log10/(H(X)+2\log5)\approx1.50658736\) from the same entropy estimates in [ENTROPY.md](../../ENTROPY.md). This is an obstruction to trying to derive the registered bound from these three forbidden configurations alone. The cycle neither has nor is asserted to have a valid 2-increasing order.
