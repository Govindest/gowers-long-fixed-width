# Adversarial audit of the Gowers–Long width and entropy arguments

## Width-three bound and packing formula

The equality-component steps in WIDTH_THREE.md check. An equality group in \(y\) or \(z\) of size three uses all \(x\)-slices and isolates its three vertices. Elsewhere each vertex has at most one neighbor of each of the two equality marks. The marks alternate along components of degree two. The three-slice restriction forces successive path slices to cycle through the three values. A four-vertex alternating subpath beginning in the middle slice would have opposite \(y\)- and \(z\)-orders on its endpoints. This rules out beginning a five-vertex path in the middle slice or visiting it on the second vertex. For the remaining slice pattern \(1,3,2,1,3\), after reversals, the indicated comparisons indeed force the cycle \(v_1<v_3<v_5<v_1\) in the sequence order. Every alternating cycle is a multiple of six and contains a five-vertex path. The component list and exact packing then follow.

For width two, writing \(d=\lfloor m/2\rfloor\) and \(e=m-2d\), a packing of \(d\) dominoes and \(e\) singleton has total support \(3d+2e=\lceil3m/2\rceil\) and minimum support \(d+e=\lceil m/2\rceil\) on each axis. Each integral split in the allowed range is attained by flipping dominoes. This verifies the stated width-two capacity formula, including odd \(m\).

## Three equivalent global assertions

Let \(S\) be the support of a finite 2-increasing sequence. For every such \(S\), each of the following assertions implies the other two when assumed universally.

1. The cube bound \(F(n)^2\le n^3\).
2. The entropy bound \(2H(X,Y,Z)\le H(X)+H(Y)+H(Z)\) for every probability distribution on \(S\).
3. For all nonnegative vectors \(a,b,c\),
   \[
   \sum_{(x,y,z)\in S}a_x b_y c_z\le \|a\|_2\|b\|_2\|c\|_2.
   \]

Use the lexicographic ordering of the base sequence indices on a direct product of two sequences, and lexicographic ordering of the paired values separately in each coordinate. The first differing base point gives at least two strict coordinate comparisons. The product stays 2-increasing. The product of a rectangular sequence with its two cyclic axis permutations has size \(|S|^3\) in a cube of side \(abc\), where \(a,b,c\) are the original support sizes. This proves the rectangular bound from the cube bound.

Apply the rectangular bound to a type class of the \(N\)-fold lexicographic power of \(S\). For rational joint law \(P\), take \(N\) divisible by all denominators. The joint type class has size \(\exp(NH(P)-O_S(\log N))\) by the multinomial formula and Stirling. Each coordinate projection lies in its marginal type class, of size at most \(\exp(NH(P_\alpha))\). Taking logarithms and dividing by \(N\) proves the entropy inequality for rational \(P\). Continuity gives the inequality for all \(P\). Conversely, the uniform law on \(S\) and \(H(P_\alpha)\le\log|\operatorname{supp}P_\alpha|\) give the rectangular and cube bounds.

For the norm equivalence, normalize each vector to squared norm one and put \(q_X=a^2,q_Y=b^2,q_Z=c^2\). Suppose first the entropy bound holds. For \(Z_0=\sum_S\sqrt{q_Xq_Yq_Z}>0\), let \(P(x,y,z)=\sqrt{q_X(x)q_Y(y)q_Z(z)}/Z_0\) on \(S\). Then
\[
\log Z_0=H(P)-\tfrac12\sum_\alpha[H(P_\alpha)+D(P_\alpha\,\|\,q_\alpha)]\le0.
\]
The case \(Z_0=0\) is immediate. For the converse take the weight distributions \(q_\alpha=P_\alpha\). Jensen's inequality applied to \(\log(\sqrt{P_XP_YP_Z}/P)\) under \(P\) yields \(H(P)-\tfrac12\sum_\alpha H(P_\alpha)\le\log Z_0\le0\).

## The stronger weighted bound in width three

In every equality-component type other than the four-path, all \(x\)'s are distinct. Cauchy–Schwarz in \(x\) bounds the component form by \(\|a\|_2\|b_{\mathrm{comp}}\|_2\|c_{\mathrm{comp}}\|_2\), because all pairs \((y,z)\) are distinct. A four-path, with labels renamed by path order, contributes
\[
a_1(b_1 c_1+b_2 c_3)+c_2(a_2 b_1+a_3 b_2).
\]
Cauchy–Schwarz in \(b\) bounds this by \(\|b_{\mathrm{comp}}\|_2(a_1\sqrt{c_1^2+c_3^2}+c_2\sqrt{a_2^2+a_3^2})\). A second Cauchy–Schwarz bounds the latter by the product of the three component norms. Distinct components have disjoint \(y\)- and \(z\)-supports. Sum their bounds using the global \(\|a\|_2\) and apply Cauchy–Schwarz to the other two norms. This yields the norm and entropy inequalities on all width-three supports directly.

## Corner charging and exact obstructions

For fixed slice coordinate \(x\), let \(M_x\) be the pairs \((y,z)\) used by that slice, which strictly increase together. A pair \((y,z),(Y,Z)\in M_x\) with \(y<Y,z<Z\) gives an edge between opposite corners \((y,Z)\) and \((Y,z)\). The resulting graph is bipartite by corner orientation. Indeed a cell serving both orientations would have an equal-\(y\) comparison that strictly orders its two slices in one direction and an equal-\(z\) comparison that strictly orders them in the other. Every corner is unused by the original points, by the same logic applied to the two endpoints defining that corner. Put \(f(y,z)=b_y c_z\). The square expansion of the slice sums gives diagonal terms at the occupied cells and a term \(2f(u)f(v)\) for each corner edge \(uv\). Bounding the corner-edge sum by the squared weights of the unused cells suffices for the norm inequality.

If all points occur in order of nondecreasing \(x\), each corner has degree one. For two putative equal \((y,Z)\) corners from slices \(x<x'\), the earlier slice point at \(z=Z\) has larger \(y,z\) than the later slice point with first base coordinate \(y\). This contradicts the stipulated pairwise order. Interchange \(y,z\) for the other orientation. Thus \(2f(u)f(v)\le f(u)^2+f(v)^2\) proves the norm inequality under monotonicity of one axis. This is a weighted version of the monotone-slice result. [Gowers–Long, Conjecture 1.8 and §6](https://arxiv.org/pdf/1609.08688) · [Zoltán Molnár-Sáska, 2025 ELTE project, Lemma 3.1](https://math-projects.elte.hu/media/works/445/report/ELTE_Individual_Project_2025_1st_semester.pdf)

For a star centered at one corner \((y_0,z_0)\), write its neighbors as \((y_i,z_i)\) indexed by increasing slice \(x_i\). Both \(y_i,z_i\) increase with \(i\), by comparing defining points sharing \(z_0\) or \(y_0\). The whole grid of cells \((y_i,z_j)\) is unused. A point \(e=(x,y_i,z_j)\) would satisfy \(x_j<x<x_i\), by ties with \((x_j,y_0,z_j)\) and \((x_i,y_i,z_0)\). This already rules out \(i\le j\). For \(i>j\) the sequence comparisons would be \((x_i,y_0,z_i)<(x_j,y_j,z_0)<e<(x_i,y_0,z_i)\), impossible. The grid provides the squared-weight charge for an individual star by Cauchy–Schwarz.

The following three exact examples rule out extending this method by naïvely taking entire Cartesian side grids. Each sequence is listed in its valid order. The companion script checks every pair and every claimed corner relation.

- Two distinct stars have overlapping grid charges even at strictly mixed non-neighbor cells. Use
  \[
  (1,2,1),(3,3,1),(1,4,2),(2,5,2),(4,2,3),(4,3,4),(5,4,3),(5,5,4).
  \]
  Slice by the second coordinate and use cells ordered as (third, first). The centers \((2,5),(1,4)\) have neighbor sets \(\{(3,1),(4,2)\}\) and \(\{(3,1),(4,3)\}\). Both Cartesian grids contain \((4,1)\), which is in neither neighbor set.
- Different connected corner components can overlap under side-grid completion. Use
  \[
  (1,1,1),(1,2,2),(2,4,2),(3,1,5),(4,2,4),(4,4,5).
  \]
  Slice by the second coordinate, again using cells (third, first). The star \((2,4)\) with neighbors \((4,1),(5,2)\) has \((5,1)\) in its grid. This is a corner of the separate component \((1,3)\text{--}(5,1)\).
- The side grid of one connected corner component can include an occupied cell. Use
  \[
  (2,1,1),(3,1,2),(1,2,3),(1,3,4),(2,3,6),(3,4,3),(4,5,1),(6,4,4),(6,5,6).
  \]
  Slice by the third coordinate, using cells (first, second). The corner graph contains the path \((4,1)\text{--}(2,5)\text{--}(6,3)\text{--}(1,4)\text{--}(3,2)\). One side grid has \((3,1)\), occupied by the original point \((3,1,2)\).

The central open step is a bound for the corner-edge rank-one weighted form after accounting for overlapping available charges. The examples refute the stated partition ideas. None provides a violation of the norm inequality or the conjecture.
