# Entropy and tensor-norm forms of the Gowers–Long conjecture

Let \(S\subseteq [a]\times[b]\times[c]\) have an ordering such that every earlier triple is strictly smaller in at least two coordinates than every later triple. Write \(P\) for any probability distribution on \(S\). Write \(X,Y,Z\) for its coordinates. Each two-coordinate projection determines the point, so \(H(X,Y)=H(X,Z)=H(Y,Z)=H(P)\).

The tensor formulation below is the cuboid functional of Gowers–Long §3.2 at exponent \(1/2\), with axis interval lengths \(u_x^2,v_y^2,w_z^2\). Their Lemma 3.3 already converts a violating continuous construction to a finite witness. The entropy formulation and integer type-class argument here give a different, explicit way to generate and certify such a witness. Do not claim priority for the weighted optimization idea. [Gowers–Long, §§3.2–3.3](https://arxiv.org/pdf/1609.08688)

The following universal claims are equivalent.

1. The registered cube bound \(F(n)\le n^{3/2}\).
2. The rectangular bound \(|S|^2\le abc\).
3. The entropy inequality \(H(X)+H(Y)+H(Z)\ge 2H(P)\).
4. For each such \(S\) and all nonnegative real vectors \(u,v,w\),
   \[
   \sum_{(x,y,z)\in S}u_xv_yw_z\le\|u\|_2\|v\|_2\|w\|_2 .
   \]

## Equivalence and counterexample certificates

The implication 2 to 1 is immediate. For 1 to 2, take three lexicographic tensor factors, with the three cyclic rotations of the coordinates. The first differing factor increases in two coordinates, and lex order on each coordinate preserves both increases. The cube has side \(abc\) and \(|S|^3\) points. This cube–rectangle reduction is from Gowers–Long §6. Claim 3 gives 2 by taking uniform \(P\) and bounding each marginal entropy by the log of the respective axis size. [Paper](https://arxiv.org/pdf/1609.08688)

For 2 to 3, suppose a distribution violates the entropy bound. By continuity, take it rational. For \(N\) divisible by all denominators, take the words of length \(N\) in \(S\) with exactly \(N P(s)\) copies of each \(s\). Such words, ordered lexicographically in the sequence order on \(S\), form a 2-increasing sequence with lex ordered coordinates. They number \(N!/\prod_s (NP(s))!\). Every coordinate word belongs to the type class of its marginal, e.g. with \(NP_X(x)\) copies of \(x\). Rank-compress each axis. Stirling's formula gives \(\log\) of the word count \(N H(P)+O_S(\log N)\), and \(\log\) of the three axis upper bounds \(N H(X)+O_S(\log N)\) and analogues. For large \(N\) the square of the word count exceeds the product of the widths. In particular every strict rational entropy defect has a finite integer certificate: for counts \(w_s\) and total \(W\), let \(M\) run over all positive marginal counts across the three axes. Then \(2H(P)>\sum H(X_i)\) iff
\[
\prod_M M^M > W^W\prod_s w_s^{2w_s}.
\]
This test is exact. A finite certified rectangle can be produced by increasing the common multiplier of all counts until the corresponding multinomial inequality holds.

For 3 to 4, normalize the three vectors to unit Euclidean norm, let \(T\) be the sum on the left, and take \(P(s)=u_xv_yw_z/T\) on its positive support. Restrict to that support and use the relative-entropy inequality \(\sum_xP_X(x)\log u_x\le-\tfrac12 H(X)\), because \(u_x^2\) sum to 1. Then
\[
\log T=H(P)+\sum_xP_X(x)\log u_x
           +\sum_yP_Y(y)\log v_y+\sum_zP_Z(z)\log w_z \le 0 .
\]
For 4 to 3, take the vectors to be the square roots of the marginals. The log-sum inequality gives \(\log T\ge H(P)-\tfrac12(H(X)+H(Y)+H(Z))\), and 4 gives \(T\le1\).

## Weighted bound at width three

The equality graph from WIDTH_THREE.md splits \(Y,Z\) into disjoint supports across components. For a component with distinct \(x\)-values, Cauchy–Schwarz over its \(x\)-values gives the norm bound: the second sum of squares is a subset of the full sum \(\sum_{y,z}v_y^2w_z^2\). The remaining four-vertex path has one repeated \(x\), with representative \((1,1,1),(1,2,2),(2,1,3),(3,2,3)\), up to swapping \(y,z\) and reversing ranks. Its expression is
\[
u_1(v_1w_1+v_2w_2)+w_3(u_2v_1+u_3v_2)
\le\|v\|_2\bigl[u_1\sqrt{w_1^2+w_2^2}+w_3\sqrt{u_2^2+u_3^2}\bigr]
\le\|u\|_2\|v\|_2\|w\|_2 .
\]
The possible labelings are fixed by considering the two equal-axis pairs and their strict comparisons as in the four-path proof. For arbitrary components, hold \(\|u\|_2\) fixed and sum \(\|v|_{Y_i}\|_2\|w|_{Z_i}\|_2\le\|v\|_2\|w\|_2\) by Cauchy–Schwarz. The adversarial reviewer independently derived the tensor-norm equivalence and this component proof.

## A candidate general proof mechanism and its obstruction

For each \(x\), the \((y,z)\) pairs form an increasing induced matching. Apply Cauchy first in \(x\) and expand
\[
\sum_x \Big(\sum_{(y,z)\in M_x}v_y w_z\Big)^2 .
\]
The diagonal terms use occupied projection cells once. Each off-diagonal pair contributes \(2f(U)f(V)\), where \(f(y,z)=v_yw_z\) and \(U,V\) are the two unoccupied opposite corners of that pair's rectangle. Off-corner reuse makes the independent AM–GM charges fail. Example with repeated anchored corner:
\[
(1,1,1),(2,1,2),(1,2,3),(2,3,3).
\]
The corner \((1,3)\) is used by both equal-\(x\) pairs.

A corner cannot be used as the top-left off-corner for one pair and the bottom-right for another. Comparing the two points sharing its \(y\) orders the labels one way, and comparing the two points sharing its \(z\) orders them the other way. For a top-left corner \((y_0,z_0)\) with repeated use, the opposite corners are \((y_i,z_i)\) with \(y_i>y_0,z_i<z_0\). Sort by the labels \(x_i\). Comparisons along the common \(y_0\) and \(z_0\) make both \(y_i\) and \(z_i\) strictly increasing with \(i\). The entire cross grid \((y_i,z_j)\) is empty. An occupied cell \(e=(x,y_i,z_j)\) would satisfy \(x_j<x<x_i\) by comparison with \((x_i,y_i,z_0)\) at common \(y_i\) and \((x_j,y_0,z_j)\) at common \(z_j\). When \(i>j\), write \(a_i=(x_i,y_0,z_i)\) and \(b_j=(x_j,y_j,z_0)\). They force the directed cycle \(a_i<_{2}b_j<_{2}e<_{2}a_i\) by increasing \((y,z)\), \((x,y)\), and \((x,z)\), respectively. Within one star, Cauchy–Schwarz and AM–GM charge its cross terms to \(f(y_0,z_0)^2+\sum_{i,j}f(y_i,z_j)^2\).

The adversarial reviewer exhibited overlap between two independently charged empty star grids, including in a cell that is an opposite corner of neither star. Merging all stars in one off-corner graph component can also generate occupied cells. These counterexamples defeat a disjoint-charge proof and do not violate the proposed inequality. [Independent examples](adversarial/REPORT.md)

The finite weighted criterion permits searching for counterexamples with smaller, asymmetric supports and more flexible weights before building a large rectangle. Current results settle no all-width case and do not provide an exact submission.
