# Width-four counterexample criterion from tight branch chains

Work with a chronological 2-increasing set with four labels on its first axis. Its projected row–column incidence graph has tree components and isolated cycles, as in [the width-four proof](../../width4/REPORT.md). This checkpoint concerns a potential counterexample to the original cube bound. Existence of a suitable tree is open here.

## A tight chain with two branch rows

Let (T) be an incidence tree with two vertices of degree three on the row side. Choose such a pair of minimum distance. Let (rge2) be the number of rows on their connecting path. Every internal row on the path has degree two. A degree-one vertex cannot be internal. An internal degree-three row would contradict the choice of pair, and a degree-four vertex forces an isolated star by the two-lane restriction.

Let (T_0) consist of the path and the two other edges at each endpoint row, discarding any other edges. The four additional columns are leaves of (T_0) and are distinct from each other and from the path columns, since (T) is a tree. Let (A_0) be the zero–one incidence matrix on the (r) rows and (r+3) columns of (T_0). Then (A_0 A_0^{mathsf T}) has diagonal (3,2,ldots,2,3) and entries 1 immediately above and below the diagonal. All its row sums are 4.

The constant unit row vector (f=r^{-1/2}mathbf 1) satisfies (A_0 A_0^{mathsf T} f=4f). The vector (g=A_0^{mathsf T}f/2) is a unit column vector and (f^{mathsf T}A_0 g=2). All its entries are positive. The four label weights (u_i=1/2) are also a unit vector and give
[
sum_{(i,j,k)in T_0}u_i f_j g_k=1.
]

## An extension forces a cube counterexample

If (T) has an edge outside (T_0), connectedness gives one with exactly one endpoint in (T_0). For a new row, extend (f) by an entry (arepsilon>0) and renormalize to length one. The trilinear sum for (T_0) plus the edge becomes
[
rac{1+u_i g_karepsilon}{sqrt{1+arepsilon^2}}>1
]
for small enough positive (arepsilon). For a new column extend (g) and use the same argument. This provides a strict weighted violation on a chronological subset of (T).

Write (Z>1) for the sum and give each point probability (P(i,j,k)=u_i f_jg_k/Z), with (X,Y,Z') denoting its three coordinates. Relative entropy of each marginal against the squared unit weights gives
[
log Z
 = H(P)+mathbb Elog(u_X f_Y g_{Z'})
 le H(P)-	frac12igl(H(X)+H(Y)+H(Z')igr).
]
Consequently the entropy difference is strict and stays strict after a rational perturbation. In powers of a rational fixed-composition type, the number of points is (exp(NH(P)+O(log N))), and the three side lengths are at most the corresponding marginal type class sizes. These classes inherit chronology by lexicographic order. Multiplying with both cyclic axis rotations puts them in a cube and yields more points than the side length to the power (3/2) for sufficiently large (N). See [the entropy reduction](../../ENTROPY.md).

In particular, **a chronological width-four tree with three degree-three rows disproves the original cube conjecture.** The same holds for columns. With two degree-three rows, an extension of their tight branch chain already suffices. The remaining question is whether such a chronological extension exists.

## First obstruction

When (r=2) the two degree-three rows share a column, and the six-point chain is necessarily isolated. Write the earlier row as (A), the later row as (B), and the common column as (z); its labels are (i<j) at (A) and (B). The missing labels are (j) at (A) and (i) at (B) by the two-lane restriction. For any common label (d) between (i) and (j), the column of the (d) point in (A) would be at least (z) and the column of the (d) point in (B) at most (z), contrary to lane order. Thus (j=i+1).

An extension must occur at one of the four leaf columns. By simultaneous reversal it is enough to take the column (w) of a common label (d) at (A). A new point there must have label (j), again by the two-lane restriction. If (d>j), then (w>z), so the new point's row is greater than (B) by lane (j), but smaller than (A) by the comparison at (w). If (d<i), then (w<z) and the new row (C) is between (A,B). The (d) point at (B) has a column (w') strictly between (w,z), by lane (d) and comparison at row (B). The points ((d,B,w'),(i,A,z),(j,C,w)) now form a directed triangle by the coordinate pairs ((x,z),(x,y),(y,z)), respectively. This contradicts chronology. Thus no extension exists in this first case.

The next concrete question is whether a chronological tight chain with (rge3) can support any additional edge. A positive instance suffices for a counterexample, even if its unweighted aspect ratio gives no violation. Exhaustion at bounded (r) would leave the unbounded problem.
