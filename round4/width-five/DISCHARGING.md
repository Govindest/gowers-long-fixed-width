# A width-five discharging bound below the square-root coefficient

The reduction in [the width-five report](REPORT.md) gives a core of maximum degree three. Suppress the degree-two paths in every noncycle core component. An edge of the resulting cubic multigraph has a positive weight equal to its path length in the original graph, with loops counted twice at their incident vertex. For a vertex \(u\), write \(s(u)\) for its three incident weights counted with multiplicity.

The certificates prove the following.

1. Every \(s(u)\) is at least nine. See [the first replay](checked-small-neighborhoods.jsonl).
2. If \(s(u)=9\), the three incident paths lead to three distinct other branch vertices and have lengths \((3,3,3)\). The two off-path edges at each of the three peripheral branches meet six mutually distinct vertices.
3. No two vertices with \(s=9\) are adjacent in the cubic multigraph.

For (2), the only possible loop has length four and a stem of length one, since the loop is counted twice. Exhaust its peripheral branch and off-path endpoints as for any ordinary neighborhood. Of the seven sorted nonloop triples of sum nine, all shapes except one are excluded. The one template is the largest neighborhood at \((3,3,3)\), a tree with all three peripheral branches distinct and each of the six off-path neighbors distinct. Forgetting possible coincidences of their subsequent continuations is allowed by the rank-refinement argument in the report. The stronger statement about the six neighbors follows because those coincidences were retained in the enumeration before the terminal continuations were selected.

For (3), consider two of the surviving branch vertices \(A,B\) joined by a length-three path. Each has two other peripheral branch vertices. The two pairs lie on different sides of the bipartition, and neither can identify with the opposing center or with the other member of the same pair by (2). Thus there are four distinct additional peripheral branches and five distinct length-three paths. The other off-path edges at these peripheral branches are now enumerated. Some may join opposite peripheral pairs directly. Any two such links must be disjoint, because in each of the individual stars, the six off-path neighbors of its peripheral branches are distinct. All other off-path edges from one peripheral pair end at distinct fresh vertices, as the only possible old neighbors have their required degrees already or are among the direct links just covered. The two pairs have disjoint bipartition types. At every remaining boundary vertex of degree one add one edge, allowing the selected edges shared between two such vertices to form any matching. All other selected edges can have a fresh endpoint after refining irrelevant rank ties. All 359 shapes obtained this way are excluded.

Write \(n_9,n_{10},n_{\ge11}\) for the counts of the three types of vertices. Each vertex with \(s=9\) requires three distinct length-three ports at other vertices. A vertex with \(s=10\) can supply at most two, since three length-three ports would sum to nine. Any vertex with \(s\ge 11\) can supply at most three. This gives
\[
3 n_9\le 2 n_{10}+3 n_{\ge11}.
\]
Consequently the average incident weight sum is at least \(48/5\), since
\[
\sum_u(5s(u)-48)
\ge -3n_9+2n_{10}+7n_{\ge11}\ge0.
\]
The sum of the incident weight sums is twice the number of edges in the original core, before suppressing any paths. Isolated cycle components preserve the lower bound \(2m\ge (48/5)v_3\), with \(m\) and \(v_3\) referring to the entire core. The handshake identity gives
\[
m\le \frac{48}{43}v.
\]
Restoring deleted vertices increases edges by at most one per vertex. Thus
\[
\boxed{
F(5,b,c)\le\left\lfloor\frac{48}{43}(b+c)\right\rfloor,
\qquad
\frac{24}{11}\le\alpha_5\le \frac{96}{43}<\sqrt5 .}
\]
The comparison with the square root follows from \(96^2<5\cdot43^2\).

## Excluding neighboring sums nine and ten

The next table excludes a metapath from a vertex of sum nine to one of sum ten. Such a path must have length three. A vertex of sum ten with a loop has weights \((2,4,4)\), because the loop length is even and at least four. The three ordinary profiles of total weight ten that have a length-three path are \((1,3,6),(2,3,5),(3,3,4)\). The direct core-neighborhood enumeration excludes both \((1,3,6)\) and \((2,3,5)\).

Consider a branch \(A\) of type \((3,3,3)\) and a branch \(B\) of type \((3,3,4)\) joined by a length-three path. Let \(C,D\) be the two other terminals of \(A\), distinct by the sum-nine certificate. Let \(E\) be the other length-three terminal of \(B\). It cannot coincide with \(A\), since that would give two paths from \(A\) to \(B\); it cannot coincide with \(C,D\) by parity. The length-four terminal of \(B\) lies in the same bipartition as \(B\), so can be a fresh vertex or can be \(C\) or \(D\). The last two cases are exchangeable. There is no loop of length four because the profile of \(B\) has only one length-four entry. The five distinct initial paths have disjoint interiors.

Complete all peripheral vertices to degree three, then complete their boundary vertices to degree at least two with the same procedure as above. The sum-nine normal form additionally forbids \(C,D\) from sharing any off-path neighbor, so discard those shapes. The resulting 19 coincident-terminal and 247 distinct-terminal shapes are all excluded. The two single-star exclusions account for another 112 refutations. [Certificate table](checked-degree10.jsonl)

Now every vertex of sum nine is incident to three vertices of sum at least eleven. Each of the latter supplies at most three ports. Hence \(n_{\ge11}\ge n_9\), and the average incident weight sum is at least ten. Handshaking with \(2m\ge10v_3\) gives \(m\le 10v/9\), including the cycle-only case. Restoring deleted vertices again adds at most one edge per vertex. The final result is
\[
\boxed{
F(5,b,c)\le\left\lfloor\frac{10}{9}(b+c)\right\rfloor,
\qquad
\frac{24}{11}\le\alpha_5\le \frac{20}{9}<\sqrt5 .}
\]
Slicing by subsets of five first-coordinate labels gives \(\alpha_k\le 4k/9\) for \(k\ge5\). The result proves the strict square-base width-five inequality \(F(5,n,n)^2<5n^2\) for \(n>0\). The exact value of \(\alpha_5\) and the full cubical conjecture remain open.

The computations can be verified by independently replayed positive-hint LRAT proofs, using temporary files only. From this directory, run

    python3 verify_small_neighborhoods.py
    python3 verify_discharging.py
    python3 verify_degree10.py

The programs generate the shapes and their direct chronological CNFs. The second runs the sum-nine, loop and equal-sum joint-star exclusions. The third handles adjacent sums nine and ten. Each checks the LRAT proofs with [the small RUP checker](check_rup.py), requiring a derived empty clause. The [joint-star generator](low_sum_pairs.py) records the finite reductions above and the [second replay log](checked-discharging.jsonl) records independent verification.
