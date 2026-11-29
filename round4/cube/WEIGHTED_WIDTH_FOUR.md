# The weighted Gowers–Long inequality at width four

Let \(S\subseteq[4]\times[b]\times[c]\) have a 2-increasing order. For nonnegative real label weights \(u_1,\ldots,u_4\), form the \(b\times c\) matrix \(A(u)\) with entry \(u_x\) at incidence cell \((y,z)\) whenever \((x,y,z)\in S\), with zero elsewhere. The two-coordinate projection is injective. We prove the computer-assisted bound
\[
\|A(u)\|_{2\to2}\le \|u\|_2.
\]
Consequently every supported law satisfies \(2H(X,Y,Z)\le H(X)+H(Y)+H(Z)\), by the square-root marginal and log-sum argument in [the entropy note](../../ENTROPY.md). In particular a Gowers–Long weighted counterexample must use at least five values on every coordinate of its positive support. The unweighted rectangular bound follows by using all-one weights. The weighted theorem has exact finite certificates with independent implementations. It has not been formalized in Lean or given a dedicated priority audit.

Gowers and Long introduced the relevant cuboid functional in §3.2. Its \(\tfrac12\)-power sum, with axis interval lengths given by squared weights, is this weighted sum. Their Lemma 3.3 converts a weighted counterexample into a finite counterexample. The weighted inequality here concerns the four-label class. [Gowers–Long, §§3.2–3.3](https://arxiv.org/html/1609.08688v2)

## A color partition on every chronological path

Follow the edges along a simple incidence path. A label cannot repeat at distance one or two, by the two-lane restriction. A repeat at distance one would give equality in two coordinates. A repeat at distance two would give the same label on two neighbors of the middle edge, one along its row and one along its column.

Call a position \(i\) where the labels of \(e_i\) and \(e_{i+3}\) agree a repeat position. All repeat positions have the same parity. For otherwise two consecutive repeat positions have different parity. Restrict to their span and reindex so the first is 0 and the second is \(d>0\) odd. The word then starts \(a,b,c,a\) with distinct \(a,b,c\). Until the last repeat, every intervening window of four edges consists of four distinct labels and hence fixes the fourth label uniquely. The middle, indexed \(1,\ldots,d+2\), is a prefix of the periodic word
\[
b,c,a,h,b,c,a,h,\ldots,
\]
where \(h\) is the remaining label. The final edge, indexed \(d+3\), repeats the label at index \(d\).

The [exact state certificate](TRANSFER_CERT.json) excludes this family for every positive odd \(d\), as follows.

- Check \(d=1,3\) by direct permutations of row and column ranks, for all 24 assignments of \(a,b,c,h\) to ordered labels.
- For \(d\ge5\), initialize from every chronological realization of the eight-edge prefix. The first edge can be taken to share its row with the second by swapping the axes. The incidence edge at index \(i\) then uses abstract row \(\lfloor i/2\rfloor\) and column \(\lfloor(i+1)/2\rfloor\). The ranks within each axis can occur in any order, so direct permutations cover all words.
- A state retains the first four edges and the last four. Compress each set of ranks in order. The next edge shares exactly one axis rank with the previous edge, alternating the axis. Its other rank is new, and all strictly ordered insertions among the retained ranks are checked. Retain only comparable configurations with a single chronology. For a periodic continuation discard the oldest edge among the moving four. This construction overapproximates possible prefixes, since it drops earlier constraints. It has no false negative for an actual path.
- When the next index \(n\) is even, test a terminal edge of the label from index \(n-3\), corresponding to \(d\) odd. No state accepts one. For every label order the state set becomes empty or repeats at the same phase \(n\bmod 4\), with the first recurrence by phase 17. The rule depends only on that phase, the state and the fixed ordered assignment of labels, so the check applies to every later phase.

The generator uses rank filters and inserts the new point in the chronological order. The independent checker uses unfiltered initial rank permutations, and tests each transition by topological deletion. Both exactly match the retained rank orderings and terminal tests. There are 24 ordered assignments, 10 nonempty eight-edge initializations, and 270 recorded states across phases and assignments. [Generator](defect_transfer.py) · [Independent checker](verify_transfer.py)

For each join \(i\) between consecutive edges, define its complementary-pair class as the unordered partition of the four labels into the pair used at the join and its complement. Consecutive joins have distinct classes because three consecutive labels are distinct. The classes at \(i\) and \(i+2\) agree precisely when the four intervening labels are all different. Therefore at least one parity of joins has constant class. Its partition into two label pairs has same-pair joins on this parity, and opposite-pair joins on the other. A path with at most one join admits such a choice directly.

Orient the two incidence axes so same-pair joins occur at columns. Each column uses at most one label pair, and each row has at most one edge of either pair. Consequently, the columns for one pair have disjoint row supports, and their lengths are bounded by the Euclidean norm of that pair's weights. Decompose the input vector into these two sets of columns, apply the triangle inequality and then Cauchy–Schwarz across the two terms. This proves the desired weighted bound for every path.

## Using the structural classification

The width-four incidence proof gives trees and isolated cycles. The degree restriction, isolation of two degree-three vertices at distance two, and the excluded trees in the prior rectangular argument give the following tree list. A tree is a path, a degree-four star, a tripod with arm lengths \((1,1,n)\), one of the six bounded tripods listed below, or two degree-three centers joined by a path with four single-edge leaves at its ends. This follows from the [rectangular proof](../../round3/lean-upper/TREE_SPECTRUM.md). Two seven-edge exclusions suffice here. The earlier rectangle checker excludes \(T(2,2,3)\), and the tripod checks below exclude \(T(1,2,4)\). Together these give the list of one-center trees by sorting the arm lengths. Three or more branch vertices yield a branch vertex with two arms of length at least four, by extending the two paths to nearby branches, so contain \(T(1,2,4)\). A pair of branch vertices has either distance two and is isolated, or distance at least three. In the latter case an extended arm, the connecting arm continuing beyond the second branch, and the remaining short arm again contain \(T(1,2,4)\). A degree-four star is handled by its single row or column, whose labels are distinct. Isolated cycles carry the alternating group structure of the [earlier cycle proof](../../round3/wider/REPORT.md).

For a tripod of arm lengths \((1,1,n)\), call the two leaf labels \(a,b\). If \(n=1\), the star bound applies. For \(n\ge2\), the first two stem labels \(c,d\) are the complement of \(\{a,b\}\) by the two-lane restriction. If \(n\ge3\), the third stem label is one of \(a,b\). Choose the matching leaf to form a path through the stem, giving a repeat beginning at 0. Every other repeat begins at even parity. Thus the odd join classes are all that of \(\{c,d\}\), and this partition also works if the other leaf is used. It works immediately when \(n=2\). Collapse the two leaf edges to a single edge of weight \(\sqrt{u_a^2+u_b^2}\) in their group. Their columns were scalar multiples of the same basis vector and are exactly equivalent for the norm to this effective edge. The resulting path has the same group argument and its effective single-leaf column has the permitted pair norm.

For two centers at distance \(s\), let the connecting edges in order be \(e_1,\ldots,e_s\). If \(s=2\), both pairs of leaf labels complement the pair of connecting labels, by the two-lane restriction. Collapse them on their shared axis and use the group argument. If \(s\ge3\), choose the first leaf edge with the same label as \(e_3\) and the final leaf edge with the same label as \(e_{s-2}\). They exist since the left leaf labels complement the first two connecting labels, and the right leaf labels complement the last two. The resulting path, indexed \(0,\ldots,s+1\), has repeats at 0 and \(s-2\). Thus \(s\) is even. All odd join classes agree with that of \(e_1,e_2\), including the class of \(e_{s-1},e_s\). Both groups of leaves complement this same pair, and their centers are both rows in the cross-pair orientation. Collapse both leaf pairs and apply the group argument.

On each realizable two-center tree, the norm bound is attained for every positive choice of the four weights. In the collapsed incidence matrix both end columns are effective leaf columns. Every column in a pair group has Euclidean norm exactly that group's norm \(g_i\), and each group meets every row exactly once. Give the first row positive mass. Each degree-two column fixes the ratio of the masses on its two incident rows as the ratio of their positive edge weights. The degree-two columns link consecutive rows in a path, so these constraints successively determine a positive row vector \(w\). The restriction of \(w\) to each column support is a scalar multiple of that column. Therefore, there is a vector \(v_i\) with \(A_i v_i=w\). Orthogonality of the group columns gives \(\|v_i\|=\|w\|/g_i\). The vector with group blocks \(g_i^2v_i\) attains the bound by direct substitution. Continuity covers zero weights, and a degree-four star also attains the bound for all weights.

## The six bounded tripods

It remains to handle \(T(1,2,j)\) for \(2\le j\le5\), \(T(1,3,3)\) and \(T(2,2,2)\). The exact chronological label counts of these six shapes are respectively \(16,8,0,0,8,12\), with indexed arms and the center assigned to one axis. Axis exchange covers the other orientation. Enumerate labelings using pairwise two-lane restrictions, then all compatible rank orders. The independent verifier enumerates all label assignments and all orders, filters the necessary equality comparisons and uses topological deletion.

For each realized ordered labeling, take the symmetric bipartite weighted adjacency \(W\) and let \(S_0=x_1+\cdots+x_4\), where \(x_i=u_i^2\). For a principal subgraph \(H\) with \(t\) vertices, substituting \(\lambda=\sqrt{S_0}\) in its characteristic determinant and removing a factor \(\lambda\) if \(t\) is odd gives
\[
 \sum_{M \text{ matching of }H} (-1)^{|M|}
 S_0^{\lfloor t/2\rfloor-|M|}\prod_{e\in M}x_{\operatorname{label}(e)}.
\]
A determinant permutation on a forest can contain fixed points and edge transpositions, with no longer cycle. The coefficient expansion has no negative entry for any of the 5,588 nonempty principal subsets checked. The independent implementation rederives each determinant by removing a leaf and using the recurrence \(\lambda\det(H-v)-x_{\operatorname{label}(vw)}\det(H-\{v,w\})\), or just the first term for an isolated vertex. Each polynomial is therefore nonnegative for nonnegative squared weights. The criterion of all principal minors gives \(\sqrt{S_0}I-W\succeq0\). Its largest adjacency eigenvalue is the bipartite matrix norm, proving the bound for the bounded tripods. Zero weights are covered by the same argument. [First checker](finite_weighted_tripods.py) · [Second checker](verify_tripods.py)

The component matrices use disjoint row and column sets, so the overall bound follows from the component bounds.

## Reproduction

Run the four commands below with Python 3.10 or newer. They require no third-party packages.

    python3 defect_transfer.py
    python3 verify_transfer.py
    python3 finite_weighted_tripods.py
    python3 verify_tripods.py

The generator writes the deterministic TRANSFER_CERT.json. The two independent checkers use different chronology tests and the tripod arithmetic uses two determinant algorithms. The separately verified five-shape incidence structure is required, but no SAT solver is required in this weighted step.
