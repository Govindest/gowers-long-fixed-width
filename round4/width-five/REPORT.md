# Width-five density from short core neighborhoods

For all nonnegative integer sides,
\[
F(5,b,c)\le \left\lfloor\frac98(b+c)\right\rfloor,
\qquad
\frac{24}{11}\le\alpha_5\le\frac94.
\]
The new upper bound is computer-assisted. It is independently RUP-checked and has not been formalized in Lean. The exact coefficient remains open in this argument.

## Mathematical reduction

Represent each point by a row–column incidence edge carrying its first-coordinate label. The incidence graph is simple. Labels at one vertex are distinct. For each edge \(uv\), a label other than the edge's own cannot occur both at \(u\) and at \(v\): if it is larger than the central label, the two putative occurrences have increasing ranks in opposite axes, and if it is smaller they have decreasing ranks in opposite axes. Thus \(\deg u+\deg v\le 6\).

The 2-core has degree at most three by the argument in [the previous report](../../round3/wider/REPORT.md). Briefly, a vertex of degree five has leaf neighbors, and a row of degree four with incident labels \(a_1<a_2<a_3<a_4\) would meet increasing columns \(z_1<z_2<z_3<z_4\). Each column must also have the remaining label \(d\), at strictly increasing rows \(u_1<u_2<u_3<u_4\) by the equal-label order. If \(d\) were interior, some earlier \(u_i\) would be above the initial row while some later \(u_j\) was below it, by comparison at the columns. Reverse all orders if needed to take \(d=5\). A further edge at \(u_1\) then has smaller label than its \(d\)-edge, hence column smaller than \(z_1\). In that label's lane the original row has a weakly larger column, contradicting comparability.

A core component without degree-three vertices is a cycle. In any other core component, follow each of the three incident edges at a degree-three vertex through consecutive degree-two vertices until the next degree-three vertex. This yields three positive path lengths at every degree-three vertex. A path may return to its start, in which case it accounts for two of the lengths there. Such a loop has length at least four in the original simple bipartite graph. Thus if the sum of the three lengths is at most eight, they are three paths with other endpoints. They have pairwise disjoint interiors. The other endpoints may coincide with each other. Coincident endpoints must have compatible parities of their path lengths.

**Finite exclusion.** No vertex can have three such lengths of sum at most eight. The verified enumeration below covers all 16 sorted positive triples of lengths of sum at most eight with 752 local shapes in total. This version includes the profiles starting with two length-one paths and does not require a separate short-pair classification.

Write \(m\) for the number of edges and \(v_3\) for the number of degree-three vertices in the core. Every edge of a component with degree-three vertices belongs to one maximal path. Summing the three incident lengths over all degree-three vertices counts each path length twice. Cycle components only increase \(m\). It follows that \(2m\ge 9v_3\). Since \(2m=2v+v_3\), the core edge density is at most \(9/8\). Adding back the deleted vertices restores at most one edge per vertex. There are at most \(b+c\) occupied projected vertices, proving the claim on \(F(5,b,c)\). The lower bound \(\alpha_5\ge24/11\) comes from a 12-edge \((4,4,4)\)-theta on \(5+6\) projected ranks and its transpose. [Explicit witness](../../round3/wider/theta-through19.jsonl)

Counting restrictions to five-label subsets extends this to
\[
F(k,b,c)\le \frac{9k}{40}(b+c),\qquad \alpha_k\le\frac{9k}{20}\quad(k\ge5).
\]

## Completeness of the local enumeration

The finite graph certificate follows four steps. Each step forgets irrelevant coordinates or edges and preserves existence of a chronological realization.

1. Fix one of the 16 sorted triples of lengths. The starting vertex is shared. Enumerate all set partitions of the three other endpoint symbols, allowing a merger only when the lengths have equal parity. Make all interior vertices of the three paths fresh. Discard a repeated edge, since two different length-one paths cannot end at the same vertex in a simple graph.
2. Bring every distinct peripheral branch up to degree three by adding all its remaining edges. Such edges may connect two existing branch vertices with free degree and opposite bipartition. Otherwise they can end at a previously named external vertex or at a fresh vertex. Permit any external endpoint sharing that keeps degree at most three. Internal path vertices have both edges already and the central branch has all three.
3. Every external vertex of degree one in the selected graph still has an additional edge in the actual core. Choose one such edge per vertex. The chosen edges that are shared by two such vertices form a matching. In the abstract certificate retain these shared edges explicitly. For any other chosen edge give its opposite endpoint a fresh symbol, because equality with another vertex is unnecessary at that end. This may split projected rank ties. Given the chronological sequence of the selected points, choose a linear refinement of its row rank ties and of its column rank ties that realizes the split, retaining every equality specified by an unsplit symbol. Every pair already had two strict comparisons in the required direction, so the refinement preserves chronology.
4. Independently rank the remaining rows and columns and assign each edge a label in \([5]\). The total orders of rows, columns and point indices and the label choices give a direct CNF. For each pair of points and its chronological direction the three coordinate comparisons must have at least two truths, encoded by the three pairwise disjunctions. A point at \(u,v\) has exactly the incidence coordinates represented by the graph. Thus the CNF is satisfiable exactly when the graph is realizable.

The pruning uses only simplicity, bipartiteness, the degrees in an actual core and the possibility of splitting irrelevant ties. In particular non-induced edge embeddings suffice.

## Reproduction and certificate scope

Use Python 3.10 or newer from this directory. The default CaDiCaL is the one shipped with Lean 4.33.1. Its path can be overridden.

    python3 verify_small_neighborhoods.py

[The graph generator](core_neighborhoods.py) and [CNF generator](../../round2/cycle-automaton/tree_sat.py) are deterministic. The [log](checked-small-neighborhoods.jsonl) records 752 refutations and 992,026 independently replayed derived clauses, with per-profile CNF and LRAT digests. The [independent RUP checker](check_rup.py) plays every positive hint as a unit assignment after assuming the new clause false, and requires a contradiction at each addition. It accepts only after a derived empty clause. Thus the SAT solver's outcome alone is insufficient to pass verification.

The next possible ordinary profile is \((3,3,3)\). It has one surviving abstract neighborhood among the 35 checked shapes. The [additional shell](next-shell-333.jsonl) has a verified chronological realization when all six extended arms remain disjoint, but the witness still has leaves, so it neither realizes a full core nor disproves an improved global density bound.
