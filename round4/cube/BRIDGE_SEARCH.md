# Fifth-label bridges between extremal width-four components

Take two disjoint connected width-four components whose unweighted incidence norm is exactly two. Give the old four labels weights \(1/2\). Each component then has norm one with positive left and right singular vectors. Give both components equal positive mass using the direct sums, divided by \(\sqrt2\), of their unit left and right vectors. These two unit vectors \(v,w\) attain the value one on the union.

If a chronological extra point used a fifth label to join an existing row of one component to an existing column of the other, assign positive weight \(\eta\) to the new label. The ratio of the weighted sum to the product of vector norms becomes
\[
\frac{1+\eta v_yw_z}{\sqrt{1+\eta^2}}>1
\]
for small enough \(\eta\), since \(v_yw_z>0\). This would yield a genuine cube counterexample by the usual entropy and finite-product reduction.

The [bounded SAT search](bridge_search.py) tests all listed pairs of six possible tight components: a four-edge star, a four-cycle, two-center trees at distance two or four, and tripods with lengths \((2,2,2)\) or \((1,3,3)\). Both projected-axis orientations are considered. The chosen bridge label is forced different from all original labels, with the other edges restricted to its complement. Simultaneous reversal of all rank orders makes it enough to test three of the five ranks of the new label. All 2,574 checked instances were UNSAT. [Recorded run](BRIDGE_SEARCH.log)

These small negative results use a SAT solver without a separately checked refutation trace. The bridge possibility for larger tight components and other weighted mechanisms remains open.
