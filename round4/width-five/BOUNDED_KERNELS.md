# Bicyclic and tricyclic width-five components

A connected bipartite incidence core with no branch vertices is a single cycle. For a component with \(t>0\) degree-three vertices, its number of independent cycles is \(1+t/2\) by the handshake identity. The number \(t\) is even. The preceding proofs give a subcubic core, incident weight sums at least nine and average at least ten. A vertex of sum nine has three distinct neighbors at weight three, all of sum at least eleven. Profiles \((1,3,6)\) and \((2,3,5)\) are also excluded. [Discharging proof and certificates](DISCHARGING.md)

The bounded kernel classification establishes the following refinements.

- Every bicyclic component has at least twelve edges. On two branch vertices the cubic suppressed multigraph is three parallel edges or one joining edge and two loops. Check all possible subdivisions of these two kernels with at most eleven edges, using the previously established local restrictions.
- Every tricyclic component has at least 24 edges. There are five connected cubic multigraph kernels on four vertices, with loops and parallel edges allowed. List multisets of six pairs of vertices, count loops twice in the degrees, require connectivity and identify renamings. Use total length at most 23, the local restrictions and bipartite parity. A loop has length at least four and distinct unsubdivided edges cannot be parallel. These restrictions cover every tricyclic core.
- The suppressed-graph side conditions leave seven bicyclic and 250 tricyclic subdivisions. Every chronological CNF has been independently RUP-refuted. [Enumeration and replay](bounded_kernels.py) · [Replay log](checked-bounded-kernels.jsonl)

Consequently, every width-five core component with at most three independent cycles has at most \(12/11\) edges per vertex. One cycle has density one. With two cycles, \(m-v=1\) and \(m\ge12\); with three, \(m-v=2\) and \(m\ge24\). Adding back deleted vertices adds at most one edge per added vertex. Thus if all components in a sequence have at most three independent cycles, its length is at most \(12(b+c)/11\). The known 12-edge block attains this density.

A proof of \(\alpha_5>24/11\) now requires a component with at least four independent cycles. Equivalently, proving a uniform bound \(m\ge 12(m-v)\) for those components would settle \(\alpha_5=24/11\). The finite result does not assume a bound on the maximum size of a core component.

## Exact finite square cases

The bounded kernel classification yields \(F(5,b,c)\le\lfloor12(b+c)/11\rfloor\) whenever \(b+c\le26\). Indeed, a core component with \(m-v\ge3\) needs at least 27 vertices by the earlier \(m\le10v/9\). There is also a bound \(F(5,b,c)\le b+c+3=\lfloor12(b+c)/11\rfloor\) at total \(b+c\in\{33,34,35\}\), since the sum of the excesses \(m-v\) in all cores is at most \(\lfloor(b+c)/9\rfloor\).

Thus
\[
 F(5,n,n)=\left\lfloor\frac{24n}{11}\right\rfloor
 \quad\text{for }n=0,\ 2\le n\le 13,\text{ and }n=17.
\]
Of course \(F(5,1,1)=1\). The earlier exact computations supply witnesses through \(n=11\). To reach \(n=12\), join two \(5\times6\times6\) length-13 theta blocks. To reach \(n=13\), add the width-four \(2\times2\), length-four block to the \(n=11\) witness. To reach \(n=17\), join the \(n=11\) witness with the length-13 block. All concatenated blocks use successive intervals in both projected axes. [Explicit witness checks](check_square_witnesses.py)

## Reproduction

Run this after the three earlier RUP replays.

    python3 bounded_kernels.py --proofs
    python3 check_square_witnesses.py

The raw probes also found a chronological realization of a combined \((3,3,3)\)–\((3,4,4)\) neighborhood with leaves. This shows why a direct conclusion that every sum-nine neighbor has sum at least twelve would need deeper information than this one-shell completion. [Probe witnesses](joint-star-probes.jsonl)
