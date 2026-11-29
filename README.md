# Fixed-width bounds for two-increasing sequences

[Research manuscript (PDF)](round4/manuscript/fixed_width.pdf) · [LaTeX](round4/manuscript/fixed_width.tex) · [Reproduction](REPRODUCE.md) · [Priority audit](round4/priority/PRIORITY_FOLLOWUP.md)

Let \(F(k,b,c)\) be the maximum length of a list of triples in \([k]\times[b]\times[c]\) such that every earlier triple is smaller in at least two coordinates than every later triple. This repository accompanies Govind Ramanan's manuscript.

| Result | Verification |
| --- | --- |
| \(F(3,n,n)=\lfloor8n/5\rfloor\) | Lean |
| \(F(4,n,n)=2n-(n\bmod2)\) and \(F(4,b,c)\le b+c\) | Lean, independent rebuild |
| \(F(4,b,c)^2\le4bc\) for all sides | Lean, independent clean rebuild |
| Weighted width-four inequality and its rectangular equality cases | Mathematical proof and exact independently implemented certificates |
| \(F(5,b,c)\le\lfloor10(b+c)/9\rfloor\) and \(24/11\le\alpha_5\le20/9\) | Mathematical reduction and independently replayed LRAT refutations |
| Local comparable-set relaxation with cubical exponent above \(1.5157\) | Mathematical closure and amplification, with kernel-checked seed and factorial certificates |

The [width-five note](round4/width-five/BOUNDED_KERNELS.md) gives more exact finite values. The exact width-five asymptotic coefficient and the full cube conjecture remain open.

Loh and Gowers–Long originated the framework and basic constructions. The ten-point comparable support and its qualitative amplification appear in Gowers and Long. The local relaxation result tracks additional support exclusions under products. Priority for the fixed-width formulas remains provisional because the underlying 2022 conference materials were unavailable.

Govind Ramanan directed the research and is responsible for the manuscript. Codex and specialized subagents contributed proof development, formalization, computation and source audits. Claude Opus independently reviewed the weighted width-four path and tripod certificates and the width-five discharging arithmetic. [Verification scope](VERIFICATION.md)

Software is supplied under the Apache License 2.0. The manuscript is supplied for reading and citation.
