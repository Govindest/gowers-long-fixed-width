# Independent component audit

The three component modules use the projection coordinates and the explicit chronological
width bound from the earlier Lean proof. The graph vertices are `Nat ⊕ Nat`. Left
vertices are first projected ranks and right vertices are second projected ranks.

- [IncidenceBridge.lean](IncidenceBridge.lean) builds the graph from active indices,
  identifies its subgraph indices and degrees, and checks that the indices of a
  graph cycle form a two-regular core. The previously proved core isolation gives
  closure of every cycle vertex under graph neighbors and identifies its whole
  reachable component.
- [ComponentCount.lean](ComponentCount.lean) restricts the graph to occupied ranks,
  matches every edge to a unique active index, and uses the tree edge count.
  The component split has disjoint rank images on both sides, which permits the
  geometric estimates to be summed by the separately checked rectangle arithmetic.
- [ComponentHandshake.lean](ComponentHandshake.lean) checks the cycle, degree-four
  star and subcubic tree cases. The sum of the degrees on either side is the
  number of points. In the subcubic case the degree contribution exceeds two
  only at branch vertices. With at most two of these on either side and
  `m+1=b+c`, this gives both side disparities at most three. The final declaration
  `rectangular_of_subcubic_branch_bound` states precisely the remaining structural
  assumption for this module.
- [DistanceTwoBranch.lean](DistanceTwoBranch.lean) is an independent symbolic
  proof that two degree-three vertices at distance two exclude any third branch
  from their component. First, the two rows' missing labels are one another's
  central labels. Lane order forces these labels to be consecutive. Any possible
  edge off a noncentral column then gives either a lane inversion or a directed
  majority triangle. The symbolic result also handles the transposed orientation,
  proves occupied-graph branch separation in the presence of a third branch,
  and extracts three distinct occupied branch vertices from failure of a
  per-side bound. This module offers an alternative to the extended-double-star
  finite certificate in the main integration.

A fresh copied-source kernel build of the three component modules and their listed
dependencies passed with Lean 4.33.1. Their checked declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. The build warnings arise in
unrelated open statements of the imported Formal Conjectures source. The
two reweighted arithmetic certificates in that build use only `propext`.
The later independent symbolic short-branch proof passed the kernel in the
working directory with the three standard axioms. [Component build log](IndependentComponentBuild.log)
· [Rebuild script](verify_components.sh) · [Short-branch log](DistanceTwoBranch.log)

This audit covers the modules and their conditional statements. The main
geometric-mean theorem is assembled separately using the checked incidence
shape transfers and the structural no-three-branches theorem.
