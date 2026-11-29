# Forbidden branch configurations in trees

The two Lean modules isolate the graph-theoretic step in the width-four
rectangular inequality. A branch is a vertex with three distinct neighbors.
A forest with no adjacent branches and no embedded copy of either
seven-edge shape has at most two branches per component.

- TreeTripod.lean proves **tripod124_of_three_branches**. If distinct
  branch vertices in the component are at distance at least three, take
  an \(a\)-to-\(b\) path between two branches. The path from a third branch
  first meets this path at a center. This center is either one of the
  original branches or has three directions toward them. At least two
  paths from the center to branches are therefore disjoint away from the
  center and have length at least three. Extend one path by one edge at its
  last branch and use the third incident direction at the center. Acyclicity
  rules out any coincidence, giving the \(1,2,4\) tripod.
- CloseBranches.lean proves **extendedDoubleStar_of_close_pair** and
  **no_three_branches**. When two branches have distance two, choose their
  length-two path. The first intersection of the third branch's path with
  this path is one of the endpoints. A middle intersection would give a
  branch adjacent to at least one of the original branches. The path to
  the third branch starts the extended two-edge arm at the endpoint.
  The other leaf edges can be chosen at the two centers. Acyclicity makes
  their endpoints distinct from each other and from the main path.
  This gives the extended double star even if the degree is larger than
  three.

Both conclusions use injective maps from Fin 8 with seven adjacency
conditions. For the tripod the two bipartition sides are (0,3,5,7) and
(1,2,4,6). For the extended double star they are (0,2,5) and
(1,3,4,6,7). Exchange the bipartition sides when the embedded center
lies on the other side.

A clean build against Lean 4.33.1 and the pinned Formal Conjectures Mathlib is
reproducible with **bash verify.sh /path/to/formal-conjectures**. Each kernel
theorem depends on propext, Classical.choice, and Quot.sound. The
graph-theoretic proof assumes the two configurations are forbidden.
The separate incidence bridge and finite shape certificates prove these
assumptions for width-four chronological sequences.
