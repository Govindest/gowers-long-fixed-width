# Forbidden incidence embeddings

The three modules in this directory were built against the checked
forbidden-pattern certificates, the original width-four chronological-list
modules, and the tree structures. All seven declarations inspected by the
compiler use only propext, Classical.choice, and Quot.sound.
The two small closed tests in ForbiddenTrees use only propext.

ForbiddenLift compresses the two absolute rank injections to permutations.
An occupied cell chooses an actual index of the input chronological list,
so distinct selected cells have distinct times. The strict majority
relation agrees with order of those times. Subtracting one from the input
labels in [1,4] moves them to [0,3], with no change in any strict label
comparison. The sorted time ranks then witness HasOrderedLabels, the
input to the checked finite search. The swap proof exchanges the two
projected coordinates and retains labels and chronology.

PatternEmbedding checks that each finite incidence pattern lands in one
of the two orientations. Its two orientation tables are verified with
decide +kernel over all Boolean assignments to the eight vertices.
The caller can thus supply an injective adjacency-preserving map
without constructing side-preservation.

TreePatternBridge matches the eight vertex indices in Tripod124 and
ExtendedDoubleStar to the corresponding seven cells in their finite
certificates. For any index restriction a of the given list, the main
results are

- GowersLongForbiddenTrees.noTripod124_occupied hs hb a
- GowersLongForbiddenTrees.noExtendedDoubleStar_occupied hs hb a

These declarations establish the two forbidden-subtree claims for the
actual list incidence graph and all occupied restrictions. The separate
tree classification and counting layers give the application to the
full rectangular bound.

Run bash ../../scripts/verify-lean.sh from this directory after building the dependency
modules at the existing Lean 4.33.1 pin. verification.log records the
compile. Its two warnings concern the style of a length-map proof. The
proof sources and the isolated build recipe are indexed by SHA256SUMS.
