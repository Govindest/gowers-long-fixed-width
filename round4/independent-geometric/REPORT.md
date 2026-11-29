# Independent Lean audit of the width-four geometric bound

**Result: PASS.** The complete clean snapshot verification exited zero
after 187.84 seconds. The main theorem has exactly the standard
transitive axiom dependencies propext, Classical.choice, and Quot.sound.
Neither sorryAx nor ofReduceBool occurs in the active proof audits. Six
warnings about unresolved conjecture placeholders appear only when
compiling the pinned upstream statement. They do not affect any audited
research result. Two local style-only warnings concern simplification
of list-length casts.

## Scope

The review concerns the final declaration in
[WidthFourGeometric.lean](../lean/WidthFourGeometric.lean):

      theorem GowersLongWidthFour.widthFour_geometric (b c : ℕ) :
          rectangularMaximalLength 4 b c ^ 2 ≤ 4*b*c

This states the inequality for every pair of natural side lengths with no
additional hypotheses. The definition of rectangularMaximalLength takes the
supremum over lengths of lists in the positive integer box, subject to the
original Formal Conjectures IsIncreasing₂ predicate. This predicate is
List.Pairwise for the relation that compares strictly in two distinct
coordinates. The matching list-level declaration checks the same inequality
before taking the supremum. The empty list makes the set of lengths nonempty,
the additive width-four bound makes it bounded, and unfolding sSup uses an
attained maximum by Nat.sSup_mem.

The endpoints are included. For b=0 or c=0 the box contains no triple, so the
only admitted list is empty and the extremum is zero. The general inequality
also forces that value at each zero side. The theorem uses inclusive 1-to-b
and 1-to-c coordinate bounds.

## Proof-linkage review

The forbidden finite patterns are the seven-edge T(1,2,4) tripod and the
extended double star P2+. The search uses ordinals 0 through 3 as labels,
where the lifting subtracts one from the positive labels 1 through 4.
Absolute row and column ranks are compressed by separate strict order
equivalences. Actual list indices identify the chronology, which entails
pairwise comparability and rules out directed majority triangles.

TreePatternBridge gives the correspondence on eight vertices between the
abstract graph configurations and the explicit tested cells. The proof
handles both possible orientations of that bipartition and restricts to
any subset of indices of the chronological list. The final
connectedBranchBound_of_list calls both noTripod124_occupied and
noExtendedDoubleStar_occupied in the abstract no_three_branches theorem.
It also uses the endpoint-degree condition obtained from incidence fibers.
The remainder handles cycle components, degree-four stars and other trees
by finite graph counting and the geometric-mean inequality under addition
of components. No separate spectral or LRAT assumptions occur in the
formal geometric theorem.

## Reproduction

I copied the exact active Lean sources, toolchain file and verification
script from the staged release to a fresh temporary snapshot, hashed all
27 files and matched the hashes back against the release files. I ran
the script from the copied snapshot while using the installed pinned
library dependencies. Fresh project objects went into the verifier's
private temporary directory. The upstream statement file matched the
Git blob at its pinned commit and the Mathlib source tree was clean.

- Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
- Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53
- Mathlib 0df444a360eaa60ab8c11dca51a86af692955474
- Formal Conjectures statement SHA-256 e706aa7627d8aa14aa199026cbb7288a047221c3bd19e02e4c4a342625cae926

See [the complete log](INDEPENDENT_BUILD.log) and
[the cryptographic manifest](SHA256SUMS).
