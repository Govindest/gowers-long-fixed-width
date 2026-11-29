# Independent verification of the width-four extremum

I rebuilt the seven finalized Lean sources from a fresh copy with Lean 4.33.1 and the installed Mathlib at Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The supplied `verify.sh` exited zero. All 21 printed dependency lists were exactly `[propext, Classical.choice, Quot.sound]`. The verification script also has a hash in [SHA256SUMS](SHA256SUMS). All eight digests still match the shared sources as of the audit. The six warnings in that run come from existing `sorry` declarations in the pinned Formal Conjectures file. None occurs in the seven proof sources or enters the dependency list of the width-four theorems. [Clean build log](OFFICIAL_SCRIPT.log)

## Statement and endpoint alignment

The paper defines the comparison by strict inequalities in two distinct coordinates and requires it for every earlier/later pair. Lean reuses `Arxiv.«1609.08688».lt₂` and `IsIncreasing₂` from the pinned Formal Conjectures file. The latter is `List.Pairwise lt₂`. The three membership tests in `InRectangle` use closed intervals `Set.Icc 1 a`, `Set.Icc 1 b`, and `Set.Icc 1 c`. Thus the exact statement

```lean
GowersLongWidthFour.widthFour_exact (n : ℕ) :
  GowersLongWidthThree.rectangularMaximalLength 4 n n = 2*n - n % 2
```

concerns the maximum length of an ordered sequence in `[4] × [n] × [n]`. It covers every natural `n`, and its value is `2n` for even `n` and `2n-1` for odd `n`. The additive theorem gives just the upper bound `b+c` for a rectangle with arbitrary other sides. [Gowers–Long, Definitions 1.1 and 1.2](https://arxiv.org/pdf/1609.08688)

The supremum is justified by a nonempty set of attained lengths and an explicit boundedness proof. Every list is bounded by `widthFour_upper_list`. The constructed list uses a four-point block on square side two, increasing both long coordinates on concatenation, and appends a singleton on an odd residual side. For `n=0` the empty list attains zero and every nonempty list violates the box. For `n=1` a singleton attains one. At `n=4` the rectangular definition coincides with the original cube definition, giving the explicit cube example from the paper. The registered instance `Arxiv.1609.08688.maximalLength_four` is already marked solved by Genbox. [LeftToSolve desk](https://lefttosolve.com/p/Arxiv.1609.08688.maximalLength_four)

## Structural proof audit

- The incidence reduction uses set fibers on actual list indices. The rank maps inherit the full ordered-list condition. Distinct list indices inject into points and every strict majority comparison advances the index. Taking an arbitrary subset of points preserves the chronology used to exclude directed triangles.
- The proof of the additive bound begins with injectivity of the label map on the union of two incident fibers. Each occupied rank with no leaf must then have degree two. Three incident labels force the opposite width label into each neighbor and their extremal ranks force a common-label inversion. Strong induction removing singleton fibers compares the number of points with the sum of the occupied rank counts.
- A normalized switch would give a repeatable sequence of transitions (3,4,2,1,3) through the two fiber types. The strict majority triangles and uniqueness of the distinguished column exclude both sides of the necessary comparisons. The transition strictly preserves the ordering of the starting coordinate and sends the initial point to a smaller one. The `Nat.find` argument uses the least starting rank that decreases. It requires neither global uniqueness of the transition nor a finite-rank table.
- The bridge forms a Core using the actual two points in each occupied row and column. Absence of a switch yields one mixed and one homogeneous incidence at every point. Isolation rules out extra points touching a core. Equality in the additive bound therefore forces two-regularity of the whole incidence support. The oriented partition splits it into fiber-closed parts. Within one orientation each row contains exactly one low point and each low column contains two. In the swapped orientation the two support counts agree. The sum of the row counts is even, so an odd square side cannot realize the additive bound.

The genuine chronology input appears in the switch and isolation arguments. A direct source inspection found no application of `sorry`, `admit`, `native_decide`, or custom `axiom` in the audited seven files. Small `decide` goals concern explicit finite data such as the lower-bound block and coordinate cases. The proof of the universal upper bound uses symbolic arguments.

## Reproduction

```sh
bash round3/independent-width-four/reproduce.sh .
```

Run from the Gowers–Long state directory or pass a snapshot directory with the layout recorded in `SHA256SUMS`. Set `OMA_FC` to the existing pinned Formal Conjectures directory if it differs from the default. The script uses fresh temporary object files and leaves the shared build artifacts unchanged. `Audit.lean` separately instantiates exact attainment, the only possible list at side zero, the values at sides zero and one, and the comparison with the original cube endpoint at four.

The independent reproduction command also exited zero. All five supplementary claims have the same three permitted axioms, giving 26 audited dependency lists in total. The hook file emitted a module-docstring style warning. [Independent reproduction log](INDEPENDENT_BUILD.log)
