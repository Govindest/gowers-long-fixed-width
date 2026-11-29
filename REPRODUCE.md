# Reproduction

## Lean

Use Lean 4.33.1, Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its pinned Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

Pass the existing Formal Conjectures checkout to the verifier.

```sh
bash scripts/verify-lean.sh /absolute/path/to/formal-conjectures
```

For a fresh setup, run the following from the repository root.

```sh
mkdir -p .deps
git clone https://github.com/google-deepmind/formal-conjectures .deps/formal-conjectures
git -C .deps/formal-conjectures checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd .deps/formal-conjectures && lake exe cache get)
bash scripts/verify-lean.sh
```

The verifier uses temporary object files. The imported problem file contains open declarations. The audited conclusions have no dependencies on their placeholder axioms.

## Exact computation

Python 3.10 or newer suffices for the width-four and relaxation checks.

```sh
bash scripts/verify-computation.sh
```

The optional width-five replay uses CaDiCaL, by default the binary bundled with Lean 4.33.1, to generate proofs. An independent checker replays their LRAT steps.

```sh
bash scripts/verify-computation.sh --width-five
```

## Manuscript

Run `tectonic round4/manuscript/fixed_width.tex` or use a standard LaTeX installation.
