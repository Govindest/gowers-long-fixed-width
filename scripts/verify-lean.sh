#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"

root=$(cd -- "$(dirname -- "$0")/.." && pwd)
fc=$(cd -- "${1:-$root/.deps/formal-conjectures}" && pwd)
fc_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mathlib_pin=0df444a360eaa60ab8c11dca51a86af692955474
[[ $(git -C "$fc" rev-parse HEAD) == "$fc_pin" ]]
[[ $(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD) == "$mathlib_pin" ]]
cmp "$root/lean-toolchain" "$fc/lean-toolchain"

build=$(mktemp -d "${TMPDIR:-/tmp}/gowers-long-verify.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
cd "$fc"
lake env lean --version
statement=FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples
mkdir -p "$build/$(dirname -- "$statement")"
lake env lean -o "$build/$statement.olean" "$statement.lean"
lean_path="$build:$(lake env printenv LEAN_PATH)"
audit="$build/audit.log"
: > "$audit"

build_module() {
  local source_dir="$root/$1"
  local module="$2"
  lake env env LEAN_PATH="$lean_path" lean --root="$source_dir" \
    -o "$build/$module.olean" "$source_dir/$module.lean" | tee -a "$audit"
}

build_module round2/lean WidthThree
build_module round2/lean WidthThreeUpper
build_module round2/lean RelaxedSeed
build_module round3/lean-lower WidthFourLower
build_module round3/lean-parity WidthFourDescent
build_module round3/lean-parity WidthFourCore
build_module round3/lean-upper WidthFourAdditive
build_module round3/lean-upper WidthFourUpper
build_module round3/lean-upper WidthFour
build_module round4/lean RankCompression
build_module round4/lean ForbiddenTrees
build_module round4/priority ReweightedCertificate
build_module round4/lean RelaxationProduct
build_module round4/lean RectangularCounting
build_module round4/priority IncidenceBridge
build_module round4/priority ComponentCount
build_module round4/priority ComponentHandshake
build_module round4/tree-structure TreeTripod
build_module round4/tree-structure CloseBranches
build_module round4/forbidden-lift ForbiddenLift
build_module round4/forbidden-lift PatternEmbedding
build_module round4/forbidden-lift TreePatternBridge
build_module round4/lean RectangularAssembly
build_module round4/lean WidthFourBranch
build_module round4/lean WidthFourGeometric

if grep -Eq 'sorryAx|ofReduceBool|declaration uses .sorry.' "$audit"; then
  printf '%s\n' "Unexpected proof dependency" >&2
  exit 1
fi
grep -Fq "'GowersLongWidthFour.widthFour_exact' depends on axioms:" "$audit"
grep -Fq "'GowersLongWidthThree.widthThree_exact' depends on axioms:" "$audit"
grep -Fxq "'GowersLongWidthFour.widthFour_geometric' depends on axioms: [propext, Classical.choice, Quot.sound]" "$audit"
