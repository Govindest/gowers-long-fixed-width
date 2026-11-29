#!/usr/bin/env bash
set -euo pipefail

proof_dir=$(cd -- "$(dirname -- "$0")" && pwd)
round_dir=$(dirname "$proof_dir")
width_three_dir="$round_dir/../round2/lean"
fc_dir=${OMA_FC:-$HOME/MathLab/open-math-agents1/.oma/formal-conjectures}
export PATH="$HOME/.elan/bin:$PATH"

build_dir=$(mktemp -d "${TMPDIR:-/tmp}/gowers-width-four.XXXXXXXX")
trap 'rm -rf "$build_dir"' EXIT
cd "$fc_dir"
module=FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples
mkdir -p "$build_dir/$(dirname "$module")"
lake env lean -o "$build_dir/$module.olean" "$module.lean"
lean_path="$build_dir:$(lake env printenv LEAN_PATH)"

compile() {
  local source_dir=$1
  local module=$2
  lake env env LEAN_PATH="$lean_path" lean --root="$source_dir" \
    -o "$build_dir/$module.olean" "$source_dir/$module.lean"
}

compile "$width_three_dir" WidthThree
compile "$round_dir/lean-lower" WidthFourLower
compile "$round_dir/lean-parity" WidthFourDescent
compile "$round_dir/lean-parity" WidthFourCore
compile "$proof_dir" WidthFourAdditive
compile "$proof_dir" WidthFourUpper
audit=$(compile "$proof_dir" WidthFour)
printf '%s\n' "$audit"
for theorem in widthFour_rectangular_upper widthFour_exact; do
  grep -Fxq "'GowersLongWidthFour.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$audit"
done
