#!/usr/bin/env bash
set -euo pipefail

audit_dir=$(cd -- "$(dirname -- "$0")" && pwd)
snapshot_dir=${1:?usage: reproduce.sh PATH_TO_SNAPSHOT}
snapshot_dir=$(cd -- "$snapshot_dir" && pwd)
fc_dir=${OMA_FC:-$HOME/MathLab/open-math-agents1/.oma/formal-conjectures}
export PATH="$HOME/.elan/bin:$PATH"

build_dir=$(mktemp -d "${TMPDIR:-/tmp}/gowers-independent-build.XXXXXXXX")
trap 'rm -rf "$build_dir"' EXIT
(cd "$snapshot_dir" && shasum -a 256 -c "$audit_dir/SHA256SUMS")
cd "$fc_dir"
git rev-parse HEAD
lake env lean --version
pinned_module=FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples
git diff --quiet HEAD -- "$pinned_module.lean"
mkdir -p "$build_dir/$(dirname "$pinned_module")"
lake env lean -o "$build_dir/$pinned_module.olean" "$pinned_module.lean"
lean_path="$build_dir:$(lake env printenv LEAN_PATH)"

modules=(
  'round2/lean/WidthThree'
  'round3/lean-lower/WidthFourLower'
  'round3/lean-parity/WidthFourDescent'
  'round3/lean-parity/WidthFourCore'
  'round3/lean-upper/WidthFourAdditive'
  'round3/lean-upper/WidthFourUpper'
  'round3/lean-upper/WidthFour'
)
for module in "${modules[@]}"; do
  source_dir="$snapshot_dir/$(dirname "$module")"
  name=$(basename "$module")
  lake env env LEAN_PATH="$lean_path" lean --root="$source_dir" \
    -o "$build_dir/$name.olean" "$source_dir/$name.lean"
done
lake env env LEAN_PATH="$lean_path" lean --root="$audit_dir" "$audit_dir/Audit.lean"
