#!/usr/bin/env bash
set -euo pipefail

src_root="$(cd "$(dirname "$0")/../.." && pwd)"
fc="${OMA_FC:-$HOME/MathLab/open-math-agents1/.oma/formal-conjectures}"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/src" "$work/build"
export PATH="$HOME/.elan/bin:$PATH"

paths=(
  round2/lean/WidthThree.lean
  round3/lean-parity/WidthFourDescent.lean
  round3/lean-parity/WidthFourCore.lean
  round3/lean-upper/WidthFourAdditive.lean
  round3/lean-upper/WidthFourUpper.lean
  round4/lean/RectangularCounting.lean
  round4/priority/IncidenceBridge.lean
  round4/priority/ComponentCount.lean
  round4/priority/ComponentHandshake.lean
  round4/priority/ReweightedCertificate.lean
)
for rel in "${paths[@]}"; do
  cp "$src_root/$rel" "$work/src/"
done
readarray_sha() {
  while IFS= read -r rel; do shasum -a 256 "$work/src/$(basename "$rel")"; done
}
printf '%s\n' "${paths[@]}" | readarray_sha

cd "$fc"
lake env lean --version
old_lean_path="$(lake env printenv LEAN_PATH)"
fc_module="FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples"
mkdir -p "$(dirname "$work/build/$fc_module.olean")"
lake env lean --root="$fc" -o "$work/build/$fc_module.olean" "$fc/$fc_module.lean"
for rel in "${paths[@]}"; do
  base="$(basename "$rel" .lean)"
  lake env env LEAN_PATH="$work/build:$old_lean_path" lean --root="$work/src" \
    -o "$work/build/$base.olean" "$work/src/$base.lean"
done
