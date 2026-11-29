#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
fc=$1
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export PATH="$HOME/.elan/bin:$PATH"
cd "$fc"
lake env lean --root="$root" -o "$build/TreeTripod.olean" "$root/TreeTripod.lean"
lean_path=$(lake env printenv LEAN_PATH)
lake env env LEAN_PATH="$build:$lean_path" lean --root="$root" \
  -o "$build/CloseBranches.olean" "$root/CloseBranches.lean"
