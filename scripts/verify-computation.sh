#!/usr/bin/env bash
set -euo pipefail

root=$(cd -- "$(dirname -- "$0")/.." && pwd)
export PYTHONDONTWRITEBYTECODE=1

python3 "$root/round3/lean-upper/rectangular_certificate.py"
python3 "$root/round3/wider/spectral_shape_check.py"
(cd "$root/round4/cube" && python3 verify_transfer.py && python3 verify_tripods.py)
python3 "$root/round4/priority/audit_gowers_long_seed.py"

if [[ " $* " == *" --width-five "* ]]; then
  cd "$root/round4/width-five"
  python3 verify_small_neighborhoods.py
  python3 verify_discharging.py
  python3 verify_degree10.py
  python3 bounded_kernels.py --proofs
  python3 check_square_witnesses.py
fi
