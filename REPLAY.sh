#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
if command -v shasum >/dev/null; then shasum -a 256 -c SHA256SUMS.txt; else sha256sum -c SHA256SUMS.txt; fi
python3 -B -W error independent.py
python3 -B -W error oscillator.py
python3 -B -W error check_energy_upper.py
python3 -B -W error check_maximal.py
here="$(pwd)"
(cd "$MATHLIB_ROOT" && lake env lean "$here/Cylinders.lean")
if [ -n "${PC285_STATEMENT:-}" ]; then python3 -B -W error bridge.py "$PC285_STATEMENT" "$MATHLIB_ROOT"; fi
echo "REPLAY FINISHED"
