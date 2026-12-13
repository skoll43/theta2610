#!/bin/bash
# Run in the Lean project root with a new output directory and CaDiCaL path.
set -euo pipefail
[[ $# -eq 2 ]] || { echo "usage: bash reproduce.sh OUT CADICAL_PATH" >&2; exit 2; }
export THETA_ROOT="$PWD" LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd -P)
export THETA_CADICAL
THETA_CADICAL=$(realpath -e "$2")
[[ -x "$THETA_CADICAL" && -x .lake/build/bin/lrat_check_fast ]]
sha256sum --check "$here/inputs.sha256"
printf '%s  %s\n' '2a0137451efde370d67b88aec26f1e902870f095b1204b07049a103bc6bbd647' "$THETA_CADICAL" | sha256sum --check -
mkdir -- "$1"
out=$(cd "$1" && pwd -P)
cd "$out"
python3 -B "$here/base.py" 97 117 | tee init.log
python3 -B "$here/reduce.py" 97 117 24 | tee shrink.log
python3 -B "$here/pack.py" 97-117 best | tee share.log
python3 -B "$here/minimal.py" 97-117/shared1.lrat | tee minimal.log
grep -Fx 'strict filter failures 0 []' minimal.log
sha256sum --check "$here/results.sha256"
cd "$THETA_ROOT"
python3 -B "$THETA_ROOT/tests/b_pair.py" --proof "$out/97-117/minimal/final.lrat" --out "$out/reprojected" | tee "$out/reproject.log"
