#!/bin/bash
# Run at project root. The parent directory contains the pair reproduction scripts.
set -euo pipefail
[[ $# -eq 2 ]] || { echo "usage: bash benchmark/run.sh OUT CADICAL_PATH" >&2; exit 2; }
export THETA_ROOT="$PWD" LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd -P)
src=$(dirname "$here")
export THETA_CADICAL
THETA_CADICAL=$(realpath -e "$2")
[[ -x "$THETA_CADICAL" && -x .lake/build/bin/lrat_check_fast ]]
sha256sum --check "$src/inputs.sha256"
printf '%s  %s\n' '2a0137451efde370d67b88aec26f1e902870f095b1204b07049a103bc6bbd647' "$THETA_CADICAL" | sha256sum --check -
mkdir -- "$1"
out=$(cd "$1" && pwd -P)
cd "$out"
for a in 97 117; do
    python3 -B "$src/base.py" "$a" "$a" | tee "init-$a.log"
done
for a in 97 117; do
    python3 -B "$src/reduce.py" "$a" "$a" 24 | tee "shrink-$a.log"
    python3 -B "$src/pack.py" "$a-$a" best | tee "share-$a.log"
    python3 -B "$src/minimal.py" "$a-$a/shared1.lrat" | tee "minimal-$a.log"
    grep -Fx 'strict filter failures 0 []' "minimal-$a.log"
done
cd "$THETA_ROOT"
if [[ -n $(printenv THETA_PAIR) ]]; then
    pair="$THETA_PAIR"
    (cd "$pair" && sha256sum --check "$src/results.sha256")
else
    pair="$out/combined"
    bash "$src/reproduce.sh" "$pair" "$THETA_CADICAL"
fi
python3 -B "$here/metrics.py" "$out" "$pair"
