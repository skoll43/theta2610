#!/usr/bin/env bash
# Run from the project root with the LEAN_PATH from the continuous build.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo 'Uso: bash tests/check_lrat_batch.sh .lake/d2/rot1-with-cuts.cnf' >&2
  exit 2
fi
if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 65536 )); then
  ulimit -s 65536
fi
export LEAN_NUM_THREADS=1
out=.lake/d2/lrat-batch
mkdir -p "$out"
python3 -B tests/rot1_six.py | cmp - Continuous/LSix.lean
python3 -B tests/check_lrat_batch.py "$1" --pending "$out/pendientes.csv" | tee "$out/cli.log"
cmp tests/audit-lrat/pendientes.csv "$out/pendientes.csv"
lean -j1 -DwarningAsError=true --root=tests --run tests/CheckLIndex.lean "$1" "$out/pendientes.csv" | tee "$out/indices.log"
