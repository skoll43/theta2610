#!/usr/bin/env bash
# Use the LEAN_PATH exported by Continuous/check.sh or the Schönflies build.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo 'Uso: bash tests/check_triangle.sh .lake/d2/rot1-with-cuts.cnf' >&2
  exit 2
fi
if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 65536 )); then
  ulimit -s 65536
fi
export LEAN_NUM_THREADS=1
cnf=$1
src=tests/theta2610/rot1
out=.lake/d2/triangles
mkdir -p "$out"
gzip -dc "$src/rot1.tri.gz" > "$out/original.tri"
gzip -dc "$src/theta2610_master_cuts_FINAL_119449.txt.gz" > "$out/cuts.txt"
python3 -B tests/rot1_unit.py "$cnf" "$out/units" --checker .lake/build/bin/lrat_check_fast | tee "$out/units.log"
python3 -B tests/rot1_core.py "$cnf" "$out/units" "$out/TCoreData.lean"
cmp Continuous/TCoreData.lean "$out/TCoreData.lean"
lean -j1 -DwarningAsError=true --root=tests --run tests/CheckTGraphs.lean \
  "$out/original.tri" "$out/lean-rot1.tri" | tee "$out/tri.log"
cmp "$out/original.tri" "$out/lean-rot1.tri"
lean -j1 -DwarningAsError=true --root=tests --run tests/CheckTCutBatch.lean \
  "$out/cuts.txt" "$out/cuts.dimacs" "$cnf" "$out/units" 2>&1 | tee "$out/batch.log"
tail -n 119449 "$cnf" | cmp - "$out/cuts.dimacs"
sha256sum "$out/lean-rot1.tri" "$out/cuts.dimacs" "$cnf" | tee "$out/digests.log"
