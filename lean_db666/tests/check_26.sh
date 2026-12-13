#!/usr/bin/env bash
# Run from the project root, after the continuous build, with LEAN_PATH set.
set -euo pipefail
[[ $# == 1 ]] || { echo 'Uso: bash tests/check_26.sh .lake/d2/rot1-with-cuts.cnf' >&2; exit 2; }
export LEAN_NUM_THREADS=1
root=$PWD
out=$(mktemp -d "${TMPDIR:-/tmp}/theta26-XXXXXXXX")
proof=tests/blocks-64/pair.lrat
audit=tests/audit-26
python3 -B tests/c_steps.py "$1" "$proof" "$out" --cnf "$out/shared.cnf"
result=$(.lake/build/bin/lrat_check_fast "$out/shared.cnf" "$proof")
echo "$result"
[[ $result == 'VERIFIED UNSAT: 604235 clauses, 7094 LRAT steps (7094 add, 0 del)' ]]
(
  cd "$out"
  lean -j1 -DwarningAsError=true --root="$root/tests" --run "$root/tests/ExportClaw.lean"
)
sed -n '324143,445550p' "$1" | cmp - "$out/rows.cnf"
python3 -B tests/c_sources.py "$out/rows.txt" "$out/signals.tsv" "$out/groups.txt" "$out"
generated=("$out"/*.lean)
for src in "${generated[@]}"; do
  cmp "$src" "Continuous/$(basename "$src")"
done
[[ ${#generated[@]} == 86 ]]
echo "${#generated[@]} fuentes regeneradas y cotejadas"
sed '/^97,/d; /^117,/d' tests/audit-23/pendientes.csv | cmp - "$audit/pendientes.csv"
sed '/^26,/d' tests/blocks-64/bloques.csv | cmp - "$audit/bloques.csv"
sed '/^97,/d; /^117,/d' tests/blocks-64/asignacion.csv | cmp - "$audit/asignacion.csv"
lean -j1 -DwarningAsError=true --root=tests tests/CheckC26Reuse.lean
lean -j1 -DwarningAsError=true --root=tests --run tests/CheckC26Index.lean "$audit/pendientes.csv" "$audit/bloques.csv"
C26_CNF="$1" lean -j1 -DwarningAsError=true --root=tests tests/CheckC26Trace.lean
python3 -B tests/c_models.py "$1" | tee "$out/modelos.txt"
cmp "$out/modelos.txt" "$audit/modelos.txt"
python3 -B tests/c_reuse.py --combined "$1" --self-test > "$out/reuso.txt"
cmp "$out/reuso.txt" "$audit/reuso.txt"
echo 'OK · certificados compartidos, proyecciones y controles negativos'
python3 -B tests/c_explore.py "$out/Bloques-63.html"
cmp "$out/Bloques-63.html" Bloques-63.html
PYTHONPATH=tests python3 -B - "$out" <<'PY'
from pathlib import Path
import sys
from c_batch import certificate
from b_pair import SOURCE
(Path(sys.argv[1])/'CheckC26Batch.lean').write_text(certificate("C26", SOURCE))
PY
cmp "$out/CheckC26Batch.lean" tests/CheckC26Batch.lean
lean -j1 -DwarningAsError=true --root=tests tests/CheckC26Batch.lean
python3 -B tests/c_pilot.py "$1" |tee "$out/piloto21.txt"
cmp "$out/piloto21.txt" "$audit/piloto21.txt"
