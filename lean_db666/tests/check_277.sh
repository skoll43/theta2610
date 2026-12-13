#!/usr/bin/env bash
# Run from the project root with the continuous build on LEAN_PATH.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo 'Uso: bash tests/check_277.sh .lake/d2/rot1-with-cuts.cnf' >&2
  exit 2
fi
export LEAN_NUM_THREADS=1
root=$PWD
out=$(mktemp -d "$root/.lake/d2/leaf-277-XXXXXXXX")
proof=tests/rot1-277/leaf_277.lrat
python3 -B tests/q_steps.py "$1" 277 "$proof" "$out" --cnf "$out/leaf_277.cnf"
result=$(.lake/build/bin/lrat_check_fast "$out/leaf_277.cnf" "$proof")
echo "$result"
[[ $result == 'VERIFIED UNSAT: 604240 clauses, 2218 LRAT steps (2218 add, 0 del)' ]]
python3 -B tests/q_k.py "$out/rows.txt" "$out"
python3 -B tests/q_d.py "$out/rows.txt" "$out"
python3 -B tests/q_tri.py "$out/rows.txt" "$out"
(
  cd "$out"
  lean -j1 -DwarningAsError=true --root="$root/tests" --run "$root/tests/ExportClaw.lean"
)
sed -n '324143,445550p' "$1" | cmp - "$out/rows.cnf"
python3 -B tests/q_claw.py "$out/rows.txt" "$out/signals.tsv" "$out/groups.txt" "$out"
generated=("$out"/*.lean)
for src in "${generated[@]}"; do
  cmp "$src" "Continuous/$(basename "$src")"
done
[[ ${#generated[@]} == 61 ]]
echo "${#generated[@]} fuentes regeneradas y cotejadas"
sed '/^277,/d' tests/audit-lrat/pendientes.csv | cmp - tests/audit-277/pendientes.csv
lean -j1 -DwarningAsError=true --root=tests --run tests/CheckQIndex.lean tests/audit-277/pendientes.csv
Q_CNF="$1" Q_LEAF=277 Q_LRAT="$proof" lean -j1 -DwarningAsError=true --root=tests tests/CheckQTrace.lean
sha256sum "$out/leaf_277.cnf" "$proof" | sed -e "s|  .*/|  |"
python3 -B tests/q_models.py "$1"
