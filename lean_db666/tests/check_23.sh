#!/usr/bin/env bash
# Run from the project root with the continuous build on LEAN_PATH.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo 'Uso: bash tests/check_23.sh .lake/d2/rot1-with-cuts.cnf' >&2
  exit 2
fi
export LEAN_NUM_THREADS=1
root=$PWD
out=$(mktemp -d "$root/.lake/d2/leaf-23-XXXXXXXX")
proof=tests/piloto-23/leaf_23.lrat
python3 -B tests/w_steps.py "$1" 23 "$proof" "$out" --cnf "$out/leaf_23.cnf"
result=$(.lake/build/bin/lrat_check_fast "$out/leaf_23.cnf" "$proof")
echo "$result"
[[ $result == 'VERIFIED UNSAT: 604237 clauses, 5596 LRAT steps (5596 add, 0 del)' ]]
python3 -B tests/w_k.py "$out/rows.txt" "$out"
python3 -B tests/w_d.py "$out/rows.txt" "$out"
python3 -B tests/w_tri.py "$out/rows.txt" "$out"
(
  cd "$out"
  lean -j1 -DwarningAsError=true --root="$root/tests" --run "$root/tests/ExportClaw.lean"
)
sed -n '324143,445550p' "$1" | cmp - "$out/rows.cnf"
python3 -B tests/w_claw.py "$out/rows.txt" "$out/signals.tsv" "$out/groups.txt" "$out"
python3 -B tests/w_model.py "$out/rows.txt" "$out"
generated=("$out"/*.lean)
for src in "${generated[@]}"; do
  cmp "$src" "Continuous/$(basename "$src")"
done
[[ ${#generated[@]} == 79 ]]
echo "${#generated[@]} fuentes regeneradas y cotejadas"
sed '/^23,/d' tests/audit-277/pendientes.csv | cmp - tests/audit-23/pendientes.csv
lean -j1 -DwarningAsError=true --root=tests --run tests/CheckWIndex.lean tests/audit-23/pendientes.csv
Q_CNF="$1" Q_LEAF=23 Q_LRAT="$proof" lean -j1 -DwarningAsError=true --root=tests tests/CheckQTrace.lean
sha256sum "$out/leaf_23.cnf" "$proof" | sed -e "s|  .*/|  |"
python3 -B tests/w_models.py "$1"
