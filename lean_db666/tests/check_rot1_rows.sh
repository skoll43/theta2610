#!/usr/bin/env bash
# Run from the project root with the continuous build on LEAN_PATH.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo 'Uso: bash tests/check_rot1_rows.sh .lake/d2/rot1-with-cuts.cnf' >&2
  exit 2
fi
export LEAN_NUM_THREADS=1
root=$PWD
out=$(mktemp -d "$root/.lake/d2/rot1-rows-XXXXXXXX")
python3 -B tests/rot1_rows.py "$1" "$out" --rows "$out/rows.txt"
python3 -B tests/rot1_orderpos.py "$out/rows.txt" "$out/LOPos.lean"
python3 -B tests/rot1_kpos.py "$out/rows.txt" "$out"
python3 -B tests/rot1_d2pos.py "$out/rows.txt" "$out"
(
  cd "$out"
  lean -j1 -DwarningAsError=true --root="$root/tests" --run "$root/tests/ExportClaw.lean"
)
sed -n '324143,445550p' "$1" | cmp - "$out/rows.cnf"
python3 -B tests/rot1_claw.py "$out/rows.txt" "$out/signals.tsv" "$out/groups.txt" \
  --output "$out" --id-template Continuous/LClawId.lean
generated=("$out"/*.lean)
for src in "${generated[@]}"; do
  cmp "$src" "Continuous/$(basename "$src")"
done
echo "${#generated[@]} fuentes regeneradas y cotejadas"
python3 -B tests/rot1_models.py "$out/rows.txt"
