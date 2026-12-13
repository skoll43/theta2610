#!/usr/bin/env bash
# Run at the project root after building lrat_check_fast and the combined CNF.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo 'Uso: bash tests/check_blocks.sh .lake/d2/rot1-with-cuts.cnf' >&2
  exit 2
fi
export LEAN_NUM_THREADS=1
out=$(mktemp -d "${TMPDIR:-/tmp}/theta64-XXXXXXXX")
data=tests/blocks-64
audit=tests/audit-64
python3 -B tests/b_data.py "$data/picked.json" "$out"
python3 -B tests/b_minimum.py "$data/picked.json" "$out"
for m in BData BMinimum; do
  cmp "Continuous/$m.lean" "$out/$m.lean"
done
python3 -B tests/b_catalog.py "$out" --combined "$1" --block 26 | tee "$out/catalogo.txt"
cmp "$out/catalogo.txt" "$audit/catalogo.txt"
for f in bloques.csv asignacion.csv bloques.cubes; do
  cmp "$out/$f" "$data/$f"
done
python3 -B tests/b_explore.py "$out/Bloques-64.html"
cmp "$out/Bloques-64.html" Bloques-64.html
python3 -B tests/b_pair.py --combined "$1" --out "$out" | tee "$out/pareja.txt"
cmp "$out/pareja.txt" "$audit/pareja.txt"
.lake/build/bin/lrat_check_fast "$out/block_26.cnf" "$out/block_26.lrat"
echo "OK · 64 bloques · 2.016 separadores · $out"
