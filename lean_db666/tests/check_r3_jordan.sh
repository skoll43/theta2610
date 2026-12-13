#!/usr/bin/env bash
# Optional offline proof. Run after Continuous/check.sh, using the same Mathlib.
set -euo pipefail
if [[ $# -ne 2 ]]; then
  echo 'Uso: bash tests/check_r3_jordan.sh /ruta/a/mathlib4 /ruta/a/jordan-curve-theorem' >&2
  exit 2
fi
project=$(cd "$(dirname "$0")/.." && pwd -P)
mathlib=$(cd "$1" && pwd -P)
checkout=$(cd "$2" && pwd -P)
cd "$project"
if ! cmp -s lean-toolchain "$mathlib/lean-toolchain"; then
  echo 'Las versiones de Lean del proyecto y de Mathlib deben coincidir.' >&2
  exit 1
fi
if [[ ! -d $mathlib/.lake/build/lib/lean/Mathlib ]]; then
  echo 'Se necesita una instalación local ya compilada de Mathlib.' >&2
  exit 1
fi

mkdir -p .lake/r3-jordan
out=$(mktemp -d "$project/.lake/r3-jordan/run-XXXXXXXX")
# Use only built libraries. Running lake here can trigger downloads or writes.
export LEAN_PATH="$out:$project/.lake/d2:$project/.lake/build/lib/lean"
for lib in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d $lib ]]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
LEAN_PATH="$LEAN_PATH:$mathlib/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean"
printf 'export LEAN_PATH=%q\n' "$LEAN_PATH"
python3 -B tests/prepare_r3_jordan.py "$mathlib" "$checkout" "$out"

if [[ ! -f .lake/d2/R3Minimum.olean ]]; then
  echo 'Primero compila los módulos del proyecto con Continuous/check.sh.' >&2
  exit 1
fi
lean -j2 -DwarningAsError=true --root=External -o "$out/R3JordanProof.olean" External/R3JordanProof.lean
printf 'OK · %s/R3JordanProof.olean\n' "$out"
