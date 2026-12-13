#!/usr/bin/env bash
# Run after loading LEAN_PATH printed by check_r3_jordan.sh.
# leanchecker interprets module names as prefixes. Select the exact
# target here so Proof is never replayed concurrently with its imports.
set -euo pipefail
: "${LEAN_PATH:?Usa el LEAN_PATH que imprime check_r3_jordan.sh}"
if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 65536 )); then
  ulimit -s 65536
fi
for part in B Equiv Proof.Log Proof.Crossing Proof.Sets Proof.Basic Proof.Arc \
            Proof.Core Proof.Curve Proof.Assemble Proof
do
  target="Theorems.JordanCurveTheorem.$part"
  printf 'import LeanChecker\n#eval do\n  Lean.initSearchPath (← Lean.findSysroot)\n  replayFromImports `%s\n' "$target" | lean -j1 --stdin
  printf 'OK · %s\n' "$target"
done
LEAN_NUM_THREADS=1 leanchecker -v R3JordanProof
