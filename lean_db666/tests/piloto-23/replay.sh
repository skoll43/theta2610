#!/usr/bin/env bash
# Run from the project root with the CaDiCaL 2.1.2 from the Lean 4.36.0 distribution.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "$1")
solver="$2"
mkdir -p "$out"
export LEAN_NUM_THREADS=1
python3 -B "$here/pilot.py" .lake/d2/rot1-with-cuts.cnf "$out" --solver "$solver" | tee "$out/pilot.log"
python3 -B "$here/compress.py" "$out" | tee "$out/s98/share.log"
python3 -B tests/q_share.py "$out/23.cnf" "$out/s98/shared.lrat" "$out/s98/final.lrat" \
    --rounds 3 --checker .lake/build/bin/lrat_check_fast | tee "$out/s98/final.log"
python3 -B "$here/summarize.py" "$out/s98"/{leaf_23,round1,round2,shared,final}.lrat | tee "$out/stats.log"
(
    cd "$out"
    sha256sum -c "$here/expected.sha256"
)
python3 -B tests/q_steps.py .lake/d2/rot1-with-cuts.cnf 23 "$out/s98/final.lrat" "$out/segments" | tee "$out/q_steps.log"
cmp "$out/s98/final.lrat" "$here/leaf_23.lrat"
