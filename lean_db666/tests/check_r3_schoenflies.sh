#!/usr/bin/env bash
# Run after the local continuous layer. Neither checkout is modified.
set -euo pipefail
if [[ $# -lt 1 || $# -gt 2 || ($# -eq 2 && $2 != --replay) ]]; then
  echo 'Uso: bash tests/check_r3_schoenflies.sh /ruta/a/mathlib4 [--replay]' >&2
  exit 2
fi
project=$(cd "$(dirname "$0")/.." && pwd -P)
mathlib=$(cd "$1" && pwd -P)
cd "$project"
if ! cmp -s lean-toolchain "$mathlib/lean-toolchain"; then
  echo 'El proyecto y Mathlib deben usar la misma versión de Lean.' >&2
  exit 1
fi
if [[ ! -f .lake/d2/R3Straightening.olean || ! -f .lake/d2/R3Realization.olean || ! -f .lake/d2/SymPair.olean || ! -f .lake/d2/C26After.olean || ! -f .lake/d2/C26Database.olean ]]; then
  echo 'Primero compila el proyecto y ejecuta Continuous/check.sh.' >&2
  exit 1
fi
if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 65536 )); then
  ulimit -s 65536
fi
export LEAN_NUM_THREADS=1
mkdir -p .lake/r3-schoenflies
out=$(mktemp -d "$project/.lake/r3-schoenflies/run-XXXXXXXX")
upstream="$project/vendor/schoenflies-lean"
python3 -B tests/prepare_overlay.py "$mathlib" "$out/math" "$upstream/Schoenflies"
source "$out/math/lean-path.sh"
python3 -B tests/prepare_schoenflies.py "$upstream" "$out/ported" --jobs 3
source "$out/ported/lean-path.sh"
if [[ ${2-} == --replay ]]; then
  python3 -B tests/replay_schoenflies.py "$out/ported" --jobs 2
fi
mkdir -p "$out/bridge"
export LEAN_PATH="$out/bridge:$project/.lake/d2:$project/.lake/build/lib/lean:$LEAN_PATH"
printf 'export LEAN_PATH=%q\n' "$LEAN_PATH" > "$out/lean-path.sh"
audited=(R3SchoenfliesProof R3Theorem SymTheorem TTheorem LTheorem QTheorem WTheorem BTheorem C26Theorem)
for m in R3Euclidean "${audited[@]}"; do
  lean -j1 -DwarningAsError=true --root=External -o "$out/bridge/$m.olean" \
      "External/$m.lean" | tee "$out/$m.compile"
  if [[ ${2-} == --replay ]]; then
    leanchecker -v "$m" 2>&1 | tee "$out/$m.replay"
  fi
done
python3 -B - "$out" "${audited[@]}" <<'PY'
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
allowed = {"propext", "Classical.choice", "Quot.sound"}
required = {
    "Db666.R3.sat", "Db666.R3.local_move", "Db666.R3.free_extensions",
    "Db666.R3.straightening", "Db666.R3.fit_at_minimum",
    "Db666.R3.normalized_chart", "Db666.D2Geometry.Concrete.theta_sat_r3",
}
sym_required = {
    "Db666.ThetaSym.geometric_parity", "Db666.ThetaSym.checked_rows",
    "Db666.verifyTCut_sound", "Db666.verifyAllTCuts_cnf_sound", "Db666.ThetaSym.triangle_cuts",
    "Db666.ThetaSym.sat_with_cuts", "Db666.ThetaSym.checked_triangles",
    "Db666.ThetaSym.sat", "Db666.ThetaSym.fast_sat", "Db666.ThetaSym.representative",
    "Db666.ThetaSym.checked", "Db666.ThetaSym.checked_steps", "Db666.ThetaSym.checked_bytes",
    "Db666.ThetaSym.checked_remaining", "Db666.D2Geometry.Concrete.theta_sat_rot1",
    "Db666.D2Geometry.SphereRealization.theta_sat_rot1",
}
t_required = {
    "Db666.ThetaT.geometric_rows", "Db666.ThetaT.chart_parity",
    "Db666.ThetaT.parity", "Db666.ThetaT.sound", "Db666.ThetaT.model_of_ready",
    "Db666.ThetaT.representative", "Db666.ThetaT.sat", "Db666.ThetaT.sat_batch",
    "Db666.ThetaT.generated_sat", "Db666.ThetaT.of_refutations", "Db666.ThetaT.of_pending",
    "Db666.ThetaT.of_core", "Db666.ThetaT.of_core_files",
    "Db666.ThetaT.of_remaining", "Db666.ThetaT.of_accepted",
    "Db666.D2Geometry.Concrete.theta_sat_T", "Db666.D2Geometry.SphereRealization.theta_sat_T",
    "Db666.D2Geometry.SphereRealization.excluded_of_accepted",
}
lrat_required = {
    "Db666.ThetaT.LBatch.of_pending_files", "Db666.D2Geometry.SphereRealization.excluded_of_pending_files",
    "Db666.ThetaT.LBatch.direct", "Db666.ThetaT.LBatch.reduced", "Db666.ThetaT.LBatch.necessary",
    "Db666.ThetaT.LBatch.of_batches", "Db666.ThetaT.LBatch.of_pending", "Db666.ThetaT.LBatch.of_files",
    "Db666.D2Geometry.Concrete.theta_live_tree", "Db666.D2Geometry.Concrete.theta_reduced",
    "Db666.D2Geometry.Concrete.theta_pending", "Db666.D2Geometry.SphereRealization.excluded_of_batch",
}
q_required = {
    "Db666.ThetaT.LBatch.Q.reduced",
    "Db666.ThetaT.LBatch.Q.of_batches",
    "Db666.ThetaT.LBatch.Q.of_files",
    "Db666.D2Geometry.Concrete.theta_after_277",
    "Db666.D2Geometry.SphereRealization.excluded_after_277",
}
w_required = {
    "Db666.ThetaT.LBatch.W.reduced",
    "Db666.ThetaT.LBatch.W.of_batches",
    "Db666.ThetaT.LBatch.W.of_files",
    "Db666.D2Geometry.Concrete.theta_after_23",
    "Db666.D2Geometry.SphereRealization.excluded_after_23",
}
b_required = {
    "Db666.ThetaT.LBatch.B.reduced",
    "Db666.ThetaT.LBatch.B.of_cover",
    "Db666.ThetaT.LBatch.B.of_batches",
    "Db666.ThetaT.LBatch.B.of_files",
    "Db666.D2Geometry.Concrete.theta_blocks64",
    "Db666.D2Geometry.SphereRealization.excluded_of_blocks",
}
c26_required = {
    "Db666.ThetaT.LBatch.C26.reduced",
    "Db666.ThetaT.LBatch.C26.of_cover",
    "Db666.ThetaT.LBatch.C26.of_batches",
    "Db666.ThetaT.LBatch.C26.of_files",
    "Db666.D2Geometry.Concrete.theta_after_block26",
    "Db666.D2Geometry.Concrete.theta_blocks63",
    "Db666.D2Geometry.SphereRealization.excluded_after_block26",
}
report = re.compile(
    r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$",
    re.M,
)
for module in sys.argv[2:]:
    source = Path("External", f"{module}.lean").read_text(encoding="utf-8")
    log = (out / f"{module}.compile").read_text(encoding="utf-8")
    queries = re.findall(r"^[ \t]*#print\s+axioms\s+(\S+)", source, re.M)
    reports = report.findall(log)
    if not queries or [key for key, _ in reports] != queries:
        raise SystemExit(f"{module}: los informes de axiomas no coinciden con las consultas")
    expected = {"R3Theorem": required, "SymTheorem": sym_required, "TTheorem": t_required, "LTheorem": lrat_required, "QTheorem": q_required, "WTheorem": w_required, "BTheorem": b_required, "C26Theorem": c26_required}.get(module, set())
    if missing := expected.difference(queries):
        raise SystemExit(f"{module}: faltan consultas para {', '.join(sorted(missing))}")
    for key, names in reports:
        unexpected = set(map(str.strip, names.split(","))) - allowed if names else set()
        if unexpected:
            raise SystemExit(f"{key}: axiomas no permitidos: {', '.join(sorted(unexpected))}")
    print(f"OK · {module} · {len(queries)} consultas de axiomas")
PY
lean -j1 -DwarningAsError=true --root=tests tests/CheckLReduction.lean | tee "$out/signatures.txt"
lean -j1 -DwarningAsError=true --root=tests tests/CheckQReduction.lean | tee "$out/q-signatures.txt"
lean -j1 -DwarningAsError=true --root=tests tests/CheckWReduction.lean | tee "$out/w-signatures.txt"
lean -j1 -DwarningAsError=true --root=tests tests/CheckBReduction.lean | tee "$out/b-signatures.txt"
lean -j1 -DwarningAsError=true --root=tests tests/CheckC26Reduction.lean | tee "$out/c26-signatures.txt"
printf 'source %q\n' "$out/lean-path.sh"
