#!/usr/bin/env python3
"""Assemble a selected table in source order. Lean checks exact equality."""
from argparse import ArgumentParser
from bisect import bisect_left
from pathlib import Path
from rot1_emit import clause
from rot1_lrat import check


def generate(rows):
    bounds = [15288, 249455, 324141, 445549, 484753, 484781, 604230]
    families = [[] for _ in bounds]
    previous = 0
    for line in rows.read_text().splitlines():
        idx, *lits = map(int, line.split())
        check(previous < idx <= bounds[-1] and 0 not in lits, 'bad row or out of order')
        families[bisect_left(bounds, idx)].append((idx, lits))
        previous = idx
    order, k, d, claw, move, sym, tri = families
    check(not move, 'input needs a separate proof for R-III rows')
    symmetry = ',\n   '.join(f'({idx}, {clause(lits)})' for idx, lits in sym)
    return f"""import WSource
import WOrigin
import WO
import WK
import WD
import WClaw
import WTri

/-! Exact coverage by the six families of geometric inputs. -/

namespace Db666.ThetaT.LBatch.W

open D2Geometry SphereReduction KSignedSum Theta2610Encoder

def symRows : ClauseDB :=
  [{symmetry}]

theorem symPos : Span (ThetaSym.block 103131) 484753 484781 symRows :=
  Span.of_fits rfl (by decide +kernel)

def sources : ClauseDB :=
  (oRows ++ kRows ++ dRows) ++ (clawRows ++ (symRows ++ tRows))

set_option maxHeartbeats 120000000
set_option maxRecDepth 131072

theorem exact_sources : table = sources := beq_iff_eq.mp (by decide +kernel)

theorem counts :
    table.length = {sum(map(len, families))} ∧ oRows.length = {len(order)} ∧ kRows.length = {len(k)} ∧
    dRows.length = {len(d)} ∧ clawRows.length = {len(claw)} ∧ symRows.length = {len(sym)} ∧
    tRows.length = {len(tri)} := by
  decide +kernel

theorem prefix_span : Span archivedPrefix 0 324141 (oRows ++ kRows ++ dRows) :=
  span_of_parts oPos kPos dPos

private theorem bounded :
    (clawRows.all fun r => r.2.all fun l => decide (l.var < 103131)) = true := by
  decide +kernel

theorem assignment {{U : Drawing}} {{B : R3.Chart U}} (ready : ThetaSym.Ready B)
    (parity : SatisfiesAllTris (primaryAssign (R3.read B)) graphs) :
    ∃ g, Agrees 1939 (primaryAssign (R3.read B)) g ∧ dbEval g table = true := by
  rw [exact_sources]
  exact from_sources prefix_span claw_sat bounded symPos tri_sat ready parity

end Db666.ThetaT.LBatch.W
"""


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('rows', type=Path)
    ap.add_argument('out', type=Path)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out/'WModel.lean').write_text(generate(args.rows))
