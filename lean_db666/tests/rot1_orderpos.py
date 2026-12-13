#!/usr/bin/env python3
"""Emit the order segment of the sorted local LRAT inputs.

Usage: python3 -B tests/rot1_orderpos.py rows.txt Continuous/LOPos.lean
"""

from pathlib import Path
import sys

HEADER = """import LSpan
import LClawId

/-!
# Positions of the transitivity clauses used by the local LRAT checks

Use the checked primary index to reduce literal lookups in the kernel.
The equality below applies to every triple, including both polarities.
-/

namespace Db666.ThetaT.LBatch

open Theta2610Encoder

private def clauses (t : OrderTriple) : CNF :=
  let x : Lit := ⟨fastId (.order t.e t.f t.g), true⟩
  let y : Lit := ⟨fastId (.order t.e t.g t.h), true⟩
  let z : Lit := ⟨fastId (.order t.e t.f t.h), true⟩
  [[x.neg, y.neg, z], [x, y, z.neg]]

private theorem clauses_eq : clauses = orderClauses := by
  funext t
  simp only [clauses, orderClauses, positive, fastId_eq]

def oRows : ClauseDB :=
  """

FOOTER = """

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem oPos : Span orderCNF 0 15288 oRows := by
  refine Span.of_fits (start := 0) order_counts.2 ?_
  rw [orderCNF, ← clauses_eq]
  decide +kernel

end Db666.ThetaT.LBatch
"""


def lit(x):
    return ("negLit " if x < 0 else "posLit ") + str(abs(x))


def main(src, dst):
    rows = [tuple(map(int, line.split())) for line in src.read_text().splitlines()]
    order = [row for row in rows if row[0] <= 15288]
    if len(order) != 565 or any(i[0] >= j[0] for i, j in zip(order, order[1:])):
        raise ValueError("Expected 565 distinct order rows in increasing order")
    if any(len(row) != 4 or row[0] <= 0 or 0 in row for row in order):
        raise ValueError("Expected positive positions and three nonzero literals per clause")
    table = "[" + ",\n   ".join(
        "(%s, [%s])" % (i, ", ".join(map(lit, clause))) for i, *clause in order
    ) + "]"
    dst.write_text(HEADER + table + FOOTER, encoding="utf-8")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
