#!/usr/bin/env python3
"""Export a proposed exact cover and its packing witnesses. Lean checks both."""
import argparse
import json
from pathlib import Path
from rot1_emit import clause
from rot1_lrat import check


def source(picked):
    blocks, witnesses = json.loads(picked.read_text())
    check(len(blocks) == len(witnesses) == 64, "wrong dimensions")
    variables = sorted({abs(l) for block in blocks for l in block})
    check(variables == [4,5,6,13,14,15,16,19,20,21,28,29,31,39,45,67,77,86,87,96,102,132,1917],
          "wrong variable dictionary")
    terms = ',\n   '.join(clause(c) for c in blocks)
    values = [sum(1 << v for i,v in enumerate(variables) if w >> i & 1) for w in witnesses]
    samples = ',\n   '.join(hex(x) for x in values)
    return f"""import WFrontier

/-! Proposed cubes and witness assignments from tests/blocks-64/picked.json.
The bit at index i of a witness is the value of primary variable i. -/

namespace Db666.ThetaT.LBatch.B

def blocks : List Clause :=
  [{terms}]

def witnesses : List Nat :=
  [{samples}]

theorem sizes : blocks.length = 64 ∧ witnesses.length = 64 ∧
    blocks.Nodup ∧ witnesses.Nodup := by decide +kernel

end Db666.ThetaT.LBatch.B
"""


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('picked', type=Path)
    p.add_argument('dest', type=Path)
    args = p.parse_args()
    args.dest.mkdir(parents=True, exist_ok=True)
    (args.dest/'BData.lean').write_text(source(args.picked))
