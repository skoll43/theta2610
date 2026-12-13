#!/usr/bin/env python3
"""Generate the order and K13 input proofs for an additional local LRAT batch.

Usage: python3 -B tests/q_claw.py rows.txt signals.tsv groups.txt out_dir

The order check uses global clause positions. For the claws, LClawCheck
checks each gate or equation and the expressions assigned to its inputs.
All groups in both poles use a single interpretation of the auxiliaries.
"""

import argparse
from pathlib import Path

import rot1_claw as claw
import rot1_orderpos as order


NS = "Db666.ThetaT.LBatch.Q"
BATCH_SIZE = 64


def read_rows(path):
    order_rows, claw_rows = [], {}
    last = 0
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        index, *lits = map(int, line.split())
        claw.require(last < index and 0 not in lits, f"bad row at line {number}")
        last = index
        if index <= 15288:
            claw.require(len(lits) == 3, f"bad order clause {index}")
            order_rows.append((index, lits))
        elif 324142 <= index <= 445549:
            claw_rows[index] = lits
    return order_rows, claw_rows


def order_source(rows):
    table = "[" + ",\n   ".join(
        f"({index}, [{', '.join(map(order.lit, lits))}])" for index, lits in rows
    ) + "]"
    return (order.HEADER + table + order.FOOTER).replace("Db666.ThetaT.LBatch", NS)


def select_groups(rows, source):
    # A gate names its output, while an equation names its pole and indices.
    # All remaining fields name the operands in the encoder's input order.
    keys, used, evidence = set(), [], []
    for line in source.read_text(encoding="utf-8").splitlines():
        start, size, kind, *fields = line.split()
        start, size = int(start), int(size)
        selected = [j for j in range(start, start + size) if j in rows]
        if not selected:
            continue
        used.extend(selected)
        fields = list(map(int, fields))
        if kind in ("X", "A", "B"):
            gate, *operands = fields
            keys.add(gate)
            origin = f".gate {gate}"
        elif kind in ("P", "L"):
            pole, *tail = fields
            claw.require(pole in (0, 1), "invalid pole")
            name, count = ("pair", 2) if kind == "P" else ("leg", 4)
            indices, operands = tail[:count], tail[count:]
            claw.require(len(indices) == count and min(indices) >= 0, "bad equation indices")
            args = " ".join(map(str, indices))
            origin = f".equation (.{name} {'true' if pole else 'false'} {args})"
        else:
            raise ValueError(f"unknown K13 instruction {kind}")
        keys.update(abs(x) for x in operands if abs(x) >= 1939)
        entries = ", ".join(claw.packed(j, rows[j]) for j in selected)
        evidence.append(f"mk ({origin}) {claw.packed(0, operands)} [{entries}]")
    claw.require(used == list(rows), "the K13 groups must cover each selected row once, in order")
    claw.require(all(63593 <= key < 83783 for key in keys), "foreign auxiliary input")
    return sorted(keys), evidence


def in_namespace(source):
    return (source.replace(claw.NAMESPACE, NS + ".ClawTable")
            .replace("open K13\n", "open K13 Claw\n")
            .replace("import LClawSignals\n", "import QClawSignals\n"))


def join_source(count):
    labels = ", ".join(f"batch{i}" for i in range(count))
    checks = ", ".join(f"ok{i}" for i in range(count))
    return f"""import QClawData

/-! A single extension satisfies the selected clauses from both poles. -/

namespace {NS}

open Claw ClawTable

private def batches : List (List Group) := [{labels}]

def clawRows : ClauseDB := batches.flatMap Claw.rows

private theorem checked : batches.all (valid signals) = true := by
  simp only [batches, List.all_cons, List.all_nil, Bool.true_and, {checks}]

theorem claw_sat {{a : Assign}} {{s : K13.Sides}} (h : K13.Both a s) (f : Assign)
    (keep : KSignedSum.Agrees 1939 a f) :
    ∃ g, KSignedSum.Agrees 63593 f g ∧ dbEval g clawRows = true := by
  refine ⟨Claw.extend signals a s f, extend_keep signals a s f, List.all_eq_true.mpr ?_⟩
  intro row mem
  obtain ⟨batch, hb, hr⟩ := List.mem_flatMap.mp mem
  exact List.all_eq_true.mp (Claw.sat h keep (List.all_eq_true.mp checked batch hb)) row hr

end {NS}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("rows", "signals", "groups", "out_dir"):
        parser.add_argument(field, type=Path)
    args = parser.parse_args()
    first, second = read_rows(args.rows)
    ids, groups = select_groups(second, args.groups)
    # The shared signal generator expects a nontrivial binary search tree.
    # The full dump starts with these two legal gate IDs.
    domain = ids if len(ids) >= 2 else sorted(set(ids) | {63593, 63594})
    batches = [groups[i:i+BATCH_SIZE] for i in range(0, len(groups), BATCH_SIZE)] or [[]]
    files = {
        "QO": order_source(first),
        "QClawSignals": in_namespace(claw.signal_source(args.signals, domain)),
        "QClawData": in_namespace(claw.certificate_source(batches)),
        "QClaw": join_source(len(batches)),
    }
    args.out_dir.mkdir(parents=True, exist_ok=True)
    for name, text in files.items():
        (args.out_dir / f"{name}.lean").write_text(text, encoding="utf-8")
    print(f"{len(first)} order rows, {len(second)} K13 rows, {len(groups)} groups, "
          f"{len(ids)} signals, {len(batches)} batches.")


if __name__ == "__main__":
    main()
