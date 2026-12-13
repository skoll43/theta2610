#!/usr/bin/env python3
"""Generate the order and K13 proofs for leaf 23.

Usage: python3 -B tests/w_claw.py rows.txt signals.tsv groups.txt out_dir
"""
import argparse
from pathlib import Path

import q_claw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("rows", "signals", "groups", "out_dir"):
        parser.add_argument(field, type=Path)
    args = parser.parse_args()
    order, claw = q_claw.read_rows(args.rows)
    ids, groups = q_claw.select_groups(claw, args.groups)
    domain = ids if len(ids) >= 2 else sorted(set(ids) | {63593, 63594})
    size = q_claw.BATCH_SIZE
    batches = [groups[i:i+size] for i in range(0, len(groups), size)] or [[]]
    files = {
        "WO": q_claw.order_source(order).replace(
            "def oRows :", "set_option maxRecDepth 65536 in\ndef oRows :"),
        "WClawSignals": q_claw.in_namespace(q_claw.claw.signal_source(args.signals, domain)),
        "WClawData": q_claw.in_namespace(q_claw.claw.certificate_source(batches)),
        "WClaw": q_claw.join_source(len(batches)),
    }
    args.out_dir.mkdir(parents=True, exist_ok=True)
    for name, text in files.items():
        source = text.replace(q_claw.NS, "Db666.ThetaT.LBatch.W").replace("import QClaw", "import WClaw")
        (args.out_dir / f"{name}.lean").write_text(source, encoding="utf-8")
    print(f"{len(order)} order rows, {len(claw)} K13 rows, {len(groups)} groups, "
          f"{len(ids)} signals, {len(batches)} batches.")


if __name__ == "__main__":
    main()
