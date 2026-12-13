#!/usr/bin/env python3
"""Generate the K input checks for leaf 23 using the existing QKBase proofs.

Usage: python3 -B tests/w_k.py rows.txt out_dir
"""

import argparse
from pathlib import Path

import q_k


NAMESPACE = "Db666.ThetaT.LBatch.W"


def block(cut, rows):
    text = q_k.block_module(cut, rows).replace(q_k.NAMESPACE, NAMESPACE)
    scope = f"namespace {NAMESPACE}.K"
    return text.replace(scope, scope + "\n\nopen Db666.ThetaT.LBatch.Q.K", 1)


def summary():
    text = q_k.summary().replace(q_k.NAMESPACE, NAMESPACE).replace("import QK", "import WK")
    for name in ("Chain", "advance", "done"):
        text = text.replace(f"K.{name}", f"Q.K.{name}")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("out_dir", type=Path)
    args = parser.parse_args()
    data = q_k.split_rows(args.rows)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    for cut, rows in enumerate(data):
        (args.out_dir / f"WK{cut:02}.lean").write_text(block(cut, rows), encoding="utf-8")
    (args.out_dir / "WK.lean").write_text(summary(), encoding="utf-8")
    print(f"Generated {sum(map(len, data))} K rows in {len(data)} blocks.")


if __name__ == "__main__":
    main()
