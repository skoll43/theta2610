#!/usr/bin/env python3
"""Verify the 34 T cuts used by the leaf-23 proof on the original graphs."""
import argparse
from pathlib import Path

from q_tri import generate, witnesses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("out_dir", type=Path)
    args = parser.parse_args()
    text = generate(witnesses(args.rows, expected=34))
    text = text.replace("leaf 277", "leaf 23").replace("Db666.ThetaT.LBatch.Q", "Db666.ThetaT.LBatch.W")
    text = text.replace("quickGraphs", "Q.quickGraphs")
    args.out_dir.mkdir(parents=True, exist_ok=True)
    (args.out_dir / "WTri.lean").write_text(text)


if __name__ == "__main__":
    main()
