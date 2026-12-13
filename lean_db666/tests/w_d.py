#!/usr/bin/env python3
"""Generate the D2 input proofs for leaf 23 from the shared D2 generator.

Usage: python3 -B tests/w_d.py rows.txt Continuous
Compile QDQuick first, then WD00 through WD20, and finally WD.
"""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    generator = Path(__file__).with_name("q_d.py")
    with TemporaryDirectory() as work:
        subprocess.run([sys.executable, "-B", generator, args.source, work], check=True)
        for suffix in [*(f"{i:02}" for i in range(21)), ""]:
            text = (Path(work) / f"QD{suffix}.lean").read_text()
            text = text.replace("Db666.ThetaT.LBatch.Q", "Db666.ThetaT.LBatch.W")
            text = text.replace("DQuick.", "Q.DQuick.")
            if not suffix:
                text = text.replace("import QD", "import WD")
            output = args.out / f"WD{suffix}.lean"
            if not output.exists() or output.read_text() != text:
                output.write_text(text)


if __name__ == "__main__":
    main()
