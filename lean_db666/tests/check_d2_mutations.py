#!/usr/bin/env python3
"""Regression tests for the geometric data checked by CheckD2Cut.lean.

Run after check_d2_cut.py. The original trace is read-only. Each mutation
must be rejected on the affected line, not merely by some Lean failure.
"""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def main():
    project = Path(__file__).resolve().parents[1]
    source = project / ".lake/cuts.txt"
    rows = source.read_text(encoding="ascii").splitlines()
    if len(rows) != 1014:
        raise ValueError("Regenerate .lake/cuts.txt before running this test")

    def flipped(line):
        fields = line.split()
        fields[1] = str(-int(fields[1]))
        return " ".join(fields)

    # Move the sole remaining arm at the first hub to the opposite sector.
    # At the last triangle, reverse only the bit for the chord direction.
    variants = {
        "hub": {2: "top_u", 3: "bot_u 8"},
        "contact": {6: rows[5].replace("v1_tail", "v1_head", 1)},
        "sign": {8: flipped(rows[7])},
        "order": {9: flipped(rows[8])},
        "triangle": {1014: rows[-1][:-1] + str(1 - int(rows[-1][-1]))},
    }

    with TemporaryDirectory(prefix="d2-mutations-") as temp:
        for name, changes in variants.items():
            modified = rows.copy()
            for index, replacement in changes.items():
                if replacement == modified[index - 1]:
                    raise ValueError(f"Mutation {name} did not change row {index}")
                modified[index - 1] = replacement
            path = Path(temp) / f"{name}.txt"
            path.write_text("\n".join(modified) + "\n", encoding="ascii")
            result = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", "--run",
                 "tests/CheckD2Cut.lean", str(path)],
                cwd=project, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
            )
            row = min(changes)
            if result.returncode != 1 or f"row {row}: expected " not in result.stdout:
                raise RuntimeError(f"Failed mutation {name} at row {row}\n{result.stdout}")
            print(f"PASS {name} rejected at row {row}")


if __name__ == "__main__":
    main()
