# Checks for the revised manuscript, 13 December 2026

The [original data and Lean sources](https://github.com/skoll43/theta2610/tree/d2c2621c9185fbeb8816ee20db7cd0f9ba32c829) are unchanged. The [10 December audit](audit-2026-12-10.md) reports checking the complete 293-case family. This revision rechecks all inputs, all parity witnesses and refutations for 90 distinct leaves. It does not repeat the full LRAT run or rebuild the continuous geometry.

## Formula and parity

The combined database reconstructed from the frozen base and the ordered witness list was byte-identical to the archive. All 293 leaf digests matched. The rebuilt Lean executable accepted 119,449 cuts. Independently, [check_tables.py](../check_tables.py) reconstructed the 55,015 rows from the graph, and [check_parity.py](../check_parity.py) reduced the Boolean polynomials for each of 627,548 steps under the clause's falsifying assignment. All 119,449 walks closed with odd parity and all their clauses matched the DIMACS suffix in order. See [recorded output](revision-checks.txt), with temporary paths abbreviated.

Run these commands from the repository root with Bash, Python 3.10 or later and Lean 4.36.0 installed. The temporary directory can be removed after inspection.

```bash
set -euo pipefail
work=$(mktemp -d)
data=lean_db666/tests/theta2610
bin=lean_db666/.lake/build/bin
python3 -I check_tables.py
python3 -I check_parity.py
python3 -I replay.py --check-inputs
gzip -dc "$data/inputs/Theta_2_6_10_rot1.cnf.gz" > "$work/base.cnf"
python3 -I lean_db666/tests/check_rot1_manifest.py --lean "$work/base.cnf" --out "$work/reconstructed.cnf"
gzip -dc rot1-with-cuts.cnf.gz > "$work/combined.cnf"
cmp "$work/reconstructed.cnf" "$work/combined.cnf"
(cd lean_db666 && lake build tcut_check_fast lrat_check_fast)
gzip -dc "$data/rot1/rot1.tri.gz" > "$work/original.tri"
gzip -dc "$data/rot1/theta2610_master_cuts_FINAL_119449.txt.gz" > "$work/cuts.txt"
"$bin/tcut_check_fast" --tri "$work/original.tri" --cuts "$work/cuts.txt" --progress 10000
```

## Short proofs

The [83 empty-clause proofs](one-step.tsv) contain one LRAT line per leaf. Each row has a decimal leaf index and a tab followed by the complete proof for that input. The rebuilt Lean checker accepted all 83. [check_short.py](../check_short.py) independently follows their 432 hints using only the base clauses and the leaf units. The ten pairs in the paper account for 81 leaves. Leaves 17 and 227 have proofs with 19 and 52 hints. The total weight of these 83 disjoint cubes under independent fair bits is 919/2048.

```bash
python3 -I check_short.py
python3 -B lean_db666/tests/rot1_unit.py "$work/combined.cnf" "$work/units" --checker "$bin/lrat_check_fast"
tail -n +2 records/one-step.tsv | while IFS=$'\t' read -r leaf line
do
  printf '%s\n' "$line" | cmp - "$work/units/leaf_$leaf.lrat"
done
```

## Strict LRAT regeneration

For each sign pattern of variables 19, 87 and 1917, the sample includes one shortest and one longest historical proof by number of LRAT records. The table specifies the exact choices, including ties. A singleton contributes one run.

| Signs | Leaves in class | Shortest ID | Longest ID |
| --- | ---: | ---: | ---: |
| +++ | 22 | 41 | 12 |
| ++− | 39 | 290 | 145 |
| +−+ | 31 | 81 | 161 |
| +−− | 20 | 17 | 34 |
| −++ | 89 | 94 | 267 |
| −+− | 90 | 121 | 232 |
| −−+ | 1 | 0 | 0 |
| −−− | 1 | 1 | 1 |

[CaDiCaL 3.1.0](https://github.com/arminbiere/cadical/tree/6b3d70b9ce00ecbce3f829bab76d185f0e92618c) regenerated all 14 proofs. All passed the compiled Lean checker and matched the historical lengths, SHA-256 digests and counts, totaling 11,562,728 records. [The per-leaf output](strict-14.txt) combines the verified lines from individual runs in index order with common headers and shortened executable paths. Leaves 0, 1, 17, 81, 94, 121 and 290 also have short proofs above.

With this solver on the path, the same selection can run sequentially in one invocation.

```bash
python3 -I replay.py --solver cadical --strict \
  --leaf 0 --leaf 1 --leaf 12 --leaf 17 --leaf 34 --leaf 41 --leaf 81 \
  --leaf 94 --leaf 121 --leaf 145 --leaf 161 --leaf 232 --leaf 267 --leaf 290
```

For all 293 proofs see [REPLAY.md](../REPLAY.md). These computations rely on the compiler, runtime and file I/O. The Lean checker soundness theorem is separate from evaluation on concrete inputs.
