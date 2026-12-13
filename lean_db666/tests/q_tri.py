#!/usr/bin/env python3
"""Extract the triangle witnesses for the local proof rows of leaf 277."""

import argparse
import gzip
from pathlib import Path

from check_rot1_manifest import CUT
from rot1_emit import clause
from rot1_lrat import SOURCE, check
from rot1_six import load_graphs


def witnesses(path, expected=15):
    wanted = {}
    for row in path.read_text().splitlines():
        j, *lits = map(int, row.split())
        if j > 484781:
            check(j not in wanted, f"duplicate row {j}")
            wanted[j] = lits
    check(len(wanted) == expected, f"expected {expected} T rows")
    check(list(wanted) == sorted(wanted), "the T rows must be in source order")
    graphs = load_graphs()
    entries = []
    with gzip.open(SOURCE / "theta2610_master_cuts_FINAL_119449.txt.gz", "rb") as stream:
        for j, line in enumerate(stream, 484782):
            if j not in wanted:
                continue
            match = CUT.fullmatch(line.strip())
            check(match is not None, f"unreadable T cut {j}")
            tri = int(match[1])
            lits = list(map(int, match[8].split()))
            check(lits == wanted[j], f"wrong clause for cut {j}")
            nodes = list(map(int, match[9].split(b"->")))
            bits = match[10].decode()
            check(len(nodes) == len(bits) + 1, f"inconsistent cycle length at cut {j}")
            steps = []
            for a, b, bit in zip(nodes, nodes[1:], bits):
                [terms] = graphs[tri, min(a, b), max(a, b)]
                steps.append(f'⟨{a}, {b}, {terms}, {str(bit == "1").lower()}⟩')
            entries.append(f"({j}, ⟨{tri}, {clause(lits)},\n    [" + ",\n     ".join(steps) + "]⟩)")
    check(len(entries) == len(wanted), "missing T witness")
    return entries


def generate(entries):
    source = """import QTriFast

/-!
# Triangle witnesses for the local proof of leaf 277

The rows retain their one-based input numbers. The kernel checks each
closed walk against the actual parity graphs and proves its odd parity
under the assignment falsifying the corresponding clause.
-/

namespace Db666.ThetaT.LBatch.Q

set_option maxRecDepth 65536
set_option maxHeartbeats 50000000

"""
    groups = [entries[i:i+3] for i in range(0, len(entries), 3)]
    for i, group in enumerate(groups):
        source += f"private def cuts{i} : List (Nat × TCutWitness) :=\n  ["
        source += ",\n   ".join(group) + "]\n\n"
        source += f"""private theorem valid{i} : verifyAllTCuts quickGraphs (cuts{i}.map Prod.snd) = true := by
  decide +kernel

"""
    names = [f"cuts{i}" for i in range(len(groups))]
    source += "private def selected : List (Nat × TCutWitness) :=\n  "
    source += " ++ (".join(names) + ")" * (len(names)-1) + "\n\n"
    source += """def tRows : ClauseDB := selected.map fun p => (p.1, p.2.clause)

private theorem verified : verifyAllTCuts graphs (selected.map Prod.snd) = true := by
  rw [← quickGraphs_eq]
  unfold selected verifyAllTCuts
  simp only [List.map_append, List.all_append]
"""
    source += "  exact "
    term = f"valid{len(groups)-1}"
    for i in range(len(groups)-2, -1, -1):
        term = f"Bool.and_eq_true_iff.mpr ⟨valid{i}, {term}⟩"
    source += term + "\n"
    source += """
theorem tri_sat {a : Assign} (h : SatisfiesAllTris a graphs) : dbEval a tRows = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  exact verifyAllTCuts_sound verified a h p.2 (List.mem_map_of_mem hp)

end Db666.ThetaT.LBatch.Q
"""
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("out_dir", type=Path)
    args = parser.parse_args()
    source = generate(witnesses(args.rows))
    args.out_dir.mkdir(parents=True, exist_ok=True)
    (args.out_dir / "QTri.lean").write_text(source)


if __name__ == "__main__":
    main()
