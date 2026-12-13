"""Generate the checked K positions for a sparse table of clause IDs.

Usage: python3 tests/q_k.py rows.txt out_dir
Each line is a one-based clause ID followed by nonzero signed literals.
The lines must be in strictly increasing ID order. Only K rows are kept.
"""

import argparse
from pathlib import Path

# First free variable and number of preceding clauses at the start of
# each cut, followed by the final pair. Lean checks every transition.
BOUNDARIES = (
    (1939, 15288), (4204, 26480), (6461, 37645), (8718, 48775),
    (11500, 62441), (14349, 76340), (17200, 90247), (20056, 104212),
    (22367, 115566), (24616, 126664), (27398, 140330), (30257, 154269),
    (33114, 168190), (35973, 182119), (38834, 196056), (41697, 210001),
    (44567, 223986), (47442, 238029), (49771, 249455),
)
CHUNK = 850
NAMESPACE = "Db666.ThetaT.LBatch.Q"

BASE = """import LKPosQuick

/-!
# Sparse checks of the K blocks

A block includes the outgoing cursor and the positions of the requested
rows. Independent checks on the same block compose without moving either
cursor. Empty selections reuse an existing proof for the block.
-/

namespace Db666.ThetaT.LBatch.Q.K

open Theta2610Encoder KCompare

def Block (e : Edge) (first finish start stop : Nat) (wanted : ClauseDB) : Prop :=
  let r := runCut false e first
  Span r.cnf start stop wanted ∧ r.state.next = finish

theorem checked {e : Edge} {first finish start stop : Nat} {xs : ClauseDB}
    (ok : KPos.checkCut e first finish start stop xs = true) :
    Block e first finish start stop xs := by
  simp only [KPos.checkCut, Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨?_, (KPos.cut_eq e first).1.trans ok.1.1⟩
  rw [(KPos.cut_eq e first).2]
  exact Span.of_fits ok.1.2 ok.2

theorem skip {e : Edge} {first finish start stop : Nat} {xs : ClauseDB}
    (h : Block e first finish start stop xs) :
    Block e first finish start stop [] :=
  ⟨⟨h.1.size, fun _ he => (List.not_mem_nil he).elim⟩, h.2⟩

theorem join {e : Edge} {first finish start stop : Nat} {xs ys : ClauseDB}
    (h : Block e first finish start stop xs) (k : Block e first finish start stop ys) :
    Block e first finish start stop (xs ++ ys) := by
  refine ⟨⟨h.1.size, fun r hr => ?_⟩, h.2⟩
  exact (List.mem_append.mp hr).elim (h.1.atRow r) (k.1.atRow r)

def Chain (cuts : List Edge) (first finish start stop : Nat) (wanted : ClauseDB) : Prop :=
  let out := runFamily false cuts first
  Span out.cnf start stop wanted ∧ out.next = finish

theorem done (first start : Nat) : Chain [] first first start start [] :=
  ⟨⟨Nat.zero_add _, fun _ h => (List.not_mem_nil h).elim⟩, rfl⟩

theorem advance {e : Edge} {cuts : List Edge}
    {first mid finish start bound stop : Nat} {xs ys : ClauseDB}
    (block : Block e first mid start bound xs)
    (rest : Chain cuts mid finish bound stop ys) :
    Chain (e :: cuts) first finish start stop (xs ++ ys) := by
  unfold Chain
  rw [runFamily]
  simp only [block.2]
  exact ⟨block.1.append rest.1, rest.2⟩

end Db666.ThetaT.LBatch.Q.K
"""


def split_rows(path):
    groups = [[] for _ in BOUNDARIES[1:]]
    previous = 0
    cut = 0
    with path.open(encoding="utf-8") as source:
        for line_no, line in enumerate(source, 1):
            if not line.strip():
                continue
            index, *literals = map(int, line.split())
            if index <= previous or 0 in literals:
                raise ValueError(f"bad clause ID order or zero literal at line {line_no}")
            previous = index
            if not BOUNDARIES[0][1] < index <= BOUNDARIES[-1][1]:
                continue
            while index > BOUNDARIES[cut + 1][1]:
                cut += 1
            clause = ", ".join(
                f"posLit {x}" if x > 0 else f"negLit {-x}" for x in literals
            )
            groups[cut].append(f"({index}, [{clause}])")
    return groups


def block_module(cut, rows):
    first, start = BOUNDARIES[cut]
    finish, stop = BOUNDARIES[cut + 1]
    name = f"{cut:02}"
    args = f"{cut} {first} {finish} {start} {stop}"
    imports = "import QKBase"
    if not rows:
        imports += f"\nimport LKPos{name}"
    result = [f"""{imports}

/-! K cut {cut}. Check {len(rows)} requested clauses in rows {start+1}–{stop}. -/

namespace {NAMESPACE}.K

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
"""]
    if not rows:
        result.append(f"""
def rows{name} : ClauseDB := []

theorem ok{name} : Block {args} rows{name} :=
  skip (checked KPos.ok{name})
""")
    chunks = [rows[j:j + CHUNK] for j in range(0, len(rows), CHUNK)]
    for j, chunk in enumerate(chunks):
        suffix = name if len(chunks) == 1 else f"{name}_{j}"
        selection = ",\n   ".join(chunk)
        result.append(f"""
def rows{suffix} : ClauseDB :=
  [{selection}]

theorem ok{suffix} : Block {args} rows{suffix} :=
  checked (show KPos.checkCut {args} rows{suffix} = true by
    rw [← KPos.Quick.fast_eq]
    decide +kernel)
""")
    if len(chunks) > 1:
        expr, proof = f"rows{name}_0", f"ok{name}_0"
        for j in range(1, len(chunks)):
            expr += f" ++ rows{name}_{j}"
            proof = f"join ({proof}) ok{name}_{j}"
        result.append(f"""
def rows{name} : ClauseDB := {expr}

theorem ok{name} : Block {args} rows{name} :=
  {proof}
""")
    result.append(f"\nend {NAMESPACE}.K\n")
    return "".join(result)


def summary():
    indices = range(len(BOUNDARIES) - 1)
    imports = "\n".join(f"import QK{cut:02}" for cut in indices)
    rows = "[]"
    proof = "K.done 49771 249455"
    for cut in reversed(indices):
        rows = f"K.rows{cut:02} ++\n    ({rows})"
        proof = f"K.advance K.ok{cut:02}\n      ({proof})"
    return f"""{imports}

/-! The selected K clauses occur at their exact global positions. -/

namespace {NAMESPACE}

open KCompare

def kRows : ClauseDB :=
  {rows}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem kPos : Span (family false).cnf 15288 249455 kRows := by
  have h : K.Chain (List.finRange 18) 1939 49771 15288 249455 kRows := by
    have chain := {proof}
    exact chain
  exact h.1

end {NAMESPACE}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("out_dir", type=Path)
    args = parser.parse_args()
    data = split_rows(args.rows)
    args.out_dir.mkdir(parents=True, exist_ok=True)

    def save(name, content):
        path = args.out_dir / (name + ".lean")
        if not path.exists() or path.read_text(encoding="utf-8") != content:
            path.write_text(content, encoding="utf-8")

    save("QKBase", BASE)
    for cut, rows in enumerate(data):
        save(f"QK{cut:02}", block_module(cut, rows))
    save("QK", summary())
    print(f"K rows: {sum(map(len, data))}")


if __name__ == "__main__":
    main()
