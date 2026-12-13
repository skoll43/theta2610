#!/usr/bin/env python3
"""Emit the K13 certificate tables used by LClaw.

Inputs are the sorted one-based LRAT input rows and the two text dumps
of the K13 instructions. Every submitted group and input expression is
verified by the Lean kernel in LClawData. The optional ID template is
the checked-in LClawId.lean with the two table constants regenerated.
"""

import argparse
from pathlib import Path
import re

NAMESPACE = "Db666.ThetaT.LBatch.Claw"
HEADER = f"""namespace {NAMESPACE}

open K13

set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

"""


def require(test, msg):
    if not test:
        raise ValueError(msg)


def packed(index, lits):
    require(0 <= index < 2**20 and len(lits) < 256, "row outside the packed format")
    require(all(0 < abs(n) < 2**17 for n in lits), "invalid literal")
    payload = sum((2 * abs(n) + int(n > 0)) << (28 + 18 * i) for i, n in enumerate(lits))
    return hex(index + (len(lits) << 20) + payload)


def groups(rows_file, groups_file):
    rows = {}
    for line in rows_file.read_text().splitlines():
        index, *lits = map(int, line.split())
        if 324142 <= index <= 445549:
            require(index not in rows, "repeated K13 row")
            rows[index] = lits
    require(len(rows) == 1584, "unexpected K13 input count")
    used = []
    keys = set()
    evidence = []
    for line in groups_file.read_text().splitlines():
        start, size, kind, *fields = line.split()
        start, size = int(start), int(size)
        selected = [j for j in range(start, start + size) if j in rows]
        if not selected:
            continue
        used.extend(selected)
        fields = list(map(int, fields))
        if kind in ("X", "A", "B"):
            v, *args = fields
            keys.add(v)
            origin = f".gate {v}"
        else:
            pole, *fields = fields
            require(pole in (0, 1), "invalid pole")
            p = ("false", "true")[pole]
            if kind == "P":
                i, j, *args = fields
                origin = f".equation (.pair {p} {i} {j})"
            elif kind == "L":
                i, z, g, j, *args = fields
                origin = f".equation (.leg {p} {i} {z} {g} {j})"
            else:
                raise ValueError(f"unknown source {kind}")
        keys.update(abs(x) for x in args if abs(x) >= 1939)
        entries = ", ".join(packed(j, rows[j]) for j in selected)
        evidence.append(f"mk ({origin}) {packed(0, args)} [{entries}]")
    require(used == sorted(rows), "the groups do not cover the K13 rows in order")
    require(all(63593 <= x < 83783 for x in keys), "foreign auxiliary variable")
    return sorted(keys), evidence


def signal_source(path, ids):
    expr = {}
    syntax = re.compile(r"(?:\.(?:input|neg|xor|conj|bank|side)|true|false|[0-9 ⟨⟩(),])+")
    for line in path.read_text().splitlines():
        key, value = line.split("\t")
        require(syntax.fullmatch(value), "invalid expression token")
        require(int(key) not in expr, "duplicate signal ID")
        expr[int(key)] = value
    definitions = []

    def tree(keys, depth):
        if len(keys) == 1:
            return expr[keys[0]]
        half = len(keys) // 2
        x = tree(keys[:half], depth + 1)
        y = tree(keys[half:], depth + 1)
        choice = f"if v < {keys[half]} then ({x}) else ({y})"
        if depth in (5, 0):
            name = "signals" if depth == 0 else f"part{len(definitions)}"
            prefix = "private " if depth else ""
            choice = choice.replace(" then (if ", " then\n    (if ").replace(" else (if ", " else\n    (if ")
            definitions.append(f"{prefix}def {name} (v : Nat) : E :=\n  {choice}\n")
            return f"{name} v"
        return choice

    tree(ids, 0)
    heading = "import LClawCheck\n\n/-! Expressions for every auxiliary read by the K₁,₃ subcertificates. -/\n\n"
    return heading + HEADER + "\n".join(definitions) + f"\nend {NAMESPACE}\n"


def certificate_source(batches):
    source = """import LClawSignals

/-! The groups use 18-bit packed literals, exactly as in LPack. -/

""" + HEADER + """private def mk (origin : Origin) (ls : Nat) (rs : List Nat) : Group :=
  ⟨origin, (Packed.entry ls).2, rs.map Packed.entry⟩

"""
    for i, batch in enumerate(batches):
        source += f"def batch{i} : List Group :=\n  [" + ",\n   ".join(batch) + "]\n\n"
        source += f"theorem ok{i} : valid signals batch{i} = true := by decide +kernel\n\n"
    return source + f"end {NAMESPACE}\n"


def ids_source(template):
    # The three paths of lengths two, six and ten have the same endpoints.
    edges = []
    for path in ([0, 2, 1], [0, *range(3, 8), 1], [0, *range(8, 17), 1]):
        edges.extend(set(pair) for pair in zip(path, path[1:]))
    independent = [[f for f, y in enumerate(edges) if not x & y] for x in edges]
    signs = [18 * e + f for e, fs in enumerate(independent) for f in fs if e < f]
    orders = [324 + 324 * e + 18 * f + g for e, fs in enumerate(independent)
              for f in fs for g in fs if f < g]
    keys = signs + orders
    require(len(keys) == len(set(keys)) == 1938, "unexpected allocation")
    forward = sum(i << (11 * k) for i, k in enumerate(keys))
    reverse = sum(k << (13 * i) for i, k in enumerate(keys))
    numerals = iter((hex(forward), hex(reverse)))
    source, found = re.subn(r"0x[0-9a-f]+(?= >>> )", lambda _: next(numerals), template.read_text())
    require(found == 2, "expected two table constants in LClawId.lean")
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("signals", type=Path)
    parser.add_argument("groups", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--id-template", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    ids, data = groups(args.rows, args.groups)
    require(len(data) == 1212, "unexpected number of K13 groups")
    batches = [data[i:i+96] for i in range(0, len(data), 96)]
    (args.output / "LClawSignals.lean").write_text(signal_source(args.signals, ids))
    (args.output / "LClawData.lean").write_text(certificate_source(batches))
    if args.id_template:
        (args.output / "LClawId.lean").write_text(ids_source(args.id_template))


if __name__ == "__main__":
    main()
