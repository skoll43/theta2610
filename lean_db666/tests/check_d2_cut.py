#!/usr/bin/env python3
"""Extract Θ(2,6,10) rot1 cut data for tests/CheckD2Cut.lean.

python3 tests/check_d2_cut.py tests/theta2610 cuts.txt
lake env lean --run tests/CheckD2Cut.lean cuts.txt
"""

import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

from check_k_d2_trace import load_encoder


def cut_rows(data, graph, mirrored, calls):
    u, e1, e2 = data["u"], data["e1"], data["e2"]
    sig1, sig2 = data["sig1"], data["sig2"]
    yield "cut", int(mirrored), u, e1, e2, data["v1"], data["v2"], sig1, sig2
    for name in ("top_u", "bot_u", "cv1", "cv2"):
        corner = data[name]
        if isinstance(corner, dict):
            if list(corner.values()) != list(range(len(corner))):
                raise ValueError(f"Nonconsecutive {name} indices")
        yield name, *corner

    legs = data["top_u"] + data["bot_u"]
    chords = data["chords"]
    residual = [f for f in range(graph.m) if f not in (e1, e2)]
    if sorted(legs + list(chords)) != residual:
        raise ValueError(f"Incomplete or overlapping contacts at {u}, {e1}, {e2}")
    yield "contacts", *("leg" if f in legs else chords[f]["mode"] for f in residual)

    # Replay the encoder's own closures on every valid argument, including
    # orders omitted due to caching. Check actual calls used the same signs.
    lookup = {}
    for edge, sig in ((e1, sig1), (e2, sig2)):
        independent = graph.indep[edge]
        yield "independent", *independent
        signs = {f: data["sgn_along"](f, edge, sig) for f in independent}
        orders = {(f, g): data["ord_along"](edge, sig, f, g)
                  for f, g in permutations(independent, 2)}
        yield "signs", *signs.values()
        yield "orders", *orders.values()
        lookup[edge] = sig, signs, orders
    for edge, direction, key, result in calls:
        expected, signs, orders = lookup[edge]
        value = orders[key] if isinstance(key, tuple) else signs[key]
        if direction != expected or result != value:
            raise ValueError(f"Orientation mismatch at {u}, {e1}, {e2}, {key}")


def extract(ns, mirrored, dimacs, supplied):
    graph = ns["make_theta"](2, 6, 10, "rot1")
    if mirrored:
        for rot in graph.rotations.values():
            rot.reverse()
    encoder = ns["HybridTKEncoder"](graph)
    rows, calls = [], []

    def capture(frame, event, result):
        if event != "return":
            return
        name = frame.f_code.co_name
        if name in ("sgn_along", "ord_along"):
            data = frame.f_locals
            key = data["f"] if name == "sgn_along" else (data["f"], data["g"])
            calls.append((data["e_idx"], data["sig"], key, result))
        elif name == "_encode_disk2_cut":
            rows.extend(cut_rows(frame.f_locals, graph, mirrored, calls))
            calls.clear()

    old = sys.getprofile()
    try:
        sys.setprofile(capture)
        encoder.encode_modular(include_T=False, include_K=True, include_disk2=True,
                               include_chord_leg=False)
        if not mirrored:
            archived = supplied.split(b"\n", 1)[1]
            if len(encoder.cnf.clauses) != 324141 or not archived.startswith(dimacs(encoder.cnf.clauses)):
                raise ValueError("Order, K and D2 prefix differs from archived DIMACS")
        # Traverse the same paths in reverse. These additional calls are tests,
        # independent of the archived formula and its auxiliary numbering.
        for u, e1, e2, v1, v2 in ns["get_adjacent_edge_pairs"](graph):
            encoder._encode_disk2_cut(u, e2, e1, v2, v1, include_chord_leg=False)
    finally:
        sys.setprofile(old)
    return rows


def triangle_rows(ns):
    """C3 exercises both v1v2 directions, absent in the triangle-free theta graph."""
    graph = ns["Graph"](name="C3", n=3, edges=[(0, 1), (1, 2), (2, 0)], rotations={})
    encoder = ns["HybridTKEncoder"](graph)
    rows = []

    def capture(frame, event, result):
        if event != "return" or frame.f_code.co_name != "_encode_disk2_cut":
            return
        data = frame.f_locals
        (edge, fields), = data["chords"].items()
        if (fields["mode"], fields["x1_kind"], fields["x2_kind"],
                fields["t1"], fields["t2"]) != ("v1v2", "v1", "v2", None, None):
            raise ValueError("Unexpected ports for the triangle")
        rows.append(("C3", data["u"], data["v1"], data["v2"], edge, int(fields["delta"])))

    old = sys.getprofile()
    try:
        sys.setprofile(capture)
        for u, e1, e2, v1, v2 in ns["get_adjacent_edge_pairs"](graph):
            encoder._encode_disk2_cut(u, e1, e2, v1, v2, include_chord_leg=False)
            encoder._encode_disk2_cut(u, e2, e1, v2, v1, include_chord_leg=False)
    finally:
        sys.setprofile(old)
    if len(rows) != 6 or sum(row[-1] for row in rows) != 3:
        raise ValueError("Expected three triangle cuts per orientation")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bridge", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    ns, dimacs, supplied = load_encoder(args.bridge)
    rows = extract(ns, False, dimacs, supplied) + extract(ns, True, dimacs, supplied)
    cuts = [row for row in rows if row[0] == "cut"]
    if len(cuts) != 84 or len(set(cuts)) != 84:
        raise ValueError("Expected 21 cuts in four orientations")
    modes = Counter(item for row in rows if row[0] == "contacts" for item in row[1:])
    extra = triangle_rows(ns)
    args.output.write_text("".join(" ".join(map(str, row)) + "\n" for row in rows + extra), encoding="ascii")
    print("21 archived cuts and 63 reversal checks")
    print("Additional C3 cases", len(extra))
    print("Orientation pairs:", dict(Counter(row[-2:] for row in cuts)))
    print("Residual edges:", dict(modes))
    for label in ("signs", "orders"):
        print(label, sum(len(row) - 1 for row in rows if row[0] == label))


if __name__ == "__main__":
    main()
