#!/usr/bin/env python3
"""Trace chord construction in the authenticated v3.8 encoder.

python3 tests/check_d2_fields.py tests/theta2610 /tmp/d2-fields.txt
lake env lean --run tests/CheckD2Fields.lean /tmp/d2-fields.txt

One cut header records the graph, mirror bit, u, e1, e2, v1, v2 and first
fresh ID. Each residual edge has a leg row or a chord row with mode, kinds,
t1, t2, delta, and the actual primary calls s1, s2, ord(f,e1,e2). A dash
means None or an absent call. A mid row ends with two XOR records, each
containing the signed inputs, returned ID and four emitted triples.
"""

import argparse
from collections import Counter, defaultdict
from pathlib import Path
import sys

from check_k_d2_trace import load_encoder, token


def optional(value):
    return "-" if value is None else token(value)


class FieldTrace:
    """Only direct calls from _encode_disk2_cut construct its chord table.

    Nested gates used by meets_chord and _xnor_lits are out of scope.
    """

    def __init__(self, encoder, graph_name, mirrored=False):
        self.code = encoder._encode_disk2_cut.__code__
        self.cnf = encoder.cnf
        self.label = graph_name, int(mirrored)
        self.rows = []

    def __call__(self, frame, event, result):
        if frame.f_code is self.code:
            if event == "call":
                self.first = self.cnf.num_vars + 1
                self.offset = len(self.cnf.clauses)
                self.calls = defaultdict(dict)
                self.gates = defaultdict(list)
                self.count = 0
            elif event == "return":
                self.record(frame.f_locals)
            return
        if event != "return" or frame.f_code.co_name not in ("sgn_along", "ord_lit", "add_xor2"):
            return
        if frame.f_back.f_code is not self.code:
            return
        cut, call = frame.f_back.f_locals, frame.f_locals
        f = cut["f"]
        if frame.f_code.co_name == "add_xor2":
            start = self.offset + 4 * self.count
            clauses = self.cnf.clauses[start:]
            if (result != self.first + self.count or result != self.cnf.num_vars
                    or len(clauses) != 4 or any(len(c) != 3 for c in clauses)):
                raise ValueError(f"Unexpected XOR allocation at {start}")
            self.gates[f].extend([call["a"], call["b"], result])
            self.gates[f].extend(lit for clause in clauses for lit in clause)
            self.count += 1
            return
        if frame.f_code.co_name == "sgn_along":
            if call["f"] != f or call["e_idx"] not in (cut["e1"], cut["e2"]):
                raise ValueError("Wrong sign arguments")
            key = "s1" if call["e_idx"] == cut["e1"] else "s2"
            if call["sig"] != cut["sig" + key[-1]]:
                raise ValueError("Wrong orientation argument")
        else:
            if (call["e"], call["f"], call["g"]) != (f, cut["e1"], cut["e2"]):
                raise ValueError("Wrong order arguments")
            key = "ord"
        if key in self.calls[f]:
            raise ValueError(f"Duplicate {key} for edge {f}")
        self.calls[f][key] = result

    def record(self, data):
        e1, e2 = data["e1"], data["e2"]
        self.rows.append(("cut", *self.label, data["u"], e1, e2, data["v1"], data["v2"], self.first))
        chords = data["chords"]
        contacts = list(chords) + data["top_u"] + data["bot_u"]
        residual = [f for f in range(data["G"].m) if f not in (e1, e2)]
        if sorted(contacts) != residual or (self.calls.keys() | self.gates.keys()) - chords.keys():
            raise ValueError("Cut edges, hub legs and chords do not partition the graph")
        for f in residual:
            if f not in chords:
                self.rows.append(("leg", f, "top" if f in data["top_u"] else "bot"))
                continue
            c = chords[f]
            self.rows.append(("chord", f, c["mode"], c["x1_kind"], c["x2_kind"],
                              optional(c["t1"]), optional(c["t2"]), token(c["delta"]),
                              *(optional(self.calls[f].get(k)) for k in ("s1", "s2", "ord")),
                              *map(token, self.gates[f])))


def extract(ns, name, mirrored, dimacs, supplied):
    if name == "C3":
        graph = ns["Graph"](name="C3", n=3, edges=[(0, 1), (1, 2), (2, 0)], rotations={})
    else:
        graph = ns["make_theta"](2, 6, 10, "rot1")
        if mirrored:
            for rotation in graph.rotations.values():
                rotation.reverse()
    encoder = ns["HybridTKEncoder"](graph)
    trace = FieldTrace(encoder, name, mirrored)
    old = sys.getprofile()
    try:
        sys.setprofile(trace)
        pairs = ns["get_adjacent_edge_pairs"](graph)
        if name == "C3":
            for u, e1, e2, v1, v2 in pairs:
                encoder._encode_disk2_cut(u, e1, e2, v1, v2, include_chord_leg=False)
        else:
            encoder.encode_modular(include_T=False, include_K=True, include_disk2=True,
                                   include_chord_leg=False)
            if not mirrored:
                archive = supplied.split(b"\n", 1)[1]
                clauses = encoder.cnf.clauses
                if len(clauses) != 324141 or not archive.startswith(dimacs(clauses)):
                    raise ValueError("Order, K and D2 prefix differs from archived DIMACS")
        for u, e1, e2, v1, v2 in pairs:
            encoder._encode_disk2_cut(u, e2, e1, v2, v1, include_chord_leg=False)
    finally:
        sys.setprofile(old)
    return trace.rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bridge", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    ns, dimacs, supplied = load_encoder(args.bridge)
    rows = []
    for name, mirrored in (("theta", False), ("theta", True), ("C3", False)):
        rows.extend(extract(ns, name, mirrored, dimacs, supplied))
    args.output.write_text("".join(" ".join(map(str, row)) + "\n" for row in rows), encoding="ascii")
    print("Rows:", dict(Counter(row[0] for row in rows)))
    print("Chord modes:", dict(Counter(row[2] for row in rows if row[0] == "chord")))


if __name__ == "__main__":
    main()
