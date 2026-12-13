#!/usr/bin/env python3
"""Record K in emission order from the authenticated v3.8 encoder.

python3 -B tests/check_k_pairs.py tests/theta2610 /tmp/k-pairs.txt

cut mirror r x y first offset next size
pair z w e1 e2 f1 f2 first offset andStart sumStart next size b1 b2 terms
term e f i j epsZ epsW m1 m2 sign act pos guards...

Each cut row precedes exactly the K1 clauses for that cut. A pair row
precedes its term rows, then all its DIMACS clauses, including both arcs.
A guard is value:literals, with commas between literals. ID cursors denote
the first unused ID. Offsets are zero-based in the complete CNF.
"""

import argparse
from collections import Counter
from pathlib import Path
import sys

from check_k_d2_trace import check_table, load_encoder, token


class Pairs:
    def __init__(self, encoder, mirror, dimacs):
        self.cut = encoder._encode_cut.__code__
        self.pair = encoder._encode_k2_pair.__code__
        self.guard = encoder._term_guard_lits.__code__
        self.balance = encoder._encode_signed_sum_eq_diff.__code__
        self.cnf = encoder.cnf
        self.graph = encoder.G
        self.dimacs = dimacs
        self.mirror = int(mirror)
        self.rows = bytearray()
        self.counts = Counter()
        self.pending = None
        self.active = False

    def row(self, *fields):
        self.rows.extend((" ".join(map(str, fields)) + "\n").encode("ascii"))

    def cursor(self):
        return self.cnf.num_vars + 1, len(self.cnf.clauses)

    def begin_pair(self, data):
        self.first, self.offset = self.cursor()
        if self.pending is not None:
            r, first, off = self.pending
            self.row("cut", self.mirror, r, *self.graph.edges[r], first, off,
                     self.first, self.offset - off)
            self.rows.extend(self.dimacs(self.cnf.clauses[off:]))
            self.counts["K1_clauses"] += self.offset - off
            self.pending = None
        if self.active or data["r"] != self.r:
            raise ValueError("Unexpected nested pair or wrong cut")
        self.active = True
        self.arcs, self.meets, self.calls = [], [], []
        self.terms, self.guards = None, {}
        self.gate = None
        self.header = [data[k] for k in ("z", "w", "e1", "e2", "f1", "f2")]
        z, w, e1, e2, f1, f2 = self.header
        if (data["P1"], data["P2"], data["Q1"], data["Q2"]) != (
                (e1, z), (e2, z), (f1, w), (f2, w)):
            raise ValueError("Wrong pair labels")
        self.counts["pairs"] += 1

    def direct(self, name, data, parent, result):
        if name == "in_arc":
            x = parent["Q1"] if not self.arcs else parent["Q2"]
            if (data["X"], data["P"], data["Q"]) != (x, parent["P1"], parent["P2"]):
                raise ValueError("Wrong arc query")
            self.arcs.append(token(result))
            self.and_start, self.and_off = self.cursor()
        elif name == "meets_leg_lit":
            self.meets.append((data["f"], data["e"], data["z"], token(result)))
        elif name == "add_and":
            if self.gate is not None or len(self.meets) != 2:
                raise ValueError("Unexpected AND")
            if [token(data["a"]), token(data["b"])] != [m[3] for m in self.meets]:
                raise ValueError("AND operands differ from directed meetings")
            check_table("and", [data["a"], data["b"], result], self.cnf.clauses[-3:],
                        len(self.cnf.clauses) - 3)
            self.gate = result
            self.counts["and_gates"] += 1
        elif name == "sgn_lit":
            e, f = parent["e"], parent["f"]
            if (data["e"], data["f"]) != (e, f):
                raise ValueError("Wrong crossing sign operands")
            m1, m2 = parent["m1"], parent["m2"]
            if self.meets != [(f, e, parent["z"], token(m1)), (e, f, parent["w"], token(m2))]:
                raise ValueError("Wrong directed leg queries")
            act = m2 if m1 is True else m1 if m2 is True else self.gate
            if (self.gate is None) != (m1 is True or m2 is True) or token(act) != token(parent["act"]):
                raise ValueError("Wrong activation or gate reuse")
            eps = parent["eps_z"], parent["eps_w"]
            i, j = parent["is_e1"], parent["is_f1"]
            self.calls.append((e, f, int(i), int(j), *eps, token(m1), token(m2),
                               token(result), token(act)))
            self.counts[f"constant_meetings_{int(m1 is True) + int(m2 is True)}"] += 1
            self.counts["flipped" if eps[0] != eps[1] else "preserved"] += 1
            self.meets = []
            self.gate = None

    def begin_sum(self, data):
        if self.terms is not None or self.meets or self.gate is not None:
            raise ValueError("Incomplete terms or duplicate signed sum")
        self.sum_start, self.sum_off = self.cursor()
        if self.arcs != [token(data["b1"]), token(data["b2"])]:
            raise ValueError("Wrong arc inputs to the signed sum")
        self.terms = [(token(a), token(p)) for a, p in data["terms"]]
        if len(self.calls) != len(self.terms):
            raise ValueError("Missing or extra signed term")
        self.counts[f"pairs_{len(self.terms)}_terms"] += 1
        self.counts["arc_clauses"] += self.and_off - self.offset
        self.counts["and_clauses"] += self.sum_off - self.and_off

    def record_guard(self, data, result):
        key = token(data["act"]), token(data["pos"])
        v = data["val"]
        if key not in self.terms or v not in (-1, 0, 1):
            raise ValueError("Unexpected term guard request")
        if (result is None) != (key[0] == "T" and v == 0):
            raise ValueError("Wrong impossible-value branch")
        guards = self.guards.setdefault(key, {})
        if guards.setdefault(v, result) != result:
            raise ValueError("Repeated term guard changed")

    def finish_pair(self):
        if self.terms is None:
            raise ValueError("Pair with no signed sum")
        end, stop = self.cursor()
        self.row("pair", *self.header, self.first, self.offset, self.and_start, self.sum_start,
                 end, stop - self.offset, *self.arcs, len(self.terms))
        for call, (act, pos) in zip(self.calls, self.terms):
            sign = int(call[8])
            if call[9] != act or int(pos) != sign * call[4] * call[5]:
                raise ValueError("Sign correction or activations disagree with sum")
            guards = self.guards[(act, pos)]
            if set(guards) != {-1, 0, 1}:
                raise ValueError("Missing term guard cases")
            rendered = [f"{v}:" + ",".join(map(token, guards[v]))
                        for v in (-1, 0, 1) if guards[v] is not None]
            self.row("term", *call, pos, *rendered)
        self.rows.extend(self.dimacs(self.cnf.clauses[self.offset:]))
        self.counts["indicators"] += end - self.sum_start
        self.counts["sum_clauses"] += stop - self.sum_off
        self.active = False

    def __call__(self, frame, event, result):
        if event not in ("call", "return"):
            return
        code = frame.f_code
        if code is self.cut:
            if event == "call":
                self.r = frame.f_locals["r"]
                self.pending = (self.r, *self.cursor())
                self.counts["cuts"] += 1
            elif self.pending is not None or self.active:
                raise ValueError("Incomplete K cut")
        elif code is self.pair:
            if event == "call":
                self.begin_pair(frame.f_locals)
            else:
                self.finish_pair()
        elif self.active:
            if code is self.balance and event == "call":
                self.begin_sum(frame.f_locals)
            elif code is self.guard and event == "return":
                self.record_guard(frame.f_locals, result)
            elif event == "return" and frame.f_back.f_code is self.pair:
                self.direct(code.co_name, frame.f_locals, frame.f_back.f_locals, result)


def extract(ns, dimacs, supplied, mirror):
    graph = ns["make_theta"](2, 6, 10, "rot1")
    if mirror:
        for rotation in graph.rotations.values():
            rotation.reverse()
    encoder = ns["HybridTKEncoder"](graph)
    trace = Pairs(encoder, mirror, dimacs)
    previous = sys.getprofile()
    try:
        sys.setprofile(trace)
        encoder.encode_modular(include_T=False, include_K=True, include_disk2=False)
    finally:
        sys.setprofile(previous)
    if trace.counts["cuts"] != 18 or trace.counts["pairs"] != 2778 or trace.cursor() != (49771, 249455):
        raise ValueError("Missing K cuts, pairs, clauses or IDs")
    clauses = encoder.cnf.clauses
    emitted = b"".join(line for line in trace.rows.splitlines(keepends=True)
                       if not line.startswith((b"cut ", b"pair ", b"term ")))
    if emitted != dimacs(clauses[15288:]):
        raise ValueError("Trace does not cover K in emission order")
    if not mirror and not supplied.split(b"\n", 1)[1].startswith(dimacs(clauses)):
        raise ValueError("Order and K prefix differs from the archived DIMACS")
    print("mirror" if mirror else "archived", dict(trace.counts))
    return trace.rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bridge", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    ns, dimacs, supplied = load_encoder(args.bridge)
    args.output.write_bytes(extract(ns, dimacs, supplied, False) + extract(ns, dimacs, supplied, True))


if __name__ == "__main__":
    main()
