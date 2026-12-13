#!/usr/bin/env python3
"""Trace the original K comparisons, K1 stars and K2 arc membership gates.

python3 -B tests/check_k_ports.py tests/theta2610 /tmp/k-ports.txt

The first run matches the archived DIMACS prefix. The second reflects all
vertex rotations. Every prec row represents a request by a star or an arc.
A swap records the additional canonical subcall. Each prec/star/arc row ends
with first unused ID, zero-based clause offset and number of DIMACS rows to
follow. A tail skips K2 terms and signed sums after both arc computations.
"""

import argparse
from collections import Counter
from pathlib import Path
import sys

from check_k_d2_trace import check_table, load_encoder, token


def flip(x):
    return not x if type(x) is bool else -x


class Trace:
    def __init__(self, enc, mirror, dimacs):
        self.cut = enc._encode_cut.__code__
        self.pair = enc._encode_k2_pair.__code__
        self.mirror = int(mirror)
        self.cnf = enc.cnf
        self.dimacs = dimacs
        self.rows = bytearray()
        self.counts = Counter()
        self.bits = []
        self.nested = None
        self.gate_ids = {}
        self.gate_keys = {}

    def row(self, *fields):
        self.rows.extend((" ".join(map(str, fields)) + "\n").encode("ascii"))

    def advance(self):
        self.first = self.cnf.num_vars + 1
        self.offset = len(self.cnf.clauses)

    def emit(self, kind, *fields, ids, size):
        if (self.cnf.num_vars + 1 != self.first + ids or
                len(self.cnf.clauses) != self.offset + size):
            raise ValueError(f"{kind} allocation mismatch at clause {self.offset}")
        self.row(kind, *fields, self.first, self.offset, size)
        self.rows.extend(self.dimacs(self.cnf.clauses[self.offset:]))
        self.counts[kind] += 1
        self.counts[kind + "_clauses"] += size
        self.advance()

    def prec(self, frame, result):
        data = frame.f_locals
        p, q = data["P"], data["Q"]
        if frame.f_back.f_code is frame.f_code:
            if self.nested is not None:
                raise ValueError("Unexpected recursive depth")
            self.nested = (data, result)
            return
        if p > q:
            if self.nested is None:
                raise ValueError("Missing canonical call")
            canonical, value = self.nested
            self.nested = None
            if token(flip(value)) != token(result):
                raise ValueError("Wrong sign after reversal")
            self.counts["swaps"] += 1
        else:
            canonical, value = data, result
            if self.nested is not None:
                raise ValueError("Unexpected reversal")
        key = min(p, q), max(p, q)
        if p == q or (canonical["P"], canonical["Q"]) != key or canonical["key"] != key:
            raise ValueError("Incorrect canonical key")
        hit = key in self.cache
        if hit != ("e" not in canonical):
            raise ValueError("Unexpected prec cache branch")
        if hit:
            self.counts["hits"] += 1
        stored = self.cache.setdefault(key, token(value))
        if stored != token(value) or token(data["prec_cache"][key]) != stored:
            raise ValueError("Cached result changed")
        gate = "p" in canonical
        owner = self.r, key
        if gate:
            if hit or value != self.first or not 1939 <= value < 49771:
                raise ValueError("Wrong fresh comparison ID")
            if owner in self.gate_ids or value in self.gate_keys:
                raise ValueError("Duplicate cut/key or comparison ID")
            self.gate_ids[owner] = value
            self.gate_keys[value] = owner
            args = [canonical[k] for k in ("Lp", "Lq", "O", "p")]
            check_table("prec", args, self.cnf.clauses[self.offset:], self.offset)
            self.counts["gates"] += 1
        elif not hit:
            self.counts["constants" if type(value) is bool else "signed"] += 1
            if p[0] == q[0]:
                self.counts["same_edge"] += 1
        if owner in self.gate_ids:
            if self.gate_ids[owner] != value or self.gate_keys.get(value) != owner:
                raise ValueError("Gate ID changed on a repeated comparison")
        elif type(value) is int and abs(value) >= 1939:
            raise ValueError("Unregistered auxiliary comparison ID")
        self.bits.append(result)
        self.emit("prec", *p, *q, int(p > q), int(hit), token(result),
                  ids=int(gate), size=6 * int(gate))

    def triple(self, data):
        vals = list(map(token, self.bits))
        if len(vals) != 3 or vals != list(map(token, data["vals"])):
            raise ValueError("Wrong comparison triple")
        parity = 1 ^ (sum(v is True for v in self.bits) % 2)
        lits = [v for v in self.bits if type(v) is int]
        if parity != data["parity"] or lits != data["lits"]:
            raise ValueError("Wrong folded parity or signed literals")
        self.bits = []
        return vals, parity, len(lits)

    def __call__(self, frame, event, result):
        if frame.f_code is self.cut:
            if event == "call":
                self.advance()
                self.cache = {}
                r = frame.f_locals["r"]
                self.r = r
                self.row("cut", self.mirror, r, *frame.f_locals["self"].G.edges[r],
                         self.first, self.offset)
                self.counts["cuts"] += 1
            elif event == "return":
                if (self.bits or self.nested is not None or
                        len(self.cache) != len(frame.f_locals["prec_cache"]) or
                        (self.first, self.offset) != (self.cnf.num_vars + 1, len(self.cnf.clauses))):
                    raise ValueError("Incomplete K cut trace")
                self.row("end", self.first, self.offset)
            return
        if event != "return":
            return
        name = frame.f_code.co_name
        if name == "prec":
            self.prec(frame, result)
        elif name in ("add_xor_one", "add_xor_zero") and frame.f_back.f_code is self.cut:
            data = frame.f_back.f_locals
            check_table("K1", self.bits, self.cnf.clauses[self.offset:], self.offset)
            vals, parity, n = self.triple(data)
            if not n or (name == "add_xor_one") != bool(parity):
                raise ValueError("Wrong K1 XOR call")
            self.counts[f"star_{n}_lits"] += 1
            self.emit("star", data["z"], data["a"], data["b"], data["c"], *vals, parity,
                      ids=0, size=1 << (n - 1))
        elif name == "in_arc" and frame.f_back.f_code is self.pair:
            data = frame.f_locals
            vals, parity, n = self.triple(data)
            gates = max(0, n - 1)
            self.counts[f"arc_{n}_lits"] += 1
            self.emit("arc", *data["X"], *data["P"], *data["Q"], *vals, parity, token(result),
                      ids=gates, size=4 * gates)
        elif frame.f_code is self.pair:
            # The rest of this K2 pair is outside the port check.
            self.row("tail", self.cnf.num_vars + 1 - self.first,
                     len(self.cnf.clauses) - self.offset)
            self.advance()
            self.counts["tails"] += 1


def extract(ns, dimacs, supplied, mirror):
    graph = ns["make_theta"](2, 6, 10, "rot1")
    if mirror:
        for rotation in graph.rotations.values():
            rotation.reverse()
    encoder = ns["HybridTKEncoder"](graph)
    trace = Trace(encoder, mirror, dimacs)
    old = sys.getprofile()
    try:
        sys.setprofile(trace)
        encoder.encode_modular(include_T=False, include_K=True, include_disk2=False)
    finally:
        sys.setprofile(old)
    if trace.counts["cuts"] != 18 or trace.counts["arc"] != 2 * trace.counts["tails"]:
        raise ValueError("Missing K calls")
    if len(trace.gate_ids) != 7211 or len(trace.gate_keys) != 7211:
        raise ValueError("Expected 7211 distinct comparison IDs per orientation")
    trace.counts["distinct_gate_ids"] = len(trace.gate_keys)
    if not mirror:
        clauses = encoder.cnf.clauses
        if len(clauses) != 249455 or not supplied.split(b"\n", 1)[1].startswith(dimacs(clauses)):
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
