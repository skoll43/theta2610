#!/usr/bin/env python3
"""Trace the interleaved D2 chord-pair loop in the authenticated v3.8 encoder.

python3 -B tests/check_d2_pairs.py tests/theta2610 /tmp/d2-pairs.txt

cut archived|reverse u e1 e2 v1 v2 first offset next count
pair f g first offset next count b1 b2 [m1 m2 deltaF deltaG sign act pos]

Each marker is followed by exactly count DIMACS clauses. The cut marker
covers chord definitions. A pair runs from the first arm lookup through
the signed sum. IDs are the first unused variable at entry and exit,
and offsets count clauses from zero in the full formula. Only the first
pass is archived. The other reflects all rotations and reverses each cut.
"""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

from check_k_d2_trace import check_table, load_encoder, token


ARM1 = "in_arc_e1_pt"
ARM2 = "in_arc_e2_pt"
SUM = "_encode_signed_sum_eq_diff"
XNOR = "_xnor_lits"
DIRECT = {ARM1, ARM2, "meets_chord", "add_and", "sgn_lit", XNOR, SUM}


def check_fold(items, gates, result):
    """Check signed XNOR accumulation, including every intermediate negation."""
    lits = [x for x in items if type(x) is int]
    if len(gates) != len(lits) - 1:
        raise ValueError("Wrong number of XNOR gates")
    current = lits[0]
    for other, (a, b, z) in zip(lits[1:], gates):
        if (a, b) != (current, other):
            raise ValueError("Wrong signed XOR operands")
        current = -z
    if sum(x is False for x in items) % 2:
        current = -current
    if token(result) != token(current):
        raise ValueError("Wrong folded crossing sign")


class PairTrace:
    def __init__(self, encoder, label, dimacs):
        self.cut = encoder._encode_disk2_cut.__code__
        self.graph = encoder.G
        self.cnf = encoder.cnf
        self.label = label
        self.dimacs = dimacs
        self.output = bytearray()
        self.counts = Counter()
        self.variable = self.offset = None
        self.in_pair = False

    def emit(self, header, signals=()):
        end = self.cnf.num_vars + 1
        clauses = self.cnf.clauses[self.offset:]
        words = (*header, self.variable, self.offset, end, len(clauses), *map(token, signals))
        self.output.extend((" ".join(map(str, words)) + "\n").encode("ascii"))
        self.output.extend(self.dimacs(clauses))
        self.counts[header[0] + "_clauses"] += len(clauses)
        self.counts["variables"] += end - self.variable
        self.variable = end
        self.offset += len(clauses)

    def boundary(self, event, cut):
        if event == "call":
            if self.offset is None:
                self.variable = self.cnf.num_vars + 1
                self.offset = len(self.cnf.clauses)
                self.start = self.offset
            self.header = ("cut", self.label, cut["u"], cut["e1"], cut["e2"], cut["v1"], cut["v2"])
            chords = [f for f, edge in enumerate(self.graph.edges) if cut["u"] not in edge]
            self.expected = combinations(chords, 2)
            self.counts["cuts"] += 1
        elif event == "return":
            if (self.in_pair or next(self.expected, None) is not None or self.header is not None
                    or self.offset != len(self.cnf.clauses) or self.variable != self.cnf.num_vars + 1):
                raise ValueError("Incomplete pair coverage or unaccounted emission")

    def begin_pair(self, cut):
        if self.header is not None:
            self.emit(self.header)
            self.header = None
        f, g = cut["f"], cut["g"]
        if self.in_pair or (f, g) != next(self.expected, None):
            raise ValueError(f"Unexpected pair {f}, {g}")
        self.in_pair = True
        self.steps, self.bits, self.xors, self.extra = [], [], [], []
        self.cross = self.graph.is_indep[f][g]
        self.sign = self.act = self.pos = None
        self.counts["independent" if self.cross else "dependent"] += 1

    def __call__(self, frame, event, result):
        if frame.f_code is self.cut:
            self.boundary(event, frame.f_locals)
            return
        name = frame.f_code.co_name
        if name == "add_xor2" and self.in_pair and event == "return" and frame.f_back.f_code.co_name == XNOR:
            data = frame.f_locals
            gate = data["a"], data["b"], result
            self.xors.append(gate)
            check_table("xor", gate, self.cnf.clauses[-4:], len(self.cnf.clauses) - 4)
            return
        if name not in DIRECT or frame.f_back.f_code is not self.cut:
            return
        if event == "call":
            if name == ARM1:
                self.begin_pair(frame.f_back.f_locals)
            self.before = self.cnf.num_vars + 1, len(self.cnf.clauses)
        elif event == "return":
            self.record(name, frame.f_locals, frame.f_back.f_locals, result)

    def record(self, name, data, cut, result):
        first, start = self.before
        f, g = cut["f"], cut["g"]
        self.steps.append(name)
        if name != SUM:
            self.counts[name.lstrip("_") + "_clauses"] += len(self.cnf.clauses) - start
        if name in (ARM1, ARM2):
            k = 1 if name == ARM1 else 2
            c = cut["chords"][g]
            if (data["g"], data["f"], data["q_kind"], data["t_q"]) != (
                    g, f, c[f"x{k}_kind"], c[f"t{k}"]):
                raise ValueError(f"Wrong arm {k} query")
            self.bits.append(result)
        elif name == "meets_chord":
            key = (g, f) if len(self.bits) == 2 else (f, g)
            if (data["g"], data["f"]) != key or data["key"] != key:
                raise ValueError(f"Wrong directed meet query, expected {key}")
            self.bits.append(result)
        elif name == "add_and":
            if [data["a"], data["b"]] != self.bits[2:] or result != first:
                raise ValueError("Wrong activation operands or ID")
            check_table("and", [*self.bits[2:], result], self.cnf.clauses[start:], start)
            self.act = result
        elif name == "sgn_lit":
            if (data["e"], data["f"]) != (f, g):
                raise ValueError("Wrong crossing sign request")
            self.sign = result
        elif name == XNOR:
            factors = [cut["cf"]["delta"], cut["cg"]["delta"], self.sign]
            if list(map(token, data["items"])) != list(map(token, factors)):
                raise ValueError("Wrong crossing factors")
            check_fold(factors, self.xors, result)
            self.counts[f"xnor_{len(self.xors)}_gates"] += 1
            self.pos = result
            self.extra = factors + [self.act, self.pos]
        elif name == SUM:
            self.finish_pair(data, f, g, first, start)
        else:
            raise ValueError(name)

    def finish_pair(self, data, f, g, first, start):
        expected = [ARM1, ARM2]
        if self.cross:
            expected += ["meets_chord", "meets_chord", "add_and", "sgn_lit", XNOR]
        if self.steps != expected + [SUM]:
            raise ValueError(f"Wrong helper sequence for {f}, {g}: {self.steps}")
        if list(map(token, self.bits[:2])) != [token(data["b1"]), token(data["b2"])]:
            raise ValueError("Sum inputs differ from arm outputs")
        if data["terms"] != ([(self.act, self.pos)] if self.cross else []) or self.cnf.num_vars + 1 != first:
            raise ValueError("Wrong sum inputs or unexpected sum allocation")
        # Both branches use b1 - b2 = act * (2*pos - 1), with a zero
        # right-hand side for the empty sum.
        term = [self.act, self.pos] if self.cross else [False, False]
        check_table("leg", self.bits[:2] + term, self.cnf.clauses[start:], start)
        self.counts["one_term_clauses" if self.cross else "zero_term_clauses"] += len(self.cnf.clauses) - start
        self.emit(("pair", f, g), self.bits + self.extra)
        self.in_pair = False


def extract(ns, dimacs, supplied, label):
    graph = ns["make_theta"](2, 6, 10, "rot1")
    reverse = label == "reverse"
    if reverse:
        for rotation in graph.rotations.values():
            rotation.reverse()
    encoder = ns["HybridTKEncoder"](graph)
    trace = PairTrace(encoder, label, dimacs)
    old = sys.getprofile()
    try:
        sys.setprofile(trace)
        encoder.encode_modular(include_T=False, include_K=True, include_disk2=not reverse,
                               include_chord_leg=False)
        if reverse:
            for u, e1, e2, v1, v2 in ns["get_adjacent_edge_pairs"](graph):
                encoder._encode_disk2_cut(u, e2, e1, v2, v1, include_chord_leg=False)
    finally:
        sys.setprofile(old)
    clauses = encoder.cnf.clauses
    if trace.offset != len(clauses) or trace.counts["cuts"] != 21:
        raise ValueError("Unexpected D2 coverage")
    emitted = b"".join(line for line in trace.output.splitlines(keepends=True)
                       if not line.startswith((b"cut ", b"pair ")))
    if emitted != dimacs(clauses[trace.start:]):
        raise ValueError("Traced D2 clauses differ from final encoder output")
    if not reverse:
        archive = supplied.split(b"\n", 1)[1]
        if len(clauses) != 324141 or not archive.startswith(dimacs(clauses)):
            raise ValueError("Order, K and D2 prefix differs from archived DIMACS")
    print(label, f"D2 clauses [{trace.start},{trace.offset})", dict(trace.counts))
    return trace.output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bridge", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    ns, dimacs, supplied = load_encoder(args.bridge)
    archived = extract(ns, dimacs, supplied, "archived")
    args.output.write_bytes(archived + extract(ns, dimacs, supplied, "reverse"))


if __name__ == "__main__":
    main()
