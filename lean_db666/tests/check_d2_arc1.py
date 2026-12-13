#!/usr/bin/env python3
"""Trace in_arc_e1_pt in the authenticated v3.8 encoder.

python3 -B tests/check_d2_arc1.py tests/theta2610 /tmp/d2-arc1.txt

cut archived|legs u e1 e2 v1 v2 first
arc pair|leg|repeat f g vertex guard fk t1 q_kind t_q hit next result O1 [22 literals]

'first' starts the chord table. 'next' is the free ID before this call.
'-' denotes an absent field. A miss defining a fresh result appends all
six clause bodies (3,3,4,4,4,4). A guard is the actual signed prefix of
the consuming equation, which is active when the guard is false. Each
cut ends with one synthetic cache hit using the original closure.
"""

import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

from check_k_d2_trace import check_table, load_encoder, token


def optional(value):
    return "-" if value is None else token(value)


def expected_calls(graph, data):
    u, v1, v2 = data["u"], data["v1"], data["v2"]
    chords = [f for f, edge in enumerate(graph.edges) if u not in edge]
    for f, g in combinations(chords, 2):
        yield f, g, None
    if data["include_chord_leg"]:
        for f in chords:
            for z in range(graph.n):
                if z not in (u, v1, v2):
                    for g in graph.incident[z]:
                        if u not in graph.edges[g] and v1 not in graph.edges[g]:
                            yield f, g, z


def check_opposite(t1, tq, guard, xors):
    """The same-edge shortcut is used geometrically only in an active branch."""
    if guard is None:
        if tq != -t1:
            raise ValueError("Unguarded same-edge call needs opposite ports")
        return
    order, sign = xors[t1]
    if abs(order) != abs(guard) or abs(sign) != abs(tq) or abs(order) == abs(sign):
        raise ValueError("Same-edge operands disagree with the defining XOR")
    for x, y in product((False, True), repeat=2):
        assignment = {abs(order): x, abs(sign): y}

        def read(lit):
            return assignment[abs(lit)] == (lit > 0)

        bank = read(order) != read(sign)
        active = not read(guard)
        if active != (bank != read(tq)):
            raise ValueError("Wrong guard for opposite ports")


class ArcTrace:
    def __init__(self, encoder, label):
        self.encoder = encoder
        self.cut = encoder._encode_disk2_cut.__code__
        self.cnf = encoder.cnf
        self.label = label
        self.rows = []
        self.stats = Counter()

    def __call__(self, frame, event, result):
        if frame.f_code is self.cut:
            if event == "call":
                data = frame.f_locals
                self.expected = expected_calls(self.encoder.G, data)
                self.cache, self.xors = {}, {}
                self.repeat = self.pending = None
                self.rows.append(("cut", self.label, data["u"], data["e1"], data["e2"],
                                  data["v1"], data["v2"], self.cnf.num_vars + 1))
                self.stats["cuts"] += 1
            elif event == "return":
                self.finish(frame.f_locals)
            return
        name = frame.f_code.co_name
        if name == "in_arc_e1_pt":
            if event == "call":
                if self.pending is not None:
                    raise ValueError("Missing consuming leg equation")
                self.first = self.cnf.num_vars + 1
                self.offset = len(self.cnf.clauses)
                self.orders = []
            elif event == "return":
                self.record(frame.f_locals, frame.f_back.f_locals, result)
        elif name == "emit_chord_leg_eq" and self.pending is not None:
            if event == "call":
                self.consumer = len(self.cnf.clauses)
            elif event == "return":
                self.consume(frame.f_locals)
        elif event == "return" and name == "ord_along" and frame.f_back.f_code.co_name == "in_arc_e1_pt":
            d = frame.f_locals
            self.orders.append((d["e_idx"], d["sig"], d["f"], d["g"], result))
        elif event == "return" and name == "add_xor2" and frame.f_back.f_code is self.cut:
            # Recover actual mid chord definitions, used for same-edge queries.
            d = frame.f_locals
            self.xors[result] = d["a"], d["b"]
            check_table("xor", (d["a"], d["b"], result), self.cnf.clauses[-4:],
                        len(self.cnf.clauses) - 4)

    def leg_guard(self, cut, g, vertex, tq):
        tail, head = self.encoder.G.edges[g]
        sign = cut["sig1"] * self.encoder.sgn_lit(g, cut["e1"])
        if cut["s1_g"] != sign or tq != (sign if vertex == tail else -sign):
            raise ValueError("Wrong signed leg bank")
        if cut["v2"] in (tail, head):
            return None
        order = self.encoder.ord_lit(g, cut["e1"], cut["e2"])
        if cut["o_g"] != order:
            raise ValueError("Wrong leg order")
        return -order if vertex == tail else order

    def consume(self, data):
        result, guard = self.pending
        prefix = () if guard is None else (guard,)
        if tuple(data["guard"]) != prefix or token(data["q_in"]) != token(result):
            raise ValueError("Consumer did not receive the expected result and guard")
        clauses = self.cnf.clauses[self.consumer:]
        if not clauses or any(c[:len(prefix)] != prefix for c in clauses):
            raise ValueError("Guard missing on consuming equation")
        self.pending = None

    def record(self, data, cut, result):
        f, g = data["f"], data["g"]
        fk, t1 = data["fk"], data["t1_f"]
        qk, tq = data["q_kind"], data["t_q"]
        vertex = cut.get("z")
        if (f, g, vertex) != next(self.expected, None):
            raise ValueError(f"Unexpected arc query {f}, {g}, {vertex}")
        if (fk, t1) != (cut["chords"][f]["x1_kind"], cut["chords"][f]["t1"]):
            raise ValueError("Wrong chord endpoint")
        guard = None
        if vertex is None:
            context = "pair"
            chord = cut["chords"][g]
            if (qk, tq) != (chord["x1_kind"], chord["t1"]):
                raise ValueError("Wrong chord query")
        else:
            context = "leg"
            if qk != "e1":
                raise ValueError("Leg query at a corner")
            guard = self.leg_guard(cut, g, vertex, tq)
            self.pending = result, guard
            if f == g:
                check_opposite(t1, tq, guard, self.xors)
                self.stats["same_guarded" if guard is not None else "same_unguarded"] += 1
        if (fk == "v1") != (t1 is None) or (qk == "v1") != (tq is None):
            raise ValueError("Bank literal and endpoint kind disagree")
        key = (f, t1, g, tq) if fk == qk == "e1" and f != g else None
        hit = key in self.cache
        fresh = key is not None and not hit
        if data.get("key") != key or fresh != ("O1" in data):
            raise ValueError("Wrong cache key or hit status")
        clauses = self.cnf.clauses[self.offset:]
        if self.cnf.num_vars != self.first - 1 + int(fresh) or len(clauses) != 6 * int(fresh):
            raise ValueError("Unexpected allocation for arc query")
        if fresh:
            e, sig = cut["e1"], cut["sig1"]
            order = self.encoder.ord_lit(e, f, g) if sig == 1 else self.encoder.ord_lit(e, g, f)
            if self.orders != [(e, sig, f, g, order)] or data["O1"] != order:
                raise ValueError("Wrong ord_along arguments or result")
            if data["z"] != self.first or list(map(len, clauses)) != [3, 3, 4, 4, 4, 4]:
                raise ValueError("Invalid bank gate")
            if guard is not None and any(abs(guard) == abs(l) for c in clauses for l in c):
                raise ValueError("An unconditional gate depends on the consumer guard")
            check_table("e1", (t1, tq, order, self.first), clauses, self.offset)
            self.cache[key] = self.first
            if self.repeat is None:
                self.repeat = key
        elif self.orders:
            raise ValueError("Unexpected order call on a shortcut or hit")
        if key is not None:
            expected = self.cache[key]
        elif fk == "v1":
            expected = cut["cv1"][f] < cut["cv1"][g] if qk == "v1" else tq
        else:
            expected = -t1
        if token(result) != token(expected) or self.cache != data["e1_cache"]:
            raise ValueError("Unexpected arc result or cache contents")
        self.rows.append(("arc", context, f, g, "-" if vertex is None else vertex,
                          optional(guard), fk, optional(t1), qk, optional(tq), int(hit),
                          self.first, token(result), optional(data.get("O1")),
                          *(token(l) for c in clauses for l in c)))
        self.stats[context] += 1
        self.stats["guarded"] += int(guard is not None)
        self.stats["guarded_gates"] += int(guard is not None and fresh)
        self.stats["hits"] += int(hit)
        self.stats["gates"] += int(fresh)
        self.stats["clauses"] += len(clauses)

    def finish(self, data):
        if next(self.expected, None) is not None or self.pending is not None:
            raise ValueError("Incomplete arc query sequence")
        # The profiler is suspended in this callback. Exercise the still-live
        # closure once more, without changing any variable, clause or cache.
        f, t1, g, tq = self.repeat
        first, offset = self.cnf.num_vars + 1, len(self.cnf.clauses)
        result = data["in_arc_e1_pt"](g, "e1", tq, f)
        if (result != self.cache[self.repeat] or data["e1_cache"] != self.cache
                or self.cnf.num_vars + 1 != first or len(self.cnf.clauses) != offset):
            raise ValueError("Repeated lookup did not reuse the original output")
        self.rows.append(("arc", "repeat", f, g, "-", "-", "e1", token(t1), "e1",
                          token(tq), 1, first, token(result), "-"))
        self.stats["synthetic_hits"] += 1


def extract(ns, label, dimacs, supplied):
    encoder = ns["HybridTKEncoder"](ns["make_theta"](2, 6, 10, "rot1"))
    trace = ArcTrace(encoder, label)
    old = sys.getprofile()
    try:
        sys.setprofile(trace)
        encoder.encode_modular(include_T=False, include_K=True, include_disk2=True,
                               include_chord_leg=(label == "legs"))
    finally:
        sys.setprofile(old)
    if label == "archived":
        clauses = encoder.cnf.clauses
        if len(clauses) != 324141 or not supplied.split(b"\n", 1)[1].startswith(dimacs(clauses)):
            raise ValueError("Order, K and D2 prefix differs from archived DIMACS")
    print(label, dict(trace.stats))
    return trace.rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bridge", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    ns, dimacs, supplied = load_encoder(args.bridge)
    rows = extract(ns, "archived", dimacs, supplied) + extract(ns, "legs", dimacs, supplied)
    args.output.write_text("".join(" ".join(map(str, row)) + "\n" for row in rows), encoding="ascii")


if __name__ == "__main__":
    main()
