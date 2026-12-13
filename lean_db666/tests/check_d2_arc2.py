#!/usr/bin/env python3
"""Trace in_arc_e2_pt from the authenticated v3.8 encoder.

python3 -B tests/check_d2_arc2.py tests/theta2610 /tmp/d2-arc2.txt

cut archived|legs|reverse u e1 e2 v1 v2 first
arc pair|leg|repeat f g vertex guard fk t2 q_kind t_q hit next result O2 [22 literals]

The second comparison uses ord_along(e2,sig2,g,f). The guard belongs to
the consuming leg equation. A fresh definition always emits the six
clauses, in source order, even for a guarded call. '-' means absent.
Only the archived pass is matched to DIMACS. Reverse traverses the cuts
backwards with all rotations reflected. Each repeat is synthetic.
"""

import argparse
from pathlib import Path
import sys

from check_d2_arc1 import ArcTrace, check_opposite, expected_calls, optional
from check_k_d2_trace import check_table, load_encoder, token


class SecondArcTrace(ArcTrace):
    def __call__(self, frame, event, result):
        name = frame.f_code.co_name
        if frame.f_code is self.cut:
            super().__call__(frame, event, result)
            if event == "call":
                # Apply the same incidence filter to the other outer vertex.
                d = frame.f_locals
                cut = dict(d, v1=d["v2"], v2=d["v1"])
                self.expected = expected_calls(self.encoder.G, cut)
        elif name == "in_arc_e2_pt":
            if event == "call":
                if self.pending is not None:
                    raise ValueError("Missing consuming equation")
                self.first = self.cnf.num_vars + 1
                self.offset = len(self.cnf.clauses)
                self.orders = []
            elif event == "return":
                self.record(frame.f_locals, frame.f_back.f_locals, result)
        elif name == "ord_along" and event == "return" and frame.f_back.f_code.co_name == "in_arc_e2_pt":
            d = frame.f_locals
            self.orders.append((d["e_idx"], d["sig"], d["f"], d["g"], result))
        elif name in ("add_xor2", "emit_chord_leg_eq"):
            # Reuse the actual XOR definition and consumer-prefix checks.
            super().__call__(frame, event, result)

    def leg_guard(self, cut, g, vertex, tq):
        tail, head = self.encoder.G.edges[g]
        sign = cut["sig2"] * self.encoder.sgn_lit(g, cut["e2"])
        if cut["s2_g"] != sign or tq != (sign if vertex == tail else -sign):
            raise ValueError("Wrong second-arm leg bank")
        if cut["v1"] in (tail, head):
            return None
        order = self.encoder.ord_lit(g, cut["e1"], cut["e2"])
        if cut["o_g"] != order:
            raise ValueError("Wrong leg order")
        return order if vertex == tail else -order

    def record(self, data, cut, result):
        f, g = data["f"], data["g"]
        fk, t2 = data["fk"], data["t2_f"]
        qk, tq = data["q_kind"], data["t_q"]
        vertex = cut.get("z")
        if (f, g, vertex) != next(self.expected, None):
            raise ValueError(f"Unexpected arc query {f}, {g}, {vertex}")
        if (fk, t2) != (cut["chords"][f]["x2_kind"], cut["chords"][f]["t2"]):
            raise ValueError("Wrong second chord endpoint")
        guard = None
        if vertex is None:
            context = "pair"
            chord = cut["chords"][g]
            if (qk, tq) != (chord["x2_kind"], chord["t2"]):
                raise ValueError("Wrong second chord query")
        else:
            context = "leg"
            if qk != "e2":
                raise ValueError("Leg query at a corner")
            guard = self.leg_guard(cut, g, vertex, tq)
            self.pending = result, guard
            if f == g:
                # The stored t2 negates its XOR. Complementing both ports
                # preserves opposition and exposes the positive gate ID.
                check_opposite(-t2, -tq, guard, self.xors)
                self.stats["same_guarded" if guard is not None else "same_unguarded"] += 1
        if (fk == "v2") != (t2 is None) or (qk == "v2") != (tq is None):
            raise ValueError("Bank literal and endpoint kind disagree")
        key = (f, t2, g, tq) if fk == qk == "e2" and f != g else None
        hit = key in self.cache
        fresh = key is not None and not hit
        if data.get("key") != key or fresh != ("O2" in data):
            raise ValueError("Wrong second-arm cache key or hit status")
        clauses = self.cnf.clauses[self.offset:]
        if self.cnf.num_vars != self.first - 1 + int(fresh) or len(clauses) != 6 * int(fresh):
            raise ValueError("Unexpected allocation for arc query")
        if fresh:
            e, sig = cut["e2"], cut["sig2"]
            order = self.encoder.ord_lit(e, g, f) if sig == 1 else self.encoder.ord_lit(e, f, g)
            if self.orders != [(e, sig, g, f, order)] or data["O2"] != order:
                raise ValueError("Wrong ord_along(e2, sig2, g, f) arguments or result")
            if data["z"] != self.first or list(map(len, clauses)) != [3, 3, 4, 4, 4, 4]:
                raise ValueError("Invalid bank gate")
            if guard is not None and any(abs(guard) == abs(l) for c in clauses for l in c):
                raise ValueError("An unconditional gate depends on the consumer guard")
            check_table("e2", (tq, t2, order, self.first), clauses, self.offset)
            self.cache[key] = self.first
            if self.repeat is None:
                self.repeat = key
        elif self.orders:
            raise ValueError("Unexpected order call on a shortcut or hit")
        if key is not None:
            expected = self.cache[key]
        elif fk == "v2":
            expected = cut["cv2"][g] < cut["cv2"][f] if qk == "v2" else tq
        else:
            expected = -t2
        if token(result) != token(expected) or self.cache != data["e2_cache"]:
            raise ValueError("Unexpected second-arm result or cache contents")
        self.rows.append(("arc", context, f, g, "-" if vertex is None else vertex,
                          optional(guard), fk, optional(t2), qk, optional(tq), int(hit),
                          self.first, token(result), optional(data.get("O2")),
                          *(token(l) for c in clauses for l in c)))
        self.stats[context] += 1
        self.stats["guarded"] += int(guard is not None)
        self.stats["guarded_gates"] += int(guard is not None and fresh)
        self.stats["hits"] += int(hit)
        self.stats["gates"] += int(fresh)
        self.stats["clauses"] += len(clauses)

    def finish(self, data):
        if next(self.expected, None) is not None or self.pending is not None:
            raise ValueError("Incomplete second-arm sequence")
        # Invoke the original closure once more while profiling is suspended.
        f, t2, g, tq = self.repeat
        first, offset = self.cnf.num_vars + 1, len(self.cnf.clauses)
        result = data["in_arc_e2_pt"](g, "e2", tq, f)
        if (result != self.cache[self.repeat] or data["e2_cache"] != self.cache
                or self.cnf.num_vars + 1 != first or len(self.cnf.clauses) != offset):
            raise ValueError("Repeated lookup did not reuse the original output")
        self.rows.append(("arc", "repeat", f, g, "-", "-", "e2", token(t2), "e2",
                          token(tq), 1, first, token(result), "-"))
        self.stats["synthetic_hits"] += 1


def extract(ns, label, dimacs, supplied):
    graph = ns["make_theta"](2, 6, 10, "rot1")
    if label == "reverse":
        for rotation in graph.rotations.values():
            rotation.reverse()
    encoder = ns["HybridTKEncoder"](graph)
    trace = SecondArcTrace(encoder, label)
    old = sys.getprofile()
    try:
        sys.setprofile(trace)
        encoder.encode_modular(include_T=False, include_K=True, include_disk2=(label != "reverse"),
                               include_chord_leg=(label == "legs"))
        if label == "reverse":
            for u, e1, e2, v1, v2 in ns["get_adjacent_edge_pairs"](graph):
                encoder._encode_disk2_cut(u, e2, e1, v2, v1, include_chord_leg=False)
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
    rows = []
    for label in ("archived", "legs", "reverse"):
        rows.extend(extract(ns, label, dimacs, supplied))
    args.output.write_text("".join(" ".join(map(str, row)) + "\n" for row in rows), encoding="ascii")


if __name__ == "__main__":
    main()
