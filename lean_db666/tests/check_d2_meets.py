#!/usr/bin/env python3
"""Trace directed meets_chord queries from the authenticated v3.8 encoder.

python3 -B tests/check_d2_meets.py tests/theta2610 /tmp/d2-meets.txt

cut archived|legs|C3 u e1 e2 v1 v2
meet g f mode hit next result ordA ordB [four emitted XOR triples]

The directed key is (g,f), with f the chord owner. 'next' is the first
free ID at entry. Actual ord_lit calls appear in order, padded with '-'.
Only the first run is part of the archived formula. The other runs enable
the optional chord-leg pass, including the two cuts of C3 plus a disjoint
edge which exercise the constant True branch and its cache hits.
"""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

from check_k_d2_trace import check_table, load_encoder, token


def expected_keys(graph, data):
    """Use graph incidence independently of the encoder's actual chord keys."""
    u = data["u"]
    chords = [f for f, edge in enumerate(graph.edges) if u not in edge]
    for f, g in combinations(chords, 2):
        if graph.is_indep[f][g]:
            yield g, f
            yield f, g
    if data["include_chord_leg"]:
        for f in chords:
            for z in range(graph.n):
                if z not in (u, data["v1"], data["v2"]):
                    for g in graph.incident[z]:
                        if graph.is_indep[f][g]:
                            yield g, f


def order_args(mode, f, g, e1, e2):
    return {
        "v1v2": [],
        "v1_tail": [(f, g, e2)],
        "v1_head": [(f, e2, g)],
        "v2_head": [(f, e1, g)],
        "v2_tail": [(f, g, e1)],
        "mid": [(f, e1, g), (f, e2, g)],
    }[mode]


class MeetTrace:
    def __init__(self, encoder, label):
        self.cut = encoder._encode_disk2_cut.__code__
        self.graph = encoder.G
        self.cnf = encoder.cnf
        self.label = label
        self.rows = []
        self.stats = Counter()
        self.modes = Counter()

    def __call__(self, frame, event, result):
        if frame.f_code is self.cut:
            if event == "call":
                data = frame.f_locals
                self.u = data["u"]
                self.expected = expected_keys(self.graph, data)
                self.cache = {}
                self.rows.append(("cut", self.label, self.u, data["e1"], data["e2"],
                                  data["v1"], data["v2"]))
                self.stats["cuts"] += 1
            elif event == "return":
                if next(self.expected, None) is not None or self.cache != frame.f_locals["meets_chord_cache"]:
                    raise ValueError("Incomplete query sequence or wrong final cache")
            return
        name = frame.f_code.co_name
        if name == "meets_chord":
            if event == "call":
                data = frame.f_locals
                self.first = self.cnf.num_vars + 1
                self.offset = len(self.cnf.clauses)
                self.orders, self.xors = [], []
                if self.cache != data["meets_chord_cache"]:
                    raise ValueError("Cache changed outside a lookup")
            elif event == "return":
                self.record(frame.f_locals, result)
        elif (event == "return" and name in ("ord_lit", "add_xor2")
              and frame.f_back.f_code.co_name == "meets_chord"):
            data = frame.f_locals
            if name == "ord_lit":
                self.orders.append(((data["e"], data["f"], data["g"]), result))
            else:
                self.xors.append((data["a"], data["b"], result))

    def record(self, data, result):
        g, f = key = data["key"]
        if key != (data["g"], data["f"]) or key != next(self.expected, None):
            raise ValueError(f"Unexpected directed key {key}")
        mode = data["chords"][f]["mode"]
        hit = key in self.cache
        if hit != ("mode" not in data) or data.get("mode", mode) != mode:
            raise ValueError(f"Wrong cache branch for {key}")
        args = [] if hit else order_args(mode, f, g, data["e1"], data["e2"])
        if [call for call, _ in self.orders] != args:
            raise ValueError(f"Wrong order arguments for {key}")
        lits = [lit for _, lit in self.orders]
        clauses = self.cnf.clauses[self.offset:]
        fresh = not hit and mode == "mid"
        if self.cnf.num_vars != self.first - 1 + int(fresh) or len(clauses) != 4 * int(fresh):
            raise ValueError(f"Wrong allocation at {key}")
        if fresh:
            if self.xors != [(*lits, self.first)] or any(len(c) != 3 for c in clauses):
                raise ValueError(f"Wrong XOR definition at {key}")
            check_table("xor", self.xors[0], clauses, self.offset)
        elif self.xors:
            raise ValueError(f"Unexpected XOR at {key}")
        # Compare signed tokens to distinguish the Boolean True from ID 1.
        if hit:
            expected = self.cache[key]
        elif fresh:
            expected = self.first
        else:
            expected = lits[0] if lits else True
        if token(result) != token(expected) or token(data["meets_chord_cache"][key]) != token(result):
            raise ValueError(f"Wrong result at {key}")
        self.cache.setdefault(key, result)
        self.rows.append(("meet", g, f, mode, int(hit), self.first, token(result),
                          *map(token, lits), *(["-"] * (2 - len(lits))),
                          *(token(lit) for c in clauses for lit in c)))
        self.stats["calls"] += 1
        self.stats["hits"] += int(hit)
        self.stats["misses"] += int(not hit)
        self.stats["hub_queries"] += int(self.u in self.graph.edges[g])
        self.stats["orders"] += len(lits)
        self.stats["xor"] += int(fresh)
        self.stats["clauses"] += len(clauses)
        self.modes[mode] += 1


def extract(ns, label, dimacs, supplied):
    if label == "C3":
        graph = ns["Graph"](name="C3+K2", n=5, edges=[(0, 1), (1, 2), (2, 0), (3, 4)],
                            rotations={})
    else:
        graph = ns["make_theta"](2, 6, 10, "rot1")
    encoder = ns["HybridTKEncoder"](graph)
    trace = MeetTrace(encoder, label)
    old = sys.getprofile()
    try:
        sys.setprofile(trace)
        if label == "C3":
            encoder._alloc_pattern_vars()
            encoder._encode_disk2_cut(0, 0, 2, 1, 2, include_chord_leg=True)
            encoder._encode_disk2_cut(0, 2, 0, 2, 1, include_chord_leg=True)
        else:
            encoder.encode_modular(include_T=False, include_K=True, include_disk2=True,
                                   include_chord_leg=(label == "legs"))
    finally:
        sys.setprofile(old)
    if label == "archived":
        archive = supplied.split(b"\n", 1)[1]
        clauses = encoder.cnf.clauses
        if len(clauses) != 324141 or not archive.startswith(dimacs(clauses)):
            raise ValueError("Order, K and D2 prefix differs from archived DIMACS")
    if label == "legs" and not (trace.stats["hits"] and trace.stats["hub_queries"]):
        raise ValueError("Missing repeated or hub queries")
    if label == "C3" and trace.modes["v1v2"] != 6:
        raise ValueError("Missing triangle queries")
    print(label, dict(trace.stats))
    print(label, "modes", dict(trace.modes))
    return trace.rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bridge", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    ns, dimacs, supplied = load_encoder(args.bridge)
    rows = []
    for label in ("archived", "legs", "C3"):
        rows.extend(extract(ns, label, dimacs, supplied))
    args.output.write_text("".join(" ".join(map(str, row)) + "\n" for row in rows), encoding="ascii")


if __name__ == "__main__":
    main()
