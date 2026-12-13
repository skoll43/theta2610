#!/usr/bin/env python3
"""Independent K13 replay for the archived Θ(2,6,10) rot1 instance.

python3 -B tests/check_k13.py tests/theta2610 [--cnf /tmp/k13-prefix.cnf]
                                [--lean /tmp/lean-prefix.cnf]

The optional files are complete DIMACS prefixes ending immediately after
K13, including the header. Variables start at one and clause offsets at
zero. Both endpoints of each reported interval are cursors.

The reference below derives its own primary IDs from the three paths.
It checks the Boolean relation of each emitted block and compares all
clauses in order with the authenticated encoder. This checks finite syntax
and local truth tables, without assuming any realizable crossing pattern.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path

from check_k_d2_trace import check_table, load_encoder


PATHS = [(0, 2, 1), (0, 3, 4, 5, 6, 7, 1), (0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 1)]
EDGES = [(x, y) for path in PATHS for x, y in zip(path, path[1:])]
POLES = [(0, [0, 8, 2], [2, 8, 3], [1, 1, 1]), (1, [1, 7, 17], [2, 7, 16], [-1, -1, -1])]
START = (63593, 324141)
STOP = (83783, 445549)


def independent(e, f):
    return set(EDGES[e]).isdisjoint(EDGES[f])


def primaries():
    keys = [(e, f) for e, f in combinations(range(18), 2) if independent(e, f)]
    for e in range(18):
        neighbors = [f for f in range(18) if independent(e, f)]
        keys.extend((e, f, g) for f, g in combinations(neighbors, 2))
    if len(keys) != 1938:
        raise ValueError("Unexpected primary variable count")
    return {key: i for i, key in enumerate(keys, 1)}


IDS = primaries()


def literal(*key):
    a, b = key[-2:]
    return IDS[key] if a < b else -IDS[(*key[:-2], b, a)]


def negate(x):
    return not x if type(x) is bool else -x


@dataclass(frozen=True)
class Chord:
    edge: int
    active: bool | int
    ends: tuple[tuple[int, int | None], tuple[int, int | None]]  # None for a tip
    delta: bool | int
    interval: tuple[int | None, int | None]  # None for an unbounded end

    def guard(self):
        return [] if self.active is True else [-self.active]


class Reference:
    def __init__(self, pole, start):
        self.u, self.spokes, self.tips, self.direction = pole
        self.start = start
        self.next, self.offset = start
        self.rows = []
        self.stats = Counter()
        self.before = {}
        self.meets = {}
        self.samples = {}
        self.leg_samples = {}

    def cursor(self):
        return self.next, self.offset + len(self.rows)

    def fresh(self, kind):
        n = self.next
        self.next += 1
        self.stats[kind] += 1
        return n

    def block(self, kind, signals, clauses):
        for x in signals:
            if type(x) is not bool and not (0 < abs(x) < 1939 or self.start[0] <= abs(x) < self.next):
                raise ValueError(f"Out-of-scope literal {x} in {kind}")
        check_table(kind, signals, clauses, self.offset + len(self.rows))
        self.samples.setdefault(kind, (signals, clauses))
        self.rows.extend(clauses)

    def xor(self, a, b):
        z = self.fresh("xor")
        self.block("xor", [a, b, z], [(-a, -b, -z), (-a, b, z), (a, -b, z), (a, b, -z)])
        return z

    def both(self, a, b):
        z = self.fresh("and")
        self.block("and", [a, b, z], [(-z, a), (-z, b), (z, -a, -b)])
        return z

    def product(self, *factors):
        # A negative Boolean factor flips the final output, not a gate input.
        lits = [x for x in factors if type(x) is int]
        z = lits[0]
        for x in lits[1:]:
            z = -self.xor(z, x)
        return -z if sum(x is False for x in factors) % 2 else z

    def equation(self, guards, a, b, active=False, positive=False):
        # For each possible signed value, express a-b=value under its guard.
        # Filter constants without sorting, deduplicating or deleting tautologies.
        clauses = []

        def add(*xs):
            if not any(x is True for x in xs):
                clauses.append(tuple(guards + [x for x in xs if x is not False]))

        if active is not False:
            add(-active, positive, negate(a))
            add(-active, positive, b)
        add(active, negate(a), b)
        add(active, a, negate(b))
        if active is not False:
            add(-active, -positive, a)
            add(-active, -positive, negate(b))
        signals = [a, b, active, positive, *guards]
        self.block("leg", signals, clauses)
        # Keep independent inputs for the guard and side polarity controls.
        ids = [abs(x) for x in signals if type(x) is int]
        if self.stats["side"] and len(ids) == len(set(ids)) and len(guards) == 3:
            self.leg_samples.setdefault(active is False, (signals, clauses))
        self.stats["eq" if active is False else "signed"] += 1
        self.stats["equation_clauses"] += len(clauses)

    def sign(self, f, k):
        return self.direction[k] * literal(f, self.spokes[k])

    def crossed(self, f):
        return [k for k, e in enumerate(self.spokes) if independent(e, f)]

    def chords(self):
        for f, (tail, head) in enumerate(EDGES):
            if f in self.spokes:
                continue
            ks = self.crossed(f)
            for a, b in combinations(ks, 2):
                sa, sb = self.spokes[a], self.spokes[b]
                active = True
                if len(ks) == 3:
                    other = self.spokes[3-a-b]
                    active = -self.xor(literal(f, sa, other), literal(f, sb, other))
                order = literal(f, sa, sb)
                ends = ((a, self.xor(order, self.sign(f, a))), (b, -self.xor(order, self.sign(f, b))))
                yield Chord(f, active, ends, order, (sa, sb))
            if len(ks) == 2:
                # The tip selects the nearest crossing on the oriented edge.
                out = tail in self.tips
                t = self.tips.index(tail if out else head)
                for k, other in (ks, ks[::-1]):
                    sk = self.spokes[k]
                    active = literal(f, sk, self.spokes[other]) * (1 if out else -1)
                    bank = self.sign(f, k) * (1 if out else -1)
                    ends = tuple(sorted(((t, None), (k, bank))))
                    interval = (None, sk) if out else (sk, None)
                    yield Chord(f, active, ends, (t < k) == out, interval)

    def contains(self, chord, g):
        f, (a, b) = chord.edge, chord.interval
        key = f, g, a, b
        if key not in self.meets:
            if a is None:
                value = literal(f, g, b)
            elif b is None:
                value = literal(f, a, g)
            else:
                value = self.xor(literal(f, a, g), literal(f, b, g))
            self.meets[key] = value
        return self.meets[key]

    def precedes(self, k, p, q):
        (f, x), (g, y) = p, q
        if x is None:
            if y is None:
                raise ValueError("Distinct corner germs at a degree-two tip")
            return -y
        if y is None or f == g:
            return x
        key = k, p, q
        if key not in self.before:
            o = self.direction[k] * literal(self.spokes[k], f, g)
            z = self.fresh("prec")
            self.block("prec", [x, y, o, z],
                       [(-x, y, z), (x, -y, -z), (-x, -y, -o, z),
                        (-x, -y, o, -z), (x, y, o, z), (x, y, -o, -z)])
            self.before[key] = z
        return self.before[key]

    def arc(self, chord, g, point):
        (i, x), (j, y) = chord.ends
        k, t = point
        if k == i:
            return self.precedes(k, (chord.edge, x), (g, t))
        if k == j:
            return self.precedes(k, (g, t), (chord.edge, y))
        return i < k < j

    def pairs(self, chords):
        for c, d in combinations(chords, 2):
            f, g = c.edge, d.edge
            if f == g:
                continue
            a, b = (self.arc(c, g, pt) for pt in d.ends)
            guard = c.guard() + d.guard()
            if independent(f, g):
                act = self.both(self.contains(c, g), self.contains(d, f))
                pos = self.product(c.delta, d.delta, literal(f, g))
                self.equation(guard, a, b, act, pos)
            else:
                self.equation(guard, a, b)

    def legs(self, chords):
        for c in chords:
            f = c.edge
            for z in range(17):
                if z == self.u or z in self.tips:
                    continue
                side = self.fresh("side")
                for g, edge in enumerate(EDGES):
                    if z not in edge:
                        continue
                    head = z == edge[1]
                    if independent(f, g):
                        pos = self.product(c.delta, head, literal(f, g))
                        meet = self.contains(c, g)
                    ks = self.crossed(g)
                    # When only two spokes are crossed, the order-positive
                    # branch comes first, selecting the last spoke at the head.
                    for k in (ks[::-1] if head and len(ks) == 2 else ks):
                        sk = self.spokes[k]
                        direction = -1 if head else 1
                        route = [-direction * literal(g, sk, self.spokes[j]) for j in ks if j != k]
                        a = self.arc(c, g, (k, direction * self.sign(g, k)))
                        guard = c.guard() + route
                        if independent(f, g):
                            act = self.both(meet, direction * literal(g, f, sk))
                            self.equation(guard, a, side, act, pos)
                        else:
                            self.equation(guard, a, side)

    def run(self):
        records = list(self.chords())
        if len(records) != 45:
            raise ValueError("Wrong chord count")
        fields = self.cursor()
        field_stats = self.stats.copy()
        self.pairs(records)
        pair_end = self.cursor()
        pair_stats = self.stats.copy()
        self.legs(records)
        used = {abs(x) for row in self.rows for x in row if abs(x) >= 1939}
        if used != set(range(self.start[0], self.next)):
            raise ValueError("Gap or foreign auxiliary in the K13 block")
        print(f"Pole {self.u} (next ID, clause offset): {self.start} -> {fields} -> "
              f"{pair_end} -> {self.cursor()}")
        last = self.start
        for name, stop, counts in (("fields", fields, field_stats),
                                   ("chord-chord", pair_end, pair_stats - field_stats),
                                   ("chord-leg", self.cursor(), self.stats - pair_stats)):
            print(f"  {name}: {stop[0]-last[0]} IDs, {stop[1]-last[1]} clauses", dict(counts))
            last = stop
        return pair_end


def mutations(ref):
    def reject(kind, inputs, clauses):
        try:
            check_table(kind, inputs, clauses, 0)
        except ValueError:
            return 1
        raise ValueError(f"Undetected polarity mutation in {kind}")

    rejected = 0
    for kind, (inputs, clauses) in ref.samples.items():
        altered = [(-row[0], *row[1:]) for row in clauses]
        rejected += reject(kind, inputs, altered)
    for inactive, (inputs, clauses) in ref.leg_samples.items():
        # Side, chord guard and each of the two route comparisons separately.
        # Also change activation and sign on a crossing-enabled branch.
        for index in [1, 4, 5, 6] + ([] if inactive else [2, 3]):
            altered = inputs.copy()
            altered[index] = negate(altered[index])
            rejected += reject("leg", altered, clauses)
    if rejected != 14:
        raise ValueError("Missing mutation controls")
    return rejected


def compare(actual, expected, context):
    if actual != expected:
        row = next((i for i, (x, y) in enumerate(zip(actual, expected)) if x != y),
                   min(len(actual), len(expected)))
        raise ValueError(f"{context} differs at zero-based row {row}")


def run(root):
    ns, dimacs, supplied = load_encoder(root)
    graph = ns["make_theta"](2, 6, 10, "rot1")
    compare(graph.edges, EDGES, "oriented edges")
    compare(ns["get_deg3_claws"](graph), POLES, "oriented claws")
    encoder = ns["K13R3Encoder"](graph)
    encoder.encode_full_modular(include_T=False, include_K=True, include_disk2=True,
                                include_d2_chord_leg=False, include_k13=True,
                                include_k13_chord_leg=True, include_r3_sink=True)
    group = ns["build_theta_distinct_sym_group"](graph, 2, 6, 10)
    sym = ns["analyze_and_build_sgn_symbreak"](graph, encoder, group, lex_depth=10)
    clauses = encoder.cnf.clauses + sym["sym_clauses"]
    header = f"p cnf {encoder.cnf.num_vars} {len(clauses)}\n".encode("ascii")
    if header + dimacs(clauses) != supplied:
        raise ValueError("Regenerated DIMACS differs from authenticated archive")

    cursor = START
    rejected = 0
    for pole in POLES:
        ref = Reference(pole, cursor)
        pair_end = ref.run()
        rejected += mutations(ref)
        # Invoke the original short branch at this pole's actual initial ID.
        short = ns["K13R3Encoder"](graph)
        short._alloc_pattern_vars()
        short.cnf.num_vars = cursor[0] - 1
        short._encode_k13_claw(*pole, include_chord_leg=False)
        if (short.cnf.num_vars + 1, cursor[1] + len(short.cnf.clauses)) != pair_end:
            raise ValueError("Chord-only cursor mismatch")
        compare(short.cnf.clauses, ref.rows[:pair_end[1]-cursor[1]], "chord-only K13")
        compare(clauses[cursor[1]:ref.cursor()[1]], ref.rows, "K13 with legs")
        cursor = ref.cursor()
    if cursor != STOP or (encoder.stats["K13_aux_vars"], encoder.stats["K13_clauses"]) != (20190, 121408):
        raise ValueError("K13 coverage mismatch")
    print(f"Matched 121408 K13 clauses and 20190 auxiliaries. Rejected {rejected} mutations.")
    return f"p cnf {STOP[0]-1} {STOP[1]}\n".encode("ascii") + dimacs(clauses[:STOP[1]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bridge", type=Path)
    parser.add_argument("--cnf", type=Path, help="Save the DIMACS prefix through K13")
    parser.add_argument("--lean", type=Path, help="Check a complete prefix generated by Lean")
    args = parser.parse_args()
    expected = run(args.bridge)
    if args.lean is not None:
        compare(args.lean.read_bytes().splitlines(keepends=True), expected.splitlines(keepends=True),
                "Lean prefix including header")
        print("Matched the supplied DIMACS prefix byte for byte.")
    if args.cnf is not None:
        args.cnf.write_bytes(expected)


if __name__ == "__main__":
    main()
