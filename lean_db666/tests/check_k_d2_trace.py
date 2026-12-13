#!/usr/bin/env python3
"""Replay the v3.8 encoder for Θ(2,6,10) rot1 and locate K and D2 blocks.

Usage: python3 tests/check_k_d2_trace.py PATH/TO/theta2610_v38_bridge
       [--trace FILE] [--cnf FILE]

Each archived operation is recorded as kind, first fresh variable, zero-based
clause offset, clause count, then inputs (T/F for Boolean constants and signed
one-based literals otherwise). A sum takes b1, b2, and 0–4 act pos pairs. K1
uses the original three signals before folding. All other records define one
fresh output, with e1 using endpoint/query/order and e2 query/endpoint/order.
All blocks except signed sums are also checked here by local truth tables.
"""

import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
from itertools import product
import json
from pathlib import Path
import runpy
import sys
import warnings


MANIFEST_SHA256 = "22e158bd612cec32a585a04d8e35f6c0982d8a46a5cc85fe6fdadc1fd8987066"


def check_hash(data, digest, name):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected SHA-256 for {name}")


def load_encoder(root):
    manifest = (root / "manifest.json").read_bytes()
    check_hash(manifest, MANIFEST_SHA256, "manifest.json")
    metadata = json.loads(manifest)
    files = metadata["files"]
    loader = "tools/extract_real_encoder.py"
    for name, digest in files.items():
        if name == loader or name.startswith("encoder/"):
            check_hash((root / name).read_bytes(), digest, name)
    # This loader selects just the reviewed AST definitions, excluding drivers.
    tools = runpy.run_path(str(root / loader))
    with warnings.catch_warnings():
        # Two archived docstrings use backslash-space as mathematical notation.
        warnings.filterwarnings("ignore", "invalid escape sequence", SyntaxWarning)
        namespace, _ = tools["load_definitions"](root / "encoder")
    cnf = gzip.decompress((root / "inputs/Theta_2_6_10_rot1.cnf.gz").read_bytes())
    check_hash(cnf, metadata["base_cnf_uncompressed_sha256"], "DIMACS")
    return namespace, tools["dimacs"], cnf


def token(value):
    if isinstance(value, bool):
        return "T" if value else "F"
    if not isinstance(value, int) or value == 0:
        raise ValueError(f"Invalid literal {value!r}")
    return str(value)


def relation(kind, bits):
    if kind == "K1":
        a, b, c = bits
        return a ^ b ^ c
    if kind == "leg":
        query, side, active, positive, *guard = bits
        crossing = (1 if positive else -1) if active else 0
        return any(guard) or query - side == crossing
    if kind in ("and", "xor"):
        a, b, z = bits
        expected = (a and b) if kind == "and" else (a != b)
        return z == expected
    # In the (e1) interval, the two banks are in the reverse linear order.
    left, right, order, z = bits
    if left == right:
        return z == (order == left)
    return z == (right if kind == "e1" else left)


def check_table(kind, signals, clauses, first):
    ids = sorted({abs(x) for x in signals if not isinstance(x, bool)})
    for values in product((False, True), repeat=len(ids)):
        assignment = dict(zip(ids, values))

        def evaluate(x):
            return x if isinstance(x, bool) else assignment[abs(x)] == (x > 0)

        model = all(any(map(evaluate, clause)) for clause in clauses)
        if model != relation(kind, list(map(evaluate, signals))):
            raise ValueError(f"{kind} truth table mismatch at clause {first}, {assignment}")


class Trace:
    """Read nested encoder calls without modifying the archived sources."""

    blocks = {
        "_encode_cut", "_encode_k2_pair", "_encode_signed_sum_eq_diff",
        "_encode_disk2_cut", "emit_chord_leg_eq", "add_xor_zero",
        "prec", "in_arc_e1_pt", "in_arc_e2_pt", "add_and", "add_xor2",
    }

    def __init__(self, encoder, *, archived):
        self.cnf = encoder.cnf
        self.archived = archived
        self.phase = None
        self.starts = {}
        self.stats = defaultdict(Counter)
        self.rows = []
        self.signed_blocks = 0
        self.signed_clauses = 0
        self.tables = []
        self.next_clause = None
        self.next_id = None

    def record_table(self, frame, result, first, size, previous):
        name = frame.f_code.co_name
        data = frame.f_locals
        if name == "prec":
            # Includes reversed recursive calls and cache hits. Only the inner
            # canonical call allocating p contributes clauses.
            if "p" not in data:
                return
            kind = "prec"
            signals = [data["Lp"], data["Lq"], data["O"], result]
        elif name == "in_arc_e1_pt":
            if "O1" not in data:
                return
            kind = "e1"
            signals = [data["t1_f"], data["t_q"], data["O1"], result]
        elif name == "in_arc_e2_pt":
            if "O2" not in data:
                return
            kind = "e2"
            signals = [data["t_q"], data["t2_f"], data["O2"], result]
        elif name == "add_xor_zero":
            # Recover all three original K1 inputs, before folding constants.
            caller = frame.f_back
            if caller.f_code.co_name == "add_xor_one":
                caller = caller.f_back
            kind = "K1"
            signals = caller.f_locals["vals"]
        elif name == "emit_chord_leg_eq":
            kind = "leg"
            pos = False if data["act"] is False else data["pos"]
            signals = [data["q_in"], data["side_z"], data["act"], pos, *data["guard"]]
        else:
            kind = "and" if name == "add_and" else "xor"
            signals = [data["a"], data["b"], result]
        self.tables.append((kind, signals, first, size))
        if kind in ("prec", "e1", "e2", "and", "xor"):
            if result != previous + 1 or self.cnf.num_vars != result:
                raise ValueError(f"Invalid gate allocation at clause {first}")
            signals = signals[:-1]
        return kind, signals

    def profile(self, frame, event, result):
        if event not in ("call", "return"):
            return
        name = frame.f_code.co_name
        if name in ("_encode_condition_K", "_encode_all_disk2"):
            self.phase = name if event == "call" else None
            if name == "_encode_condition_K" and event == "call":
                self.next_clause = len(self.cnf.clauses)
                self.next_id = self.cnf.num_vars + 1
            if self.next_clause != len(self.cnf.clauses):
                raise ValueError(f"Missing clauses near {name}")
            if self.archived and self.next_id != self.cnf.num_vars + 1:
                raise ValueError(f"Missing variables near {name}")
            return
        if self.phase is None:
            return
        if name == "_term_guard_lits" and event == "return":
            label = "K2" if self.phase == "_encode_condition_K" else "D2"
            kind = "omitted" if result is None else f"length {len(result)}"
            self.stats[label + " guard calls"][kind] += 1
        if name not in self.blocks:
            return
        if event == "call":
            self.starts[frame] = len(self.cnf.clauses), self.cnf.num_vars
            return
        first, previous = self.starts.pop(frame)
        size = len(self.cnf.clauses) - first
        data = frame.f_locals
        if name in ("_encode_cut", "_encode_k2_pair", "_encode_disk2_cut"):
            if name == "_encode_disk2_cut":
                self.stats["D2 chord modes"].update(c["mode"] for c in data["chords"].values())
            self.stats[name].update(calls=1, clauses=size, variables=self.cnf.num_vars - previous)
            return

        family = "K" if self.phase == "_encode_condition_K" else "D2"
        if name == "_encode_signed_sum_eq_diff":
            kind = "sum"
            terms = data["terms"]
            fields = [data["b1"], data["b2"]]
            fields.extend(item for pair in terms for item in pair)
            if len(terms) > 4:
                raise ValueError(f"Too many signed-sum terms at clause {first}")
            self.signed_blocks += 1
            self.signed_clauses += size
            label = "K2" if family == "K" else "D2"
            name = f"{label} signed sum, arity {len(terms)}"
        else:
            table = self.record_table(frame, result, first, size, previous)
            if table is None:
                return
            kind, fields = table
            name = f"{family} {kind}"
            if kind == "K1":
                name = f"K1 parity, arity {len(data['lits'])}"
            if kind == "leg":
                guard = data["guard"]
                branch = "unguarded" if not guard else "negative" if guard[0] < 0 else "positive"
                name = f"D2 chord-leg, {branch}"
        if first != self.next_clause:
            raise ValueError(f"Noncontiguous {name} block at {first}, expected {self.next_clause}")
        self.next_clause += size
        if any(abs(x) > previous for x in fields):
            raise ValueError(f"Forward reference at clause {first}")
        if self.archived:
            # The optional leg variant has extra shared side variables allocated
            # outside these operations and is excluded from the archived trace.
            if previous + 1 != self.next_id:
                raise ValueError(f"Variable gap at clause {first}, expected {self.next_id}")
            inputs = " ".join(map(token, fields))
            self.rows.append(f"{kind} {self.next_id} {first} {size} {inputs}\n")
            self.next_id = self.cnf.num_vars + 1
        self.stats[name].update(calls=1, clauses=size, variables=self.cnf.num_vars - previous)

    def run(self, encode, **options):
        old = sys.getprofile()
        try:
            sys.setprofile(self.profile)
            encode(**options)
        finally:
            sys.setprofile(old)
        for kind, signals, first, size in self.tables:
            check_table(kind, signals, self.cnf.clauses[first:first + size], first)
        # _encode_cut runs K1 first, then only calls to _encode_k2_pair.
        cuts = self.stats["_encode_cut"]
        pairs = self.stats["_encode_k2_pair"]
        self.stats["K1 including precedence"] = Counter(
            clauses=cuts["clauses"] - pairs["clauses"],
            variables=cuts["variables"] - pairs["variables"],
        )
        if self.signed_blocks != pairs["calls"] + sum(
            counts["calls"] for name, counts in self.stats.items() if name.startswith("D2 signed")
        ):
            raise ValueError("Expected one signed sum per K2 pair")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bridge", type=Path)
    parser.add_argument("--trace", type=Path, help="Save the K and D2 operations in emission order")
    parser.add_argument("--cnf", type=Path, help="Save the original uncompressed DIMACS")
    args = parser.parse_args()
    ns, dimacs, supplied = load_encoder(args.bridge)
    graph = ns["make_theta"](2, 6, 10, "rot1")
    encoder = ns["K13R3Encoder"](graph)
    original = Trace(encoder, archived=True)
    original.run(encoder.encode_full_modular, include_T=False, include_K=True,
                 include_disk2=True, include_d2_chord_leg=False, include_k13=True,
                 include_k13_chord_leg=True, include_r3_sink=True)
    table_clauses = sum(size for _, _, _, size in original.tables)
    if table_clauses + original.signed_clauses != encoder.stats["K_clauses"] + encoder.stats["D2_clauses"]:
        raise ValueError("Incomplete K and D2 trace")
    group = ns["build_theta_distinct_sym_group"](graph, 2, 6, 10)
    symmetry = ns["analyze_and_build_sgn_symbreak"](graph, encoder, group, lex_depth=10)
    cnf = encoder.cnf
    cnf.clauses.extend(symmetry["sym_clauses"])
    header = f"p cnf {cnf.num_vars} {len(cnf.clauses)}\n".encode("ascii")
    if header + dimacs(cnf.clauses) != supplied:
        raise ValueError("Regenerated DIMACS differs from the archived CNF")

    # The archived D2 branch uses chord-chord constraints only. Exercise the
    # optional chord-leg guards separately, beginning with the same K prefix.
    alternate = ns["HybridTKEncoder"](graph)
    with_legs = Trace(alternate, archived=False)
    with_legs.run(alternate.encode_modular, include_T=False, include_K=True,
                  include_disk2=True, include_chord_leg=True)
    end_k = encoder.stats["ord_clauses"] + encoder.stats["K_clauses"]
    if cnf.clauses[:end_k] != alternate.cnf.clauses[:end_k]:
        raise ValueError("Order and K clauses changed in the chord-leg variant")
    if args.trace:
        args.trace.write_text("".join(original.rows), encoding="ascii")
    if args.cnf:
        args.cnf.write_bytes(supplied)
    print(json.dumps({
        "exact_dimacs_match": True,
        "variables": cnf.num_vars,
        "clauses": len(cnf.clauses),
        "operations": len(original.rows),
        "signed_blocks": original.signed_blocks,
        "signed_clauses": original.signed_clauses,
        "truth_table_blocks": len(original.tables),
        "truth_table_clauses": table_clauses,
        "archived": original.stats,
        "optional_chord_leg_variant": {
            key: counts for key, counts in with_legs.stats.items()
            if key.startswith(("D2", "_encode_disk2"))
        },
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
