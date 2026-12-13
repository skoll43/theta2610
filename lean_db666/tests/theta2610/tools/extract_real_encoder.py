#!/usr/bin/env python3
"""Trace reviewed encoder definitions and compare every clause with the supplied CNF.

No solver or original script driver is run. Outputs identify the complete set of
AND/XOR definitions, a small complete K2 vertex-pair block, and primary variables.
This is a source/artifact correspondence check, not a geometric soundness proof.
"""

import argparse
import ast
from collections import Counter, deque
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import typing


DEFINITIONS = {
    "tk_db666_proto.py": {"Graph", "lps_parity_theta", "make_theta", "CNFBuilder", "TKEncoder"},
    "tk_db666_sym.py": {"SymElement", "build_sym_element", "compose_sym", "act_on_rotation", "canonical_rot_key", "act_on_lit", "describe_var"},
    "tk_hybrid_probe.py": {"get_adjacent_edge_pairs", "split_corner_u", "corner_list_cw", "HybridTKEncoder"},
    "tk_r3_cubes_probe.py": {"get_indep_triples", "R3HybridEncoder", "generate_group", "build_theta_distinct_sym_group", "analyze_and_build_sgn_symbreak"},
    "tk_theta2610_k13_probe.py": {"get_deg3_claws", "K13R3Encoder"},
}


def load_definitions(directory):
    namespace = dict(vars(typing), __name__=__name__, dataclass=dataclass, deque=deque)
    hashes = {}
    for name, selected_names in DEFINITIONS.items():
        path = directory / name
        raw = path.read_bytes()
        hashes[name] = hashlib.sha256(raw).hexdigest()
        parsed = ast.parse(raw)
        selected = [node for node in parsed.body if isinstance(node, (ast.ClassDef, ast.FunctionDef)) and node.name in selected_names]
        if {node.name for node in selected} != selected_names:
            raise ValueError(f"Missing selected definitions in {name}")
        exec(compile(ast.Module(body=selected, type_ignores=[]), str(path), "exec"), namespace)
    return namespace, hashes


def dimacs(clauses):
    return "".join(" ".join(map(str, clause)) + " 0\n" for clause in clauses).encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source_directory", type=Path)
    parser.add_argument("supplied_cnf", type=Path)
    parser.add_argument("output_directory", type=Path)
    args = parser.parse_args()
    args.output_directory.mkdir(parents=True, exist_ok=True)
    ns, source_hashes = load_definitions(args.source_directory)
    graph = ns["make_theta"](2, 6, 10, "rot1")
    encoder = ns["K13R3Encoder"](graph)
    gates, contexts, pair_blocks = [], [], []

    def wrap_gate(name, kind):
        original = getattr(encoder.cnf, name)
        def traced(left, right):
            first = len(encoder.cnf.clauses) + 1
            output = original(left, right)
            gates.append({"kind": kind, "left": left, "right": right, "output": output,
                          "first_clause_1based": first, "context": contexts.copy()})
            return output
        setattr(encoder.cnf, name, traced)

    wrap_gate("add_and", "and")
    wrap_gate("add_xor2", "xor")
    pair_original = encoder._encode_k2_pair
    def traced_pair(r, z, w, *rest):
        context = f"K2:r={r},z={z},w={w}"
        first_gate, first_clause = len(gates), len(encoder.cnf.clauses) + 1
        contexts.append(context)
        pair_original(r, z, w, *rest)
        contexts.pop()
        if (r, z, w) == (0, 1, 3):
            pair_blocks.append({"edge_pairs": list(rest[:4]), "first_gate_0based": first_gate,
                                "past_last_gate_0based": len(gates), "first_clause_1based": first_clause,
                                "last_clause_1based": len(encoder.cnf.clauses)})
    encoder._encode_k2_pair = traced_pair

    for name in ("_encode_condition_K", "_encode_all_disk2", "_encode_all_k13", "_encode_r3_sink"):
        original = getattr(encoder, name)
        def traced(*positional, _name=name, _original=original, **keywords):
            contexts.append(_name)
            result = _original(*positional, **keywords)
            contexts.pop()
            return result
        setattr(encoder, name, traced)

    encoder.encode_full_modular(include_T=False, include_K=True, include_disk2=True,
        include_d2_chord_leg=False, include_k13=True, include_k13_chord_leg=True, include_r3_sink=True)
    group = ns["build_theta_distinct_sym_group"](graph, 2, 6, 10)
    symmetry = ns["analyze_and_build_sgn_symbreak"](graph, encoder, group, lex_depth=10)
    encoder.cnf.clauses.extend(symmetry["sym_clauses"])
    header = f"p cnf {encoder.cnf.num_vars} {len(encoder.cnf.clauses)}\n".encode("ascii")
    full_cnf = header + dimacs(encoder.cnf.clauses)
    supplied = args.supplied_cnf.read_bytes()
    if full_cnf != supplied:
        raise ValueError("Complete regenerated CNF differs from supplied CNF")

    lower, gate_clause_count = 1939, 0
    for gate in gates:
        a, b, z = gate["left"], gate["right"], gate["output"]
        if not (lower <= z and 0 < abs(a) < z and 0 < abs(b) < z):
            raise ValueError(f"Gate is not fresh: {gate}")
        expected = [[-z, a], [-z, b], [z, -a, -b]] if gate["kind"] == "and" else [[-a, -b, -z], [-a, b, z], [a, -b, z], [a, b, -z]]
        first = gate["first_clause_1based"] - 1
        if list(map(list, encoder.cnf.clauses[first:first+len(expected)])) != expected:
            raise ValueError(f"Gate clause mismatch: {gate}")
        lower = z + 1
        gate_clause_count += len(expected)

    primary = [{"kind": "sign", "edges": list(key), "variable": value} for key, value in encoder.sgn_var.items()]
    primary += [{"kind": "order", "edges": list(key), "variable": value} for key, value in encoder.ord_var.items()]
    first_block = [gate for gate in gates if "K2:r=0,z=1,w=3" in gate["context"]]
    prefix = dimacs(encoder.cnf.clauses[:15288])
    layer_names = (("K", "_encode_condition_K"), ("D2", "_encode_all_disk2"),
                   ("K13", "_encode_all_k13"), ("R3", "_encode_r3_sink"))
    layers = {"orders": {"total_clauses": 15288, "proved_order_clauses": 15288,
                          "proved_gate_clauses": 0, "remaining_clauses": 0}}
    for name, context in layer_names:
        gate_count = sum(3 if gate["kind"] == "and" else 4 for gate in gates if gate["context"][0] == context)
        count = encoder.stats[name + "_clauses"]
        layers[name] = {"total_clauses": count, "proved_order_clauses": 0,
                        "proved_gate_clauses": gate_count, "remaining_clauses": count - gate_count}
    layers["symmetry"] = {"total_clauses": len(symmetry["sym_clauses"]), "proved_order_clauses": 0,
                          "proved_gate_clauses": 0, "remaining_clauses": len(symmetry["sym_clauses"])}
    report = {"target": "Theta(2,6,10) rot1", "exact_full_cnf_match": True,
        "variables": encoder.cnf.num_vars, "clauses": len(encoder.cnf.clauses),
        "source_sha256": source_hashes, "cnf_sha256": hashlib.sha256(full_cnf).hexdigest(),
        "order_prefix_clauses": 15288, "order_prefix_sha256": hashlib.sha256(prefix).hexdigest(),
        "primary_variables": len(primary), "sign_variables": len(encoder.sgn_var), "order_variables": len(encoder.ord_var),
        "gates": len(gates), "gate_kinds": dict(Counter(gate["kind"] for gate in gates)),
        "gate_clauses": gate_clause_count, "all_gates_fresh_from": 1939,
        "layers": layers,
        "encoding_layers_before_symmetry": encoder.stats,
        "gate_context_counts": dict(Counter(gate["context"][0] for gate in gates)),
        "first_k2_vertex_pair": {"r": 0, "z": 1, "w": 3, "calls": pair_blocks, "gates": first_block},
        "scope": "Exact AND/XOR definitions and ordered primary prefix. Direct non-gate constraints require separate semantic proofs."}
    for name, value in (("real_encoder_trace.json", report), ("real_encoder_gates.json", gates), ("real_encoder_primaries.json", primary)):
        (args.output_directory / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")
    (args.output_directory / "real_order_prefix.cnf").write_bytes(prefix)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
