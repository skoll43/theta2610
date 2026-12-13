#!/usr/bin/env python3
"""
Theta(2,6,10) Local Topological Strengthening Probe:
  - D2(chord+leg): 2-edge slit disk D_{e1 U e2} with chord-chord + chord-leg consistency
  - D_{K_{1,3}}: 3-edge claw slit disk at every degree-3 vertex (9-stretch boundary),
    with chord-chord + chord-leg constraints coupling all 3 spokes simultaneously
  - 100% Soundness Calibration (FP = 0 mandatory) on:
      C5, C6 (exact 4/16 R-III sinks), C4 (UNSAT), Theta(3,3,3) rot0 (UNSAT),
      and C5 + 1 pendant edge (SATISFIABLE with a degree-3 vertex!).
  - Benchmark on Theta(2,6,10) (rot0 & rot1; exact Aut x Z_2 orbit verification)
    across the 8 octants for 4 configurations + Lazy-(T) CEGAR (60s cap/octant).

Does NOT modify any existing file. Writes temporaries only to /tmp/tk_theta2610/.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import time
from collections import deque
from typing import Dict, List, Optional, Sequence, Set, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from tk_db666_proto import (  # noqa: E402
    CADICAL_BIN,
    Graph,
    TKEncoder,
    lps_parity_theta,
    make_cycle,
    make_theta,
    verify_model_directly,
)
from tk_db666_sym import (  # noqa: E402
    act_on_rotation,
    canonical_rot_key,
    describe_var,
    write_augmented_dimacs,
)
from tk_hybrid_probe import (  # noqa: E402
    apply_r3_flip,
    corner_list_cw,
    extract_pattern,
    find_violated_triangles,
    verify_disk2_directly,
)
from tk_r3_cubes_probe import (  # noqa: E402
    FastBCP2,
    R3HybridEncoder,
    analyze_and_build_sgn_symbreak,
    build_theta_distinct_sym_group,
    get_indep_triples,
    verify_r3_sink_directly,
)

TMP_DIR = "/tmp/tk_theta2610"
REPORT_PATH = os.path.join(SCRIPT_DIR, "theta2610_k13_probe_report.json")


# ---------------------------------------------------------------------------
# 1. Strict 1-Thread CaDiCaL Runner (OMP_NUM_THREADS=1 OMP_THREAD_LIMIT=1)
# ---------------------------------------------------------------------------

def run_cadical_1t(
    cnf_path: str,
    timeout_s: float = 30.0,
    need_model: bool = False,
    lrat_path: Optional[str] = None,
) -> Dict[str, object]:
    """Runs CaDiCaL 3.1.0 with strictly 1 worker thread."""
    t_int = max(1, int(timeout_s))
    cmd = [CADICAL_BIN, "-t", str(t_int)]
    if not need_model:
        cmd.append("--no-witness")
    if lrat_path is not None:
        cmd.extend(["--lrat", "--no-factor", cnf_path, lrat_path])
    else:
        cmd.append(cnf_path)

    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = "1"
    env["OMP_THREAD_LIMIT"] = "1"

    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout_s + 5.0,
            env=env,
        )
        wall_s = time.monotonic() - t0
        out = proc.stdout
    except subprocess.TimeoutExpired as exc:
        wall_s = time.monotonic() - t0
        out = exc.stdout if isinstance(exc.stdout, str) else ""

    verdict = "UNKNOWN"
    assignment: Dict[int, bool] = {}
    for line in out.splitlines():
        if line.startswith("s SATISFIABLE"):
            verdict = "SAT"
        elif line.startswith("s UNSATISFIABLE"):
            verdict = "UNSAT"
        elif line.startswith("s UNKNOWN"):
            verdict = "UNKNOWN"
        elif need_model and line.startswith("v "):
            for tok in line[2:].split():
                lit = int(tok)
                if lit == 0:
                    continue
                assignment[abs(lit)] = lit > 0

    def parse_stat(pattern: str, cast=int):
        m = re.search(pattern, out)
        return cast(m.group(1)) if m else None

    conflicts = parse_stat(r"c\s+conflicts:\s+(\d+)", int)
    decisions = parse_stat(r"c\s+decisions:\s+(\d+)", int)
    propagations = parse_stat(r"c\s+propagations:\s+(\d+)", int)
    proc_s = parse_stat(r"c\s+total process time since initialization:\s+([0-9.]+)\s+seconds", float)

    return {
        "verdict": verdict,
        "wall_s": wall_s,
        "proc_s": proc_s,
        "conflicts": conflicts,
        "decisions": decisions,
        "propagations": propagations,
        "assignment": assignment,
    }


def enumerate_all_models_1t(
    G: Graph,
    enc: TKEncoder,
    tag: str,
    max_models: int = 200,
    timeout_s: float = 15.0,
) -> List[Dict[int, bool]]:
    """Enumerates all distinct pattern assignments (over sgn_var + ord_var)."""
    os.makedirs(TMP_DIR, exist_ok=True)
    pat_vars = sorted(list(enc.sgn_var.values()) + list(enc.ord_var.values()))
    models: List[Dict[int, bool]] = []
    cnf_path = os.path.join(TMP_DIR, f"enum_{tag}.cnf")
    while len(models) < max_models:
        enc.cnf.write_dimacs(cnf_path)
        res = run_cadical_1t(cnf_path, timeout_s=timeout_s, need_model=True)
        if res["verdict"] == "UNSAT":
            break
        assert res["verdict"] == "SAT", f"Unexpected verdict {res['verdict']} on {tag}"
        assign = res["assignment"]
        pat = {v: assign[v] for v in pat_vars}
        models.append(pat)
        block = tuple(-v if pat[v] else v for v in pat_vars)
        enc.cnf.add_clause(*block)
    return models


# ---------------------------------------------------------------------------
# 2. Calibration Graph Constructor: C_k + 1 pendant edge (has a deg-3 vertex!)
# ---------------------------------------------------------------------------

def make_cycle_plus_pendant(k: int) -> Graph:
    """
    C_k on vertices 0..k-1 plus a pendant edge (0, k) attached to vertex 0.
    Vertex 0 has degree 3 with CCW rotation [0, k-1, k] = [(0,1), (k-1,0), (0,k)].
    For k=5, C5 + pendant is thrackleable with a degree-3 vertex!
    """
    edges = [(i, (i + 1) % k) for i in range(k)]
    edges.append((0, k))
    rot0 = [0, k - 1, k]
    return Graph(name=f"C{k}_pendant", n=k + 1, edges=edges, rotations={0: rot0})


# ---------------------------------------------------------------------------
# 3. Direct Independent Verifier for D_{K_{1,3}} (3-edge claw slit disk)
# ---------------------------------------------------------------------------

def get_deg3_claws(G: Graph) -> List[Tuple[int, List[int], List[int], List[int]]]:
    """
    For every degree-3 vertex u with CCW rotation rot(u) = [e0, e1, e2],
    returns (u, spokes_cw, tips_cw, sigs_cw) where:
      spokes_cw = [e0, e2, e1] (CW cyclic order around u, matching positive dD orientation)
      tips_cw[k] = endpoint of spokes_cw[k] other than u
      sigs_cw[k] = +1 if G.edges[spokes_cw[k]] == (u, tips_cw[k]) else -1 (outward orientation)
    """
    claws = []
    for u in range(G.n):
        if len(G.incident[u]) != 3:
            continue
        e0, e1, e2 = G.rotations[u]
        spokes = [e0, e2, e1]
        tips = []
        sigs = []
        for s in spokes:
            ts, hs = G.edges[s]
            if ts == u:
                tips.append(hs)
                sigs.append(1)
            else:
                assert hs == u
                tips.append(ts)
                sigs.append(-1)
        assert len(set(tips)) == 3, "Simple graph must have 3 distinct claw tips"
        claws.append((u, spokes, tips, sigs))
    return claws


def verify_k13_directly(
    G: Graph,
    enc: TKEncoder,
    assignment: Dict[int, bool],
    check_chord_leg: bool = True,
) -> Tuple[bool, str]:
    """
    Independent direct verifier of D_{K_{1,3}} = S^2 \\ (s0 U s1 U s2) for every degree-3 vertex u.
    Constructs the explicit 9-stretch cyclic boundary dD_{K_{1,3}} and verifies:
      1. All active Chord-Chord signed crossing equalities (and non-interleaving for adjacent edges).
      2. (If check_chord_leg) All active Chord-Leg side consistency equations for every interior vertex z.
    """
    sgn, rank = extract_pattern(G, enc, assignment)
    claws = get_deg3_claws(G)
    for u, spokes, tips, sigs in claws:
        spoke_set = set(spokes)
        tip_set = set(tips)
        tip_to_k = {tips[k]: k for k in range(3)}

        # Build explicit 9-stretch cyclic boundary
        cyc = []
        for k in range(3):
            sk = spokes[k]
            wk = tips[k]
            sigk = sigs[k]
            ind = sorted(G.indep[sk], key=lambda f: sigk * rank[sk][f])
            left_bank, right_bank = [], []
            for f in ind:
                s_fk = sigk * sgn[(f, sk)]
                if s_fk == 1:
                    left_bank.append(("bank", k, f, "tail"))
                    right_bank.append(("bank", k, f, "head"))
                else:
                    left_bank.append(("bank", k, f, "head"))
                    right_bank.append(("bank", k, f, "tail"))
            right_bank.reverse()
            corner_wk = [("corner", k, f) for f in corner_list_cw(G, wk, sk)]
            cyc.extend(left_bank)
            cyc.extend(corner_wk)
            cyc.extend(right_bank)

        pos = {pt: i for i, pt in enumerate(cyc)}
        assert len(pos) == len(cyc)

        def in_arc(X, A, B):
            px, pa, pb = pos[X], pos[A], pos[B]
            if pa < pb:
                return pa < px < pb
            return px > pa or px < pb

        # Extract all active chords for every edge f not in spokes
        # Each chord is (f, X1, X2, delta, meets_fn)
        all_chords = []
        for f in range(G.m):
            if f in spoke_set:
                continue
            tf, hf = G.edges[f]
            assert u not in (tf, hf)
            # Collect boundary hits along f in increasing order along f (from tf to hf):
            # Entry is (order_key, point_in, point_out, is_tip, spoke_edge_or_None)
            hits = []
            if tf in tip_to_k:
                k = tip_to_k[tf]
                hits.append((-1, ("corner", k, f), ("corner", k, f), True, None))
            for k in range(3):
                sk = spokes[k]
                if G.is_indep[f][sk]:
                    hits.append((
                        rank[f][sk],
                        ("bank", k, f, "tail"),
                        ("bank", k, f, "head"),
                        False,
                        sk,
                    ))
            if hf in tip_to_k:
                k = tip_to_k[hf]
                hits.append((len(G.indep[f]), ("corner", k, f), ("corner", k, f), True, None))
            hits.sort(key=lambda x: x[0])

            # Consecutive pairs of hits form active chords along f (oriented forward along f)
            for idx in range(len(hits) - 1):
                p1, _, out1, is_t1, _ = hits[idx]
                p2, in2, _, is_t2, _ = hits[idx + 1]
                # Chord goes out1 -> in2 with delta = +1
                def make_meets(_f=f, _p1=p1, _p2=p2, _t1=is_t1, _t2=is_t2):
                    def _meets(g):
                        rg = rank[_f][g]
                        lo_ok = True if _t1 else (_p1 < rg)
                        hi_ok = True if _t2 else (rg < _p2)
                        return lo_ok and hi_ok
                    return _meets
                all_chords.append((f, out1, in2, 1, make_meets()))

        # 1. Check Chord-Chord for distinct edges f != g
        for i in range(len(all_chords)):
            f, X1f, X2f, df, mf = all_chords[i]
            for j in range(i + 1, len(all_chords)):
                g, X1g, X2g, dg, mg = all_chords[j]
                if f == g:
                    continue
                rhs = int(in_arc(X1g, X1f, X2f)) - int(in_arc(X2g, X1f, X2f))
                if not G.is_indep[f][g]:
                    lhs = 0
                else:
                    cross = mf(g) and mg(f)
                    lhs = (df * dg * sgn[(f, g)]) if cross else 0
                if lhs != rhs:
                    return False, (
                        f"D_K13(u={u}) Chord-Chord failed on ({f},{g}): lhs={lhs} != rhs={rhs}"
                    )

        # 2. Check Chord-Leg side consistency for every active chord and interior vertex z
        if check_chord_leg:
            for f, X1f, X2f, df, mf in all_chords:
                for z in range(G.n):
                    if z == u or z in tip_set:
                        continue
                    side_vals = set()
                    for g in G.incident[z]:
                        tg, hg = G.edges[g]
                        eps_z = 1 if hg == z else -1  # leg oriented Q -> z
                        # Find spoke closest to z along g
                        g_spokes = [(rank[g][spokes[k]], k, spokes[k]) for k in range(3) if G.is_indep[g][spokes[k]]]
                        assert len(g_spokes) >= 2
                        if z == tg:
                            r_hit, k_hit, s_hit = min(g_spokes, key=lambda x: x[0])
                            Q = ("bank", k_hit, g, "tail")
                            meets_leg = G.is_indep[f][g] and (rank[g][f] < r_hit)
                        else:
                            r_hit, k_hit, s_hit = max(g_spokes, key=lambda x: x[0])
                            Q = ("bank", k_hit, g, "head")
                            meets_leg = G.is_indep[f][g] and (r_hit < rank[g][f])

                        q_in = int(in_arc(Q, X1f, X2f))
                        if G.is_indep[f][g] and mf(g) and meets_leg:
                            cross_val = df * eps_z * sgn[(f, g)]
                        else:
                            cross_val = 0
                        side_z = q_in - cross_val
                        if side_z not in (0, 1):
                            return False, (
                                f"D_K13(u={u}) Chord-Leg impossible for C_{f}, z={z}, g={g}: "
                                f"q_in={q_in}, cross_val={cross_val}"
                            )
                        side_vals.add(side_z)
                    if len(side_vals) > 1:
                        return False, (
                            f"D_K13(u={u}) Chord-Leg inconsistent side for C_{f}, z={z}: {side_vals}"
                        )

    return True, f"OK (D_K13 verified on {len(claws)} degree-3 vertices)"


# ---------------------------------------------------------------------------
# 4. Modular CNF Encoder: (K) + D2(chord / chord+leg) + D_{K_{1,3}} + R-III
# ---------------------------------------------------------------------------

class K13R3Encoder(R3HybridEncoder):
    """
    Extends R3HybridEncoder with 100% sound D_{K_{1,3}} claw slit disk constraints
    at every degree-3 vertex u.
    """

    def encode_full_modular(
        self,
        include_T: bool = False,
        include_K: bool = True,
        include_disk2: bool = True,
        include_d2_chord_leg: bool = False,
        include_k13: bool = False,
        include_k13_chord_leg: bool = True,
        include_r3_sink: bool = True,
    ):
        self._alloc_pattern_vars()
        self._encode_linear_orders()
        c_ord = len(self.cnf.clauses)
        v_ord = self.cnf.num_vars

        if include_T:
            self._encode_condition_T()
        c_T = len(self.cnf.clauses) - c_ord
        v_T = self.cnf.num_vars - v_ord

        if include_K:
            self._encode_condition_K()
        c_K = len(self.cnf.clauses) - c_ord - c_T
        v_K = self.cnf.num_vars - v_ord - v_T

        if include_disk2:
            self._encode_all_disk2(include_chord_leg=include_d2_chord_leg)
        c_D2 = len(self.cnf.clauses) - c_ord - c_T - c_K
        v_D2 = self.cnf.num_vars - v_ord - v_T - v_K

        if include_k13:
            self._encode_all_k13(include_chord_leg=include_k13_chord_leg)
        c_K13 = len(self.cnf.clauses) - c_ord - c_T - c_K - c_D2
        v_K13 = self.cnf.num_vars - v_ord - v_T - v_K - v_D2

        if include_r3_sink:
            self._encode_r3_sink()
        c_R3 = len(self.cnf.clauses) - c_ord - c_T - c_K - c_D2 - c_K13
        v_R3 = self.cnf.num_vars - v_ord - v_T - v_K - v_D2 - v_K13

        self.stats = {
            "pattern_vars": len(self.sgn_var) + len(self.ord_var),
            "sgn_vars": len(self.sgn_var),
            "ord_vars": len(self.ord_var),
            "ord_clauses": c_ord,
            "T_aux_vars": v_T,
            "T_clauses": c_T,
            "K_aux_vars": v_K,
            "K_clauses": c_K,
            "D2_aux_vars": v_D2,
            "D2_clauses": c_D2,
            "K13_aux_vars": v_K13,
            "K13_clauses": c_K13,
            "R3_aux_vars": v_R3,
            "R3_clauses": c_R3,
            "total_vars": self.cnf.num_vars,
            "total_clauses": len(self.cnf.clauses),
        }
        return self.cnf

    def _encode_all_k13(self, include_chord_leg: bool = True) -> None:
        for u, spokes, tips, sigs in get_deg3_claws(self.G):
            self._encode_k13_claw(u, spokes, tips, sigs, include_chord_leg=include_chord_leg)

    def _encode_k13_claw(
        self,
        u: int,
        spokes: List[int],
        tips: List[int],
        sigs: List[int],
        include_chord_leg: bool = True,
    ) -> None:
        G = self.G
        spoke_set = set(spokes)
        tip_set = set(tips)
        tip_to_k = {tips[k]: k for k in range(3)}
        cv = [{e: i for i, e in enumerate(corner_list_cw(G, tips[k], spokes[k]))} for k in range(3)]

        def ord_along(k: int, f: int, g: int) -> int:
            sk, sigk = spokes[k], sigs[k]
            return self.ord_lit(sk, f, g) if sigk == 1 else self.ord_lit(sk, g, f)

        def sgn_along(f: int, k: int) -> int:
            sk, sigk = spokes[k], sigs[k]
            return self.sgn_lit(f, sk) if sigk == 1 else -self.sgn_lit(f, sk)

        # Cache for same-spoke bank-vs-bank linear precedence: (k, f, t_f, g, t_g) -> z
        # True iff (f, t_f) < (g, t_g) along stretches 3k (left, increasing), 3k+1 (corner), 3k+2 (right, decreasing).
        bank_prec_cache: Dict[Tuple[int, int, int, int, int], int] = {}

        def prec_same_spoke(k: int, P: Tuple[int, str, Optional[int]], Q: Tuple[int, str, Optional[int]]):
            """Returns bool or CNF literal for P < Q on spoke k (stretches 3k, 3k+1, 3k+2)."""
            fp, kp, tp = P
            fq, kq, tq = Q
            if kp == "corner" and kq == "corner":
                return cv[k][fp] < cv[k][fq]
            if kp == "corner" and kq == "bank":
                assert tq is not None
                return -tq  # stretch 3k+1 < 3k+2 (right, tq=False)
            if kp == "bank" and kq == "corner":
                assert tp is not None
                return tp  # stretch 3k (left, tp=True) < 3k+1
            # Both bank
            assert tp is not None and tq is not None
            if fp == fq:
                return tp  # opposite banks of same crossing: left < right iff tp
            key = (k, fp, tp, fq, tq)
            if key in bank_prec_cache:
                return bank_prec_cache[key]
            O = ord_along(k, fp, fq)
            z = self.cnf.new_var()
            self.cnf.add_clause(-tp, tq, z)
            self.cnf.add_clause(tp, -tq, -z)
            self.cnf.add_clause(-tp, -tq, -O, z)
            self.cnf.add_clause(-tp, -tq, O, -z)
            self.cnf.add_clause(tp, tq, O, z)
            self.cnf.add_clause(tp, tq, -O, -z)
            bank_prec_cache[key] = z
            return z

        def in_arc_k13(
            Q_k: int,
            Q_pt: Tuple[int, str, Optional[int]],
            k1: int,
            X1_pt: Tuple[int, str, Optional[int]],
            k2: int,
            X2_pt: Tuple[int, str, Optional[int]],
        ):
            """
            Returns bool or CNF literal for Q in open cyclic arc (X1, X2),
            given k1 < k2 (so X1 < X2 always holds in stretches 0..8).
            """
            assert k1 < k2
            if Q_k < k1 or Q_k > k2:
                return False
            if k1 < Q_k < k2:
                return True
            if Q_k == k1:
                return prec_same_spoke(k1, X1_pt, Q_pt)
            # Q_k == k2
            return prec_same_spoke(k2, Q_pt, X2_pt)

        # Build all potential chords across all edges f not in spokes.
        # Each chord dict has:
        #   f: edge index
        #   active: True or int lit
        #   k1, k2: ints with 0 <= k1 < k2 <= 2
        #   x1_pt: (f, "corner"|"bank", None|lit)
        #   x2_pt: (f, "corner"|"bank", None|lit)
        #   delta: bool or int lit (True iff chord orientation k1 -> k2 agrees with f)
        #   meets_spec: tuple describing meets(g) for g in I(f)
        potential_chords: List[Dict[str, object]] = []

        def make_spoke_spoke_chord(f: int, a: int, b: int, active_lit) -> Dict[str, object]:
            assert a < b
            sa, sb = spokes[a], spokes[b]
            o_ab = self.ord_lit(f, sa, sb)
            s_fa = sgn_along(f, a)
            s_fb = sgn_along(f, b)
            t1 = self.cnf.add_xor2(o_ab, s_fa)
            t2 = -self.cnf.add_xor2(o_ab, s_fb)
            return {
                "f": f,
                "active": active_lit,
                "k1": a,
                "k2": b,
                "x1_pt": (f, "bank", t1),
                "x2_pt": (f, "bank", t2),
                "delta": o_ab,
                "meets_spec": ("between", sa, sb),
            }

        def make_tip_spoke_chord(
            f: int, a: int, b: int, is_tail_tip: bool, active_lit
        ) -> Dict[str, object]:
            """Chord between corner w_a and bank of spoke s_b."""
            sb = spokes[b]
            s_fb = sgn_along(f, b)
            if is_tail_tip:
                # f goes w_a -> s_b, hits tail side of f at s_b (t = s_fb)
                t_b = s_fb
                meets_spec = ("before", sb)
                delta = a < b
            else:
                # f goes s_b -> w_a, leaves head side of f at s_b (t = -s_fb)
                t_b = -s_fb
                meets_spec = ("after", sb)
                delta = b < a
            pt_a = (f, "corner", None)
            pt_b = (f, "bank", t_b)
            if a < b:
                return {
                    "f": f,
                    "active": active_lit,
                    "k1": a,
                    "k2": b,
                    "x1_pt": pt_a,
                    "x2_pt": pt_b,
                    "delta": delta,
                    "meets_spec": meets_spec,
                }
            else:
                return {
                    "f": f,
                    "active": active_lit,
                    "k1": b,
                    "k2": a,
                    "x1_pt": pt_b,
                    "x2_pt": pt_a,
                    "delta": delta,
                    "meets_spec": meets_spec,
                }

        for f in range(G.m):
            if f in spoke_set:
                continue
            tf, hf = G.edges[f]
            assert u not in (tf, hf)
            tf_tip = tf in tip_to_k
            hf_tip = hf in tip_to_k
            if tf_tip and hf_tip:
                # Case A: connects two distinct tips w_a and w_b, crosses third spoke s_c
                a, b = tip_to_k[tf], tip_to_k[hf]
                c = 3 - a - b
                potential_chords.append(make_tip_spoke_chord(f, a, c, True, True))
                potential_chords.append(make_tip_spoke_chord(f, b, c, False, True))
            elif tf_tip or hf_tip:
                # Case B: incident to one tip w_a, crosses other two spokes {s_b, s_c} (b < c)
                a = tip_to_k[tf] if tf_tip else tip_to_k[hf]
                others = sorted([0, 1, 2])
                others.remove(a)
                b, c = others[0], others[1]
                # Always-active chord between s_b and s_c
                potential_chords.append(make_spoke_spoke_chord(f, b, c, True))
                # Two conditional tip-spoke chords
                o_bc = self.ord_lit(f, spokes[b], spokes[c])
                if tf_tip:
                    # f leaves w_a: hits s_b first iff o_bc, else s_c first
                    potential_chords.append(make_tip_spoke_chord(f, a, b, True, o_bc))
                    potential_chords.append(make_tip_spoke_chord(f, a, c, True, -o_bc))
                else:
                    # f arrives at w_a: hits s_b last iff -o_bc (s_c <_f s_b), else s_c last
                    potential_chords.append(make_tip_spoke_chord(f, a, b, False, -o_bc))
                    potential_chords.append(make_tip_spoke_chord(f, a, c, False, o_bc))
            else:
                # Case C: independent of all 3 spokes -> 3 potential spoke-spoke chords
                for a, b, c in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                    # Active iff s_c is NOT between s_a and s_b on f
                    act_ab = -self.cnf.add_xor2(
                        self.ord_lit(f, spokes[a], spokes[c]),
                        self.ord_lit(f, spokes[b], spokes[c]),
                    )
                    potential_chords.append(make_spoke_spoke_chord(f, a, b, act_ab))

        # Cache for meets_chord(g, f, meets_spec)
        meets_cache: Dict[Tuple[int, int, Tuple], int] = {}

        def meets_chord(g: int, f: int, spec: Tuple) -> int:
            key = (g, f, spec)
            if key in meets_cache:
                return meets_cache[key]
            kind = spec[0]
            if kind == "before":
                res = self.ord_lit(f, g, spec[1])
            elif kind == "after":
                res = self.ord_lit(f, spec[1], g)
            else:  # between
                res = self.cnf.add_xor2(
                    self.ord_lit(f, spec[1], g),
                    self.ord_lit(f, spec[2], g),
                )
            meets_cache[key] = res
            return res

        def emit_guarded_signed_eq(guard: List[int], b1, b2, act, pos):
            """Under guard (all False => active), enforce b1 - b2 == act * (2*pos - 1)."""
            if act is False:
                self._encode_rhs_eq_val(guard, 0, b1, b2)
                return
            for v in (-1, 0, 1):
                g_lits = self._term_guard_lits(act, pos, v)
                if g_lits is not None:
                    self._encode_rhs_eq_val(guard + g_lits, v, b1, b2)

        # 1. Chord-Chord constraints for all pairs of potential chords on distinct edges f < g
        n_ch = len(potential_chords)
        for i in range(n_ch):
            cf = potential_chords[i]
            f = cf["f"]
            act_f = cf["active"]
            for j in range(i + 1, n_ch):
                cg = potential_chords[j]
                g = cg["f"]
                if f == g:
                    continue
                act_g = cg["active"]
                guard: List[int] = []
                if act_f is not True:
                    guard.append(-act_f)
                if act_g is not True:
                    guard.append(-act_g)

                b1 = in_arc_k13(cg["k1"], cg["x1_pt"], cf["k1"], cf["x1_pt"], cf["k2"], cf["x2_pt"])
                b2 = in_arc_k13(cg["k2"], cg["x2_pt"], cf["k1"], cf["x1_pt"], cf["k2"], cf["x2_pt"])

                if not G.is_indep[f][g]:
                    self._encode_rhs_eq_val(guard, 0, b1, b2)
                else:
                    m1 = meets_chord(g, f, cf["meets_spec"])
                    m2 = meets_chord(f, g, cg["meets_spec"])
                    act_cross = self.cnf.add_and(m1, m2)
                    pos_cross = self._xnor_lits([cf["delta"], cg["delta"], self.sgn_lit(f, g)])
                    assert not isinstance(pos_cross, bool)
                    emit_guarded_signed_eq(guard, b1, b2, act_cross, pos_cross)

        if not include_chord_leg:
            return

        # 2. Chord-Leg side consistency for every potential chord C_f and interior vertex z
        interior_verts = [z for z in range(G.n) if z != u and z not in tip_set]
        for cf in potential_chords:
            f = cf["f"]
            act_f = cf["active"]
            base_guard: List[int] = [] if act_f is True else [-act_f]
            for z in interior_verts:
                side_z = self.cnf.new_var()
                for g in G.incident[z]:
                    tg, hg = G.edges[g]
                    eps_z = (hg == z)  # True (+1) iff g directed Q -> z
                    indep_fg = G.is_indep[f][g]
                    if indep_fg:
                        pos_fg = self._xnor_lits([cf["delta"], eps_z, self.sgn_lit(f, g)])
                        mf_g = meets_chord(g, f, cf["meets_spec"])
                    else:
                        pos_fg = None
                        mf_g = False

                    def combine_act(m_leg):
                        if not indep_fg or m_leg is False or mf_g is False:
                            return False
                        return self.cnf.add_and(mf_g, m_leg)

                    # Determine which spokes g crosses (either 2 if tip-incident, or 3 if independent)
                    g_tip_k = None
                    if tg in tip_to_k:
                        g_tip_k = tip_to_k[tg]
                    elif hg in tip_to_k:
                        g_tip_k = tip_to_k[hg]

                    if g_tip_k is not None:
                        others = [k for k in (0, 1, 2) if k != g_tip_k]
                        b, c = others[0], others[1]
                        o_bc = self.ord_lit(g, spokes[b], spokes[c])
                        s_gb = sgn_along(g, b)
                        s_gc = sgn_along(g, c)
                        if z == tg:
                            # Hits b first if o_bc else c first (tail side)
                            q_b = in_arc_k13(b, (g, "bank", s_gb), cf["k1"], cf["x1_pt"], cf["k2"], cf["x2_pt"])
                            m_b = self.ord_lit(g, f, spokes[b]) if indep_fg else False
                            emit_guarded_signed_eq(base_guard + [-o_bc], q_b, side_z, combine_act(m_b), pos_fg)

                            q_c = in_arc_k13(c, (g, "bank", s_gc), cf["k1"], cf["x1_pt"], cf["k2"], cf["x2_pt"])
                            m_c = self.ord_lit(g, f, spokes[c]) if indep_fg else False
                            emit_guarded_signed_eq(base_guard + [o_bc], q_c, side_z, combine_act(m_c), pos_fg)
                        else:
                            # Hits c last if o_bc else b last (head side)
                            q_c = in_arc_k13(c, (g, "bank", -s_gc), cf["k1"], cf["x1_pt"], cf["k2"], cf["x2_pt"])
                            m_c = self.ord_lit(g, spokes[c], f) if indep_fg else False
                            emit_guarded_signed_eq(base_guard + [-o_bc], q_c, side_z, combine_act(m_c), pos_fg)

                            q_b = in_arc_k13(b, (g, "bank", -s_gb), cf["k1"], cf["x1_pt"], cf["k2"], cf["x2_pt"])
                            m_b = self.ord_lit(g, spokes[b], f) if indep_fg else False
                            emit_guarded_signed_eq(base_guard + [o_bc], q_b, side_z, combine_act(m_b), pos_fg)
                    else:
                        # g independent of all 3 spokes: 3 cases for which spoke k is closest to z
                        for k in (0, 1, 2):
                            a, b = [x for x in (0, 1, 2) if x != k]
                            s_gk = sgn_along(g, k)
                            if z == tg:
                                # s_k is FIRST iff (s_k <_g s_a) AND (s_k <_g s_b)
                                l_guard = base_guard + [
                                    -self.ord_lit(g, spokes[k], spokes[a]),
                                    -self.ord_lit(g, spokes[k], spokes[b]),
                                ]
                                q_k = in_arc_k13(k, (g, "bank", s_gk), cf["k1"], cf["x1_pt"], cf["k2"], cf["x2_pt"])
                                m_k = self.ord_lit(g, f, spokes[k]) if indep_fg else False
                                emit_guarded_signed_eq(l_guard, q_k, side_z, combine_act(m_k), pos_fg)
                            else:
                                # s_k is LAST iff (s_a <_g s_k) AND (s_b <_g s_k)
                                l_guard = base_guard + [
                                    -self.ord_lit(g, spokes[a], spokes[k]),
                                    -self.ord_lit(g, spokes[b], spokes[k]),
                                ]
                                q_k = in_arc_k13(k, (g, "bank", -s_gk), cf["k1"], cf["x1_pt"], cf["k2"], cf["x2_pt"])
                                m_k = self.ord_lit(g, spokes[k], f) if indep_fg else False
                                emit_guarded_signed_eq(l_guard, q_k, side_z, combine_act(m_k), pos_fg)


# ---------------------------------------------------------------------------
# 5. Phase 1: 100% Soundness Calibration (FP = 0 Mandatory)
# ---------------------------------------------------------------------------

def run_phase1_calibration() -> Dict[str, object]:
    os.makedirs(TMP_DIR, exist_ok=True)
    print("==========================================================================")
    print("PHASE 1: 100% Soundness Calibration (FP = 0 MANDATORY)")
    print("==========================================================================")
    report: Dict[str, object] = {}

    # 1. C5: exact 2/2 valid thrackle models
    G_c5 = make_cycle(5)
    enc_c5 = K13R3Encoder(G_c5)
    enc_c5.encode_full_modular(
        include_T=False, include_K=True, include_disk2=True,
        include_d2_chord_leg=True, include_k13=True, include_k13_chord_leg=True,
        include_r3_sink=True,
    )
    m_c5 = enumerate_all_models_1t(G_c5, enc_c5, "cal_C5")
    assert len(m_c5) == 2, f"Expected 2 models on C5, got {len(m_c5)}"
    for m in m_c5:
        ok, msg = verify_model_directly(G_c5, enc_c5, m)
        assert ok, msg
        ok2, msg2 = verify_disk2_directly(G_c5, enc_c5, m)
        assert ok2, msg2
        ok3, msg3 = verify_r3_sink_directly(G_c5, enc_c5, m)
        assert ok3, msg3
    print(f"[C5] (K)+D2(c+l)+K13+R3: {len(m_c5)}/2 valid models | PASS")
    report["C5"] = {"models": len(m_c5), "expected": 2, "pass": True}

    # 2. C6: exact 4/16 R-III sink models (1 per R-III class, 0 spurious)
    G_c6 = make_cycle(6)
    enc_c6_tk = K13R3Encoder(G_c6)
    enc_c6_tk.encode_full_modular(
        include_T=True, include_K=True, include_disk2=False, include_k13=False, include_r3_sink=False
    )
    m_c6_all16 = enumerate_all_models_1t(G_c6, enc_c6_tk, "cal_C6_all16")
    assert len(m_c6_all16) == 16

    triples_c6 = get_indep_triples(G_c6)
    pat_to_idx = {tuple(sorted(m.items())): idx for idx, m in enumerate(m_c6_all16)}
    adj_m = {i: set() for i in range(16)}
    for idx, pat in enumerate(m_c6_all16):
        _, rank = extract_pattern(G_c6, enc_c6_tk, pat)
        for e1, e2, e3 in triples_c6:
            tri_set = {e1, e2, e3}
            ef = True
            for s, a, b in ((e1, e2, e3), (e2, e1, e3), (e3, e1, e2)):
                lo, hi = min(rank[s][a], rank[s][b]), max(rank[s][a], rank[s][b])
                if any(lo < rank[s][f] < hi for f in G_c6.indep[s] if f not in tri_set):
                    ef = False
                    break
            if ef:
                fl = apply_r3_flip(G_c6, enc_c6_tk, pat, e1, e2, e3)
                fk = tuple(sorted(fl.items()))
                if fk in pat_to_idx:
                    j = pat_to_idx[fk]
                    adj_m[idx].add(j)
                    adj_m[j].add(idx)
    seen = set()
    r3_classes = []
    for i in range(16):
        if i in seen:
            continue
        comp = []
        q = deque([i])
        seen.add(i)
        while q:
            c = q.popleft()
            comp.append(c)
            for nxt in adj_m[c]:
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        r3_classes.append(set(comp))
    assert len(r3_classes) == 4 and all(len(c) == 4 for c in r3_classes)

    enc_c6 = K13R3Encoder(G_c6)
    enc_c6.encode_full_modular(
        include_T=False, include_K=True, include_disk2=True,
        include_d2_chord_leg=True, include_k13=True, include_k13_chord_leg=True,
        include_r3_sink=True,
    )
    m_c6 = enumerate_all_models_1t(G_c6, enc_c6, "cal_C6_full")
    assert len(m_c6) == 4, f"Expected 4 models on C6, got {len(m_c6)}"
    hit_classes = []
    for m in m_c6:
        ok1, msg1 = verify_model_directly(G_c6, enc_c6, m)
        assert ok1, msg1
        ok2, msg2 = verify_disk2_directly(G_c6, enc_c6, m)
        assert ok2, msg2
        ok3, msg3 = verify_r3_sink_directly(G_c6, enc_c6, m)
        assert ok3, msg3
        midx = pat_to_idx[tuple(sorted(m.items()))]
        for cidx, cset in enumerate(r3_classes):
            if midx in cset:
                hit_classes.append(cidx)
    assert sorted(hit_classes) == [0, 1, 2, 3]
    print(f"[C6] (K)+D2(c+l)+K13+R3: {len(m_c6)}/16 R-III sink models (1 per class, 0 spurious) | PASS")
    report["C6"] = {"models": len(m_c6), "total_true": 16, "spurious": 0, "pass": True}

    # 3. C4: UNSAT
    G_c4 = make_cycle(4)
    enc_c4 = K13R3Encoder(G_c4)
    enc_c4.encode_full_modular(
        include_T=False, include_K=True, include_disk2=True,
        include_d2_chord_leg=True, include_k13=True, include_k13_chord_leg=True,
        include_r3_sink=True,
    )
    p_c4 = os.path.join(TMP_DIR, "cal_C4.cnf")
    enc_c4.cnf.write_dimacs(p_c4)
    r_c4 = run_cadical_1t(p_c4, timeout_s=10)
    assert r_c4["verdict"] == "UNSAT"
    print(f"[C4] (K)+D2(c+l)+K13+R3: {r_c4['verdict']} in {r_c4['wall_s']:.4f}s | PASS")
    report["C4"] = {"verdict": r_c4["verdict"], "wall_s": r_c4["wall_s"], "pass": True}

    # 4. C5 + 1 pendant edge (HAS a degree-3 vertex AND IS THRACKLEABLE!)
    G_c5p = make_cycle_plus_pendant(5)
    print(f"\n[C5+pendant] n={G_c5p.n} m={G_c5p.m} deg3_claws={len(get_deg3_claws(G_c5p))} triples={len(get_indep_triples(G_c5p))}")
    enc_c5p_tk = K13R3Encoder(G_c5p)
    enc_c5p_tk.encode_full_modular(
        include_T=True, include_K=True, include_disk2=False, include_k13=False, include_r3_sink=False
    )
    m_c5p_tk = enumerate_all_models_1t(G_c5p, enc_c5p_tk, "cal_C5p_TK", max_models=200)
    assert len(m_c5p_tk) > 0, "C5+pendant MUST be thrackleable!"
    # Direct verifier check on ALL true (T)+(K) models!
    for idx, m in enumerate(m_c5p_tk):
        ok_tk, msg_tk = verify_model_directly(G_c5p, enc_c5p_tk, m)
        assert ok_tk, f"C5+pendant true model {idx} failed (T)+(K): {msg_tk}"
        ok_d2, msg_d2 = verify_disk2_directly(G_c5p, enc_c5p_tk, m)
        assert ok_d2, f"C5+pendant true model {idx} failed verify_disk2_directly: {msg_d2}"
        ok_k13, msg_k13 = verify_k13_directly(G_c5p, enc_c5p_tk, m, check_chord_leg=True)
        assert ok_k13, f"C5+pendant true model {idx} failed verify_k13_directly: {msg_k13}"
    print(f"  All {len(m_c5p_tk)} true (T)+(K) models passed verify_disk2_directly AND verify_k13_directly (chord+leg)!")

    # Enumerate true (T)+(K)+R3 models
    enc_c5p_tkr3 = K13R3Encoder(G_c5p)
    enc_c5p_tkr3.encode_full_modular(
        include_T=True, include_K=True, include_disk2=False, include_k13=False, include_r3_sink=True
    )
    m_c5p_tkr3 = enumerate_all_models_1t(G_c5p, enc_c5p_tkr3, "cal_C5p_TKR3", max_models=200)
    set_tkr3 = {tuple(sorted(m.items())) for m in m_c5p_tkr3}
    assert len(set_tkr3) > 0

    # Test CNF soundness across all 4 strengthening configs on C5+pendant!
    c5p_configs = {}
    for cfg_name, d2_cl, use_k13, k13_cl in [
        ("baseline_D2chord", False, False, False),
        ("D2_chord_leg", True, False, False),
        ("D2chord_K13_chord_leg", False, True, True),
        ("D2_chord_leg_K13_chord_leg", True, True, True),
    ]:
        enc = K13R3Encoder(G_c5p)
        enc.encode_full_modular(
            include_T=False, include_K=True, include_disk2=True,
            include_d2_chord_leg=d2_cl, include_k13=use_k13, include_k13_chord_leg=k13_cl,
            include_r3_sink=True,
        )
        ms = enumerate_all_models_1t(G_c5p, enc, f"cal_C5p_{cfg_name}", max_models=200)
        set_ms = {tuple(sorted(m.items())) for m in ms}
        missing = set_tkr3 - set_ms
        spurious = set_ms - set_tkr3
        assert len(missing) == 0, f"SOUNDNESS BUG on C5+pendant {cfg_name}: lost {len(missing)} true models!"
        print(
            f"  [C5+pendant] {cfg_name:28s}: {len(set_ms)} models "
            f"(true={len(set_tkr3)}, lost=0, spurious={len(spurious)}) | "
            f"vars={enc.stats['total_vars']} cl={enc.stats['total_clauses']} (K13_cl={enc.stats['K13_clauses']}) | PASS"
        )
        c5p_configs[cfg_name] = {
            "models": len(set_ms),
            "true_r3_models": len(set_tkr3),
            "lost": 0,
            "spurious": len(spurious),
            "vars": enc.stats["total_vars"],
            "clauses": enc.stats["total_clauses"],
        }
    report["C5_pendant"] = {
        "true_TK_models": len(m_c5p_tk),
        "true_TKR3_models": len(set_tkr3),
        "direct_verifier_all_pass": True,
        "configs": c5p_configs,
        "pass": True,
    }

    # 5. Theta(3,3,3) rot0: UNSAT across all 4 configs
    G_th = make_theta(3, 3, 3, "rot0")
    print(f"\n[Theta(3,3,3) rot0] n={G_th.n} m={G_th.m} deg3_claws={len(get_deg3_claws(G_th))} ({G_th.lps_info})")
    th333_res = {}
    for cfg_name, d2_cl, use_k13, k13_cl in [
        ("baseline_D2chord", False, False, False),
        ("D2_chord_leg", True, False, False),
        ("D2chord_K13_chord_leg", False, True, True),
        ("D2_chord_leg_K13_chord_leg", True, True, True),
    ]:
        t0 = time.monotonic()
        enc = K13R3Encoder(G_th)
        enc.encode_full_modular(
            include_T=False, include_K=True, include_disk2=True,
            include_d2_chord_leg=d2_cl, include_k13=use_k13, include_k13_chord_leg=k13_cl,
            include_r3_sink=True,
        )
        enc_s = time.monotonic() - t0
        cnf_p = os.path.join(TMP_DIR, f"cal_Theta333_{cfg_name}.cnf")
        enc.cnf.write_dimacs(cnf_p)
        res = run_cadical_1t(cnf_p, timeout_s=20)
        assert res["verdict"] == "UNSAT", f"Theta(3,3,3) rot0 {cfg_name} got {res['verdict']}"
        print(
            f"  {cfg_name:28s} | vars={enc.stats['total_vars']:6d} "
            f"(D2={enc.stats['D2_aux_vars']:5d}, K13={enc.stats['K13_aux_vars']:5d}) "
            f"cl={enc.stats['total_clauses']:7d} enc={enc_s:.3f}s | "
            f"UNSAT wall={res['wall_s']:.4f}s conf={res['conflicts']}"
        )
        th333_res[cfg_name] = {
            "vars": enc.stats["total_vars"],
            "clauses": enc.stats["total_clauses"],
            "enc_s": round(enc_s, 4),
            "verdict": res["verdict"],
            "wall_s": round(res["wall_s"], 4),
            "conflicts": res["conflicts"],
        }
    report["Theta_3_3_3_rot0"] = {"configs": th333_res, "pass": True}
    return report


# ---------------------------------------------------------------------------
# 6. Phase 2: Theta(2,6,10) Orbit Verification, 8-Octant Benchmark & CEGAR
# ---------------------------------------------------------------------------

def verify_theta2610_orbits() -> Dict[str, object]:
    """Verifies exact rotation orbits of Theta(2,6,10) under Aut(G) x Z_2."""
    G0 = make_theta(2, 6, 10, "rot0")
    G1 = make_theta(2, 6, 10, "rot1")
    grp = build_theta_distinct_sym_group(G0, 2, 6, 10)

    # All 4 possible rotation assignments at deg-3 vertices 0 and 1
    e0_list = G0.rotations[0]  # [e0_a, e0_b, e0_c]
    e1_list = G0.rotations[1]  # [e1_a, e1_b, e1_c]
    rots_0 = [tuple(e0_list), (e0_list[0], e0_list[2], e0_list[1])]
    rots_1 = [tuple(e1_list), (e1_list[0], e1_list[2], e1_list[1])]
    all_rot_keys = set()
    for r0 in rots_0:
        for r1 in rots_1:
            all_rot_keys.add(canonical_rot_key({0: r0, 1: r1}))
    assert len(all_rot_keys) == 4

    orbits = []
    seen = set()
    for rk in sorted(all_rot_keys):
        if rk in seen:
            continue
        rot_dict = {v: r for v, r in rk}
        orb = set()
        for g in grp:
            img = canonical_rot_key(act_on_rotation(G0, g, rot_dict))
            orb.add(img)
        seen.update(orb)
        orbits.append(orb)

    k_rot0 = canonical_rot_key({0: tuple(G0.rotations[0]), 1: tuple(G0.rotations[1])})
    k_rot1 = canonical_rot_key({0: tuple(G1.rotations[0]), 1: tuple(G1.rotations[1])})
    rot0_in_same_orbit = any((k_rot0 in o and k_rot1 in o) for o in orbits)

    info = {
        "group_order": len(grp),
        "total_rotations": len(all_rot_keys),
        "num_non_isomorphic_orbits": len(orbits),
        "orbit_sizes": [len(o) for o in orbits],
        "rot0_and_rot1_non_isomorphic": not rot0_in_same_orbit,
        "rot0_lps_allowed": lps_parity_theta(2, 6, 10, "rot0"),
        "rot1_lps_allowed": lps_parity_theta(2, 6, 10, "rot1"),
    }
    print("\n==========================================================================")
    print("PHASE 2A: Theta(2,6,10) Rotation Orbit & LPS Parity Verification")
    print("==========================================================================")
    print(
        f"  |Aut(Theta(2,6,10)) x Z_2| = {info['group_order']} | "
        f"Total rotations = {info['total_rotations']} | "
        f"Non-isomorphic orbits = {info['num_non_isomorphic_orbits']} (sizes={info['orbit_sizes']})"
    )
    print(f"  rot0: LPS_allowed={info['rot0_lps_allowed']} (LPS-FORBIDDEN)")
    print(f"  rot1: LPS_allowed={info['rot1_lps_allowed']} (LPS-ALLOWED, sole n=17 bottleneck)")
    return info


def select_baseline_split_vars(G: Graph, enc: K13R3Encoder, all_clauses, total_vars: int, depth: int = 3):
    """Selects the exact same 3 split variables as tk_r3_cubes_probe.py on Baseline."""
    bcp = FastBCP2(total_vars, all_clauses)
    sgn_scores = []
    for (e, f), v in sorted(enc.sgn_var.items()):
        cp, ap = bcp.propagate([v])
        cn, an = bcp.propagate([-v])
        sgn_scores.append((min(ap, an), ap + an, ap, an, cp, cn, v, (e, f)))
    sgn_scores.sort(key=lambda x: (x[0], x[1]), reverse=True)

    deg3_edges = set()
    for u in range(G.n):
        if len(G.incident[u]) >= 3:
            deg3_edges.update(G.incident[u])
    ord_candidates = []
    for (e, f, g), v in sorted(enc.ord_var.items()):
        if (e in deg3_edges) or (f in deg3_edges and g in deg3_edges):
            ord_candidates.append((v, (e, f, g)))
    if len(ord_candidates) > 200:
        step = len(ord_candidates) / 200.0
        ord_candidates = [ord_candidates[int(i * step)] for i in range(200)]
    ord_scores = []
    for v, (e, f, g) in ord_candidates:
        cp, ap = bcp.propagate([v])
        cn, an = bcp.propagate([-v])
        ord_scores.append((min(ap, an), ap + an, ap, an, cp, cn, v, (e, f, g)))
    ord_scores.sort(key=lambda x: (x[0], x[1]), reverse=True)

    top_sgn = [x[6] for x in sgn_scores[:15]]
    pair_collapses = []
    best_pair_min = (-1, -1, None)
    for i in range(len(top_sgn)):
        v1 = top_sgn[i]
        for j in range(i + 1, len(top_sgn)):
            v2 = top_sgn[j]
            props = []
            for s1, s2, lbl in ((1, 1, "++"), (1, -1, "+-"), (-1, 1, "-+"), (-1, -1, "--")):
                c, p = bcp.propagate([s1 * v1, s2 * v2])
                props.append(p)
                if c:
                    pair_collapses.append((v1, v2, lbl, p))
            pmin, psum = min(props), sum(props)
            if (pmin, psum) > (best_pair_min[0], best_pair_min[1]):
                best_pair_min = (pmin, psum, (v1, v2))

    split_vars: List[int] = []
    if pair_collapses:
        split_vars.extend([pair_collapses[0][0], pair_collapses[0][1]])
    elif best_pair_min[2] is not None:
        split_vars.extend([best_pair_min[2][0], best_pair_min[2][1]])
    for x in sgn_scores:
        if len(split_vars) >= depth:
            break
        if x[6] not in split_vars:
            split_vars.append(x[6])
    if depth == 3 and ord_scores and ord_scores[0][0] > sgn_scores[2][0] * 1.2:
        split_vars[2] = ord_scores[0][6]
    split_vars = split_vars[:depth]

    # Map split_vars to canonical pattern keys so they are portable across fresh encoders!
    inv_sgn = {v: ("sgn", k) for k, v in enc.sgn_var.items()}
    inv_ord = {v: ("ord", k) for k, v in enc.ord_var.items()}
    split_keys = [inv_sgn[v] if v in inv_sgn else inv_ord[v] for v in split_vars]
    split_descs = [describe_var(G, enc, v) for v in split_vars]
    return split_keys, split_descs


def resolve_split_keys(enc: TKEncoder, split_keys: List[Tuple]) -> List[int]:
    out = []
    for kind, key in split_keys:
        if kind == "sgn":
            out.append(enc.sgn_var[key])
        else:
            out.append(enc.ord_var[key])
    return out


def run_cegar_on_octant(
    G: Graph,
    cfg_name: str,
    d2_cl: bool,
    use_k13: bool,
    k13_cl: bool,
    group,
    split_keys: List[Tuple],
    mask: int,
    cube_lbl: str,
    cap_s: float = 60.0,
) -> Dict[str, object]:
    """
    Runs Lazy-(T) CEGAR on a single octant of Theta(2,6,10) with a strict `cap_s` wall-clock cap.
    Builds a fresh encoder for this octant so added (T) clauses are isolated per octant.
    """
    t_start = time.monotonic()
    enc = K13R3Encoder(G)
    enc.encode_full_modular(
        include_T=False, include_K=True, include_disk2=True,
        include_d2_chord_leg=d2_cl, include_k13=use_k13, include_k13_chord_leg=k13_cl,
        include_r3_sink=True,
    )
    sym_info = analyze_and_build_sgn_symbreak(G, enc, group, lex_depth=10)
    for cl in sym_info["sym_clauses"]:
        enc.cnf.clauses.append(cl)
    split_vars = resolve_split_keys(enc, split_keys)
    for bit_i, v in enumerate(split_vars):
        is_pos = ((mask >> (len(split_vars) - 1 - bit_i)) & 1) == 0
        enc.cnf.clauses.append((v if is_pos else -v,))

    base_vars = enc.cnf.num_vars
    base_clauses = len(enc.cnf.clauses)
    added_tris: Set[Tuple[int, int, int, int]] = set()
    iters = 0
    total_solver_s = 0.0
    total_conflicts = 0
    verdict = "TIMEOUT"
    iter_log = []
    cnf_path = os.path.join(TMP_DIR, f"cegar_{G.name}_{cfg_name}_{cube_lbl}.cnf")

    while True:
        elapsed = time.monotonic() - t_start
        rem = cap_s - elapsed
        if rem <= 1.0:
            verdict = "TIMEOUT"
            break
        iters += 1
        enc.cnf.write_dimacs(cnf_path)
        res = run_cadical_1t(cnf_path, timeout_s=rem, need_model=True)
        total_solver_s += float(res["wall_s"])
        total_conflicts += int(res["conflicts"] or 0)
        if res["verdict"] == "UNSAT":
            verdict = "UNSAT"
            iter_log.append({"iter": iters, "verdict": "UNSAT", "wall_s": round(res["wall_s"], 3), "conflicts": res["conflicts"]})
            break
        if res["verdict"] != "SAT":
            verdict = "TIMEOUT"
            iter_log.append({"iter": iters, "verdict": res["verdict"], "wall_s": round(res["wall_s"], 3), "conflicts": res["conflicts"]})
            break

        full_assign = {v: res["assignment"].get(v, False) for v in range(1, enc.cnf.num_vars + 1)}
        viol = find_violated_triangles(G, enc, full_assign)
        if not viol:
            verdict = "GENUINE_SAT"
            iter_log.append({"iter": iters, "verdict": "GENUINE_SAT", "violated_T": 0, "wall_s": round(res["wall_s"], 3)})
            break
        new_tris = 0
        cl_before = len(enc.cnf.clauses)
        for tri in viol:
            if tri not in added_tris:
                enc._encode_triangle(*tri)
                added_tris.add(tri)
                new_tris += 1
        assert new_tris > 0, "Violated triangle already encoded!"
        cl_added = len(enc.cnf.clauses) - cl_before
        iter_log.append({
            "iter": iters,
            "verdict": "SPURIOUS_SAT",
            "violated_T": len(viol),
            "new_tris": new_tris,
            "clauses_added": cl_added,
            "wall_s": round(res["wall_s"], 3),
            "conflicts": res["conflicts"],
        })
        print(
            f"    [CEGAR {cube_lbl} iter {iters}] SPURIOUS_SAT in {res['wall_s']:.2f}s | "
            f"violated_(T)={len(viol)} (+{new_tris} tris, +{cl_added} cl) | total_tris={len(added_tris)}"
        )
        sys.stdout.flush()

    wall_total = time.monotonic() - t_start
    return {
        "cube": cube_lbl,
        "verdict": verdict,
        "iters": iters,
        "tris_added": len(added_tris),
        "added_T_vars": enc.cnf.num_vars - base_vars,
        "added_T_clauses": len(enc.cnf.clauses) - base_clauses,
        "solver_s": round(total_solver_s, 3),
        "wall_s": round(wall_total, 3),
        "conflicts": total_conflicts,
        "iter_log": iter_log,
    }


def benchmark_theta2610_rot(
    rot_kind: str,
    octant_timeout_s: float = 30.0,
    cegar_cap_s: float = 60.0,
    run_cegar: bool = True,
) -> Dict[str, object]:
    G = make_theta(2, 6, 10, rot_kind)
    grp = build_theta_distinct_sym_group(G, 2, 6, 10)
    print("\n==========================================================================")
    print(f"PHASE 2B: Benchmark on {G.name} (n={G.n}, m={G.m}, disj={G.disjoint_pair_count()}, {G.lps_info})")
    print("==========================================================================")

    configs = [
        ("i_baseline_D2chord", False, False, False),
        ("ii_D2_chord_leg", True, False, False),
        ("iii_D2chord_K13", False, True, True),
        ("iv_D2_chord_leg_K13", True, True, True),
    ]

    split_keys = None
    split_descs = None
    cfg_results: Dict[str, object] = {}

    for cfg_name, d2_cl, use_k13, k13_cl in configs:
        print(f"\n--- Config {cfg_name} (D2_cl={d2_cl}, K13={use_k13}, K13_cl={k13_cl}) ---")
        t0 = time.monotonic()
        enc = K13R3Encoder(G)
        enc.encode_full_modular(
            include_T=False, include_K=True, include_disk2=True,
            include_d2_chord_leg=d2_cl, include_k13=use_k13, include_k13_chord_leg=k13_cl,
            include_r3_sink=True,
        )
        sym_info = analyze_and_build_sgn_symbreak(G, enc, grp, lex_depth=10)
        build_s = time.monotonic() - t0
        all_clauses = enc.cnf.clauses + sym_info["sym_clauses"]
        total_vars = enc.cnf.num_vars
        total_clauses = len(all_clauses)

        print(
            f"  [CNF] vars={total_vars} (pat={enc.stats['pattern_vars']}, K={enc.stats['K_aux_vars']}, "
            f"D2={enc.stats['D2_aux_vars']}, K13={enc.stats['K13_aux_vars']}, "
            f"R3={enc.stats['R3_aux_vars']}, sym={sym_info['sym_aux_vars']}) | "
            f"clauses={total_clauses} (D2={enc.stats['D2_clauses']}, K13={enc.stats['K13_clauses']}, "
            f"R3={enc.stats['R3_clauses']}, sym={len(sym_info['sym_clauses'])}) | build={build_s:.2f}s"
        )

        if split_keys is None:
            split_keys, split_descs = select_baseline_split_vars(G, enc, all_clauses, total_vars, depth=3)
            print("  [Split vars (fixed across all 4 configs)]: " + ", ".join(split_descs))

        bcp = FastBCP2(total_vars, all_clauses)
        split_vars = resolve_split_keys(enc, split_keys)

        octants = []
        n_bcp_unsat = 0
        n_sat_unsat = 0
        n_spurious_sat = 0
        n_timeout = 0
        total_solve_s = 0.0

        for mask in range(8):
            lits = []
            bits = []
            for bit_i, v in enumerate(split_vars):
                is_pos = ((mask >> (2 - bit_i)) & 1) == 0
                lits.append(v if is_pos else -v)
                bits.append("+" if is_pos else "-")
            cube_lbl = "".join(bits)
            c_bcp, p_bcp = bcp.propagate(lits)
            if c_bcp:
                n_bcp_unsat += 1
                print(f"  Octant {cube_lbl}: BCP_UNSAT (props={p_bcp}) in 0.000s")
                octants.append({
                    "mask": mask,
                    "cube": cube_lbl,
                    "bcp_props": p_bcp,
                    "bcp_conf": True,
                    "verdict": "UNSAT",
                    "wall_s": 0.0,
                    "conflicts": 0,
                    "violated_T": None,
                })
                continue

            cnf_p = os.path.join(TMP_DIR, f"{G.name}_{cfg_name}_oct_{cube_lbl}.cnf")
            write_augmented_dimacs(total_vars, all_clauses, [(lit,) for lit in lits], cnf_p)
            res = run_cadical_1t(cnf_p, timeout_s=octant_timeout_s, need_model=True)
            total_solve_s += float(res["wall_s"])
            viol_T = None
            if res["verdict"] == "UNSAT":
                n_sat_unsat += 1
            elif res["verdict"] == "SAT":
                n_spurious_sat += 1
                full_assign = {v: res["assignment"].get(v, False) for v in range(1, total_vars + 1)}
                viol_T = len(find_violated_triangles(G, enc, full_assign))
            else:
                n_timeout += 1

            print(
                f"  Octant {cube_lbl}: BCP={p_bcp:6d} | {res['verdict']:7s} "
                f"wall={res['wall_s']:.3f}s conf={res['conflicts']} "
                + (f"| violated_(T)={viol_T}" if viol_T is not None else "")
            )
            sys.stdout.flush()
            octants.append({
                "mask": mask,
                "cube": cube_lbl,
                "bcp_props": p_bcp,
                "bcp_conf": False,
                "verdict": res["verdict"],
                "wall_s": round(float(res["wall_s"]), 4),
                "proc_s": res["proc_s"],
                "conflicts": res["conflicts"],
                "violated_T": viol_T,
            })

        cfg_results[cfg_name] = {
            "d2_chord_leg": d2_cl,
            "use_k13": use_k13,
            "k13_chord_leg": k13_cl,
            "vars": total_vars,
            "clauses": total_clauses,
            "stats": enc.stats,
            "sym_aux_vars": sym_info["sym_aux_vars"],
            "sym_clauses": len(sym_info["sym_clauses"]),
            "build_s": round(build_s, 3),
            "bcp_unsat": n_bcp_unsat,
            "solver_unsat": n_sat_unsat,
            "total_unsat": n_bcp_unsat + n_sat_unsat,
            "spurious_sat": n_spurious_sat,
            "timeouts": n_timeout,
            "total_solve_s": round(total_solve_s, 3),
            "octants": octants,
        }

    # Select best sound configuration: maximize total_unsat, then minimize spurious_sat, then minimize total_solve_s
    def rank_cfg(item):
        name, d = item
        return (d["total_unsat"], -d["spurious_sat"], -d["timeouts"], -d["total_solve_s"])

    best_cfg_name, best_cfg_data = max(cfg_results.items(), key=rank_cfg)
    print(f"\n>>> Best configuration on {G.name}: {best_cfg_name} "
          f"(UNSAT={best_cfg_data['total_unsat']}/8 [BCP={best_cfg_data['bcp_unsat']}], "
          f"spurious_SAT={best_cfg_data['spurious_sat']}, timeouts={best_cfg_data['timeouts']}, "
          f"solve_s={best_cfg_data['total_solve_s']:.2f}s)")

    cegar_results = []
    if run_cegar and (best_cfg_data["spurious_sat"] > 0 or best_cfg_data["timeouts"] > 0):
        print(f"\n--- Lazy-(T) CEGAR on {G.name} [{best_cfg_name}] (cap={cegar_cap_s}s/octant) ---")
        for oct_d in best_cfg_data["octants"]:
            if oct_d["verdict"] == "UNSAT":
                continue
            print(f"  Running CEGAR on octant {oct_d['cube']} (initial={oct_d['verdict']}, viol_T={oct_d['violated_T']})...")
            sys.stdout.flush()
            cres = run_cegar_on_octant(
                G=G,
                cfg_name=best_cfg_name,
                d2_cl=best_cfg_data["d2_chord_leg"],
                use_k13=best_cfg_data["use_k13"],
                k13_cl=best_cfg_data["k13_chord_leg"],
                group=grp,
                split_keys=split_keys,
                mask=oct_d["mask"],
                cube_lbl=oct_d["cube"],
                cap_s=cegar_cap_s,
            )
            print(
                f"  => Octant {cres['cube']}: {cres['verdict']} in {cres['wall_s']:.2f}s "
                f"(iters={cres['iters']}, tris={cres['tris_added']}, +T_cl={cres['added_T_clauses']}, conf={cres['conflicts']})"
            )
            cegar_results.append(cres)

    return {
        "graph": G.name,
        "lps_info": G.lps_info,
        "split_vars": split_descs,
        "configs": cfg_results,
        "best_config": best_cfg_name,
        "cegar": cegar_results,
    }


def main():
    parser = argparse.ArgumentParser(description="Theta(2,6,10) D2(chord+leg) & D_{K_{1,3}} probe")
    parser.add_argument("--skip-phase1", action="store_true")
    parser.add_argument("--phase1-only", action="store_true")
    parser.add_argument("--skip-rot0", action="store_true")
    parser.add_argument("--no-cegar", action="store_true")
    parser.add_argument("--cegar-only-cfg", type=str, default="", help="Run CEGAR only for a specific config name on rot1")
    parser.add_argument("--octant-timeout", type=float, default=20.0)
    parser.add_argument("--cegar-cap", type=float, default=60.0)
    args = parser.parse_args()

    os.makedirs(TMP_DIR, exist_ok=True)
    if os.path.exists(REPORT_PATH):
        with open(REPORT_PATH, "r", encoding="utf-8") as f:
            full_report: Dict[str, object] = json.load(f)
    else:
        full_report = {
            "cadical_bin": CADICAL_BIN,
            "cryptominisat5_installed": False,
            "omp_threads": 1,
        }

    def save_report():
        with open(REPORT_PATH, "w", encoding="utf-8") as f:
            json.dump(full_report, f, indent=2)

    if args.cegar_only_cfg:
        G = make_theta(2, 6, 10, "rot1")
        grp = build_theta_distinct_sym_group(G, 2, 6, 10)
        enc0 = K13R3Encoder(G)
        enc0.encode_full_modular(
            include_T=False, include_K=True, include_disk2=True,
            include_d2_chord_leg=False, include_k13=False, include_k13_chord_leg=False,
            include_r3_sink=True,
        )
        sym0 = analyze_and_build_sgn_symbreak(G, enc0, grp, lex_depth=10)
        split_keys, _ = select_baseline_split_vars(G, enc0, enc0.cnf.clauses + sym0["sym_clauses"], enc0.cnf.num_vars, depth=3)
        cfg_d = full_report["theta2610_rot1"]["configs"][args.cegar_only_cfg]
        print(f"--- Lazy-(T) CEGAR on Theta_2_6_10_rot1 [{args.cegar_only_cfg}] (cap={args.cegar_cap}s/octant) ---")
        cegar_results = []
        for oct_d in cfg_d["octants"]:
            if oct_d["verdict"] == "UNSAT":
                continue
            print(f"  Running CEGAR on octant {oct_d['cube']} (initial={oct_d['verdict']}, viol_T={oct_d['violated_T']})...")
            sys.stdout.flush()
            cres = run_cegar_on_octant(
                G=G, cfg_name=args.cegar_only_cfg,
                d2_cl=cfg_d["d2_chord_leg"], use_k13=cfg_d["use_k13"], k13_cl=cfg_d["k13_chord_leg"],
                group=grp, split_keys=split_keys, mask=oct_d["mask"], cube_lbl=oct_d["cube"],
                cap_s=args.cegar_cap,
            )
            print(
                f"  => Octant {cres['cube']}: {cres['verdict']} in {cres['wall_s']:.2f}s "
                f"(iters={cres['iters']}, tris={cres['tris_added']}, +T_cl={cres['added_T_clauses']})"
            )
            cegar_results.append(cres)
        full_report["theta2610_rot1"]["cegar_config"] = args.cegar_only_cfg
        full_report["theta2610_rot1"]["cegar"] = cegar_results
        save_report()
        print(f"\nUpdated JSON report at {REPORT_PATH}")
        return

    if not args.skip_phase1:
        full_report["phase1_calibration"] = run_phase1_calibration()
        save_report()
    if args.phase1_only:
        return

    full_report["theta2610_orbits"] = verify_theta2610_orbits()
    save_report()

    full_report["theta2610_rot1"] = benchmark_theta2610_rot(
        "rot1", octant_timeout_s=args.octant_timeout, cegar_cap_s=args.cegar_cap, run_cegar=(not args.no_cegar)
    )
    save_report()

    if not args.skip_rot0:
        full_report["theta2610_rot0"] = benchmark_theta2610_rot(
            "rot0", octant_timeout_s=min(10.0, args.octant_timeout), cegar_cap_s=args.cegar_cap, run_cegar=False
        )
        save_report()

    print(f"\nSaved clean JSON report to {REPORT_PATH}")


if __name__ == "__main__":
    main()
