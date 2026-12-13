#!/usr/bin/env python3
"""
Round 2 Mathematical Reflection Probe:
  1. 100% sound 2-edge adjacent path cut D_{e1 U e2} = S^2 \ (e1 U e2) encoder
     (chord-chord signed compatibility + chord-leg non-entanglement / side consistency),
     calibrated on C5 (2 models), C6 (16 models), C4 (UNSAT), Theta(3,3,3) (UNSAT),
     and probed on DB(6,6,6) rot0 + SymBreak order 16 (10s cap, OMP_NUM_THREADS=1).
  2. Lazy-(T) CEGAR comparison on Theta(3,3,3) vs eager (T)+(K) and (K)+D_{e1 U e2}.
  3. Exact Reidemeister III / Higher Bruhat Order B(m,2) audit on all 16 models of C6
     and on C7 (m=7) to characterize the exact empty-triangle soundness condition.

Creates temporary files only in /tmp/tk_proto/. Does NOT modify any existing file.
"""

import os
import sys
import time
from collections import deque
from typing import Dict, List, Optional, Sequence, Set, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from tk_db666_proto import (  # noqa: E402
    CADICAL_BIN,
    TMP_DIR,
    CNFBuilder,
    Graph,
    TKEncoder,
    gf2_system_consistent,
    make_cycle,
    make_dumbbell,
    make_theta,
    run_cadical,
    verify_model_directly,
)
from tk_db666_sym import (  # noqa: E402
    act_on_lit,
    analyze_db666_symmetry,
    build_sound_symbreak_clauses,
    build_sym_element,
    compose_sym,
)


# ---------------------------------------------------------------------------
# Helpers: 2-edge adjacent paths & direct D_{e1 U e2} verification
# ---------------------------------------------------------------------------

def get_adjacent_edge_pairs(G: Graph) -> List[Tuple[int, int, int, int, int]]:
    """
    Returns all unordered adjacent edge pairs as (u, e1, e2, v1, v2) with e1 < e2,
    where u is the common vertex, v1 is the other endpoint of e1, v2 of e2.
    """
    pairs = []
    for u in range(G.n):
        inc = G.incident[u]
        for i in range(len(inc)):
            e1 = inc[i]
            v1 = G.edges[e1][1] if G.edges[e1][0] == u else G.edges[e1][0]
            for j in range(i + 1, len(inc)):
                e2 = inc[j]
                v2 = G.edges[e2][1] if G.edges[e2][0] == u else G.edges[e2][0]
                assert v1 != v2
                pairs.append((u, e1, e2, v1, v2))
    return pairs


def split_corner_u(G: Graph, u: int, e1: int, e2: int) -> Tuple[List[int], List[int]]:
    """
    Splits edges incident to u (other than e1, e2) into:
      top_u: CW (reverse of CCW rot(u)) from e1 to e2 (Stretch 1)
      bot_u: CW (reverse of CCW rot(u)) from e2 to e1 (Stretch 5)
    """
    rot = G.rotations[u]
    k = len(rot)
    idx1 = rot.index(e1)
    top_u = []
    step = 1
    while True:
        e = rot[(idx1 - step) % k]
        if e == e2:
            break
        top_u.append(e)
        step += 1
    idx2 = rot.index(e2)
    bot_u = []
    step = 1
    while True:
        e = rot[(idx2 - step) % k]
        if e == e1:
            break
        bot_u.append(e)
        step += 1
    assert len(top_u) + len(bot_u) == k - 2
    return top_u, bot_u


def corner_list_cw(G: Graph, v: int, e_ref: int) -> List[int]:
    """All edges incident to v other than e_ref, in CW order (reverse of rot(v)) starting before e_ref."""
    rot = G.rotations[v]
    k = len(rot)
    idx = rot.index(e_ref)
    return [rot[(idx - step) % k] for step in range(1, k)]


def extract_pattern(G: Graph, enc: TKEncoder, assignment: Dict[int, bool]):
    """Extracts sgn[(e,f)] in {+1,-1} and rank[e][f] in 0..|I(e)|-1."""
    sgn: Dict[Tuple[int, int], int] = {}
    for (e, f), var in enc.sgn_var.items():
        val = 1 if assignment[var] else -1
        sgn[(e, f)] = val
        sgn[(f, e)] = -val
    rank: List[Dict[int, int]] = [{} for _ in range(G.m)]
    for e in range(G.m):
        ind = G.indep[e]
        lt = {}
        for i in range(len(ind)):
            f = ind[i]
            for j in range(i + 1, len(ind)):
                g = ind[j]
                v = assignment[enc.ord_var[(e, f, g)]]
                lt[(f, g)] = v
                lt[(g, f)] = not v
        for f in ind:
            rank[e][f] = sum(1 for g in ind if g != f and lt[(g, f)])
    return sgn, rank


def verify_disk2_directly(G: Graph, enc: TKEncoder, assignment: Dict[int, bool]) -> Tuple[bool, str]:
    """
    Independent direct verifier of D_{e1 U e2} for every adjacent edge pair (e1, e2):
    Constructs the explicit cyclic boundary dD_{e1 U e2} (8 stretches) and checks:
      1. Chord-Chord signed crossing equality (and non-interleaving for adjacent edges).
      2. Chord-Leg side consistency (each interior vertex z has a consistent side(z, C_f)
         across all its incident legs, including legs of f itself and edges adjacent to f).
    """
    sgn, rank = extract_pattern(G, enc, assignment)
    for u, e1, e2, v1, v2 in get_adjacent_edge_pairs(G):
        sig1 = 1 if G.edges[e1] == (v1, u) else -1
        sig2 = 1 if G.edges[e2] == (u, v2) else -1

        # Build explicit cyclic boundary points:
        # Bank points on e1: ("e1", f, side) where side in ("tail", "head")
        # Bank points on e2: ("e2", f, side) where side in ("tail", "head")
        # Corner points: ("u", f), ("v1", f), ("v2", f)
        def bank_ends(e_idx, sig, tag):
            ind = sorted(G.indep[e_idx], key=lambda f: sig * rank[e_idx][f])
            top, bot = [], []
            for f in ind:
                s_fe = sig * sgn[(f, e_idx)]
                if s_fe == 1:
                    top.append((tag, f, "tail"))
                    bot.append((tag, f, "head"))
                else:
                    top.append((tag, f, "head"))
                    bot.append((tag, f, "tail"))
            bot.reverse()
            return top, bot

        s0, s6 = bank_ends(e1, sig1, "e1")
        s2, s4 = bank_ends(e2, sig2, "e2")
        top_u, bot_u = split_corner_u(G, u, e1, e2)
        s1 = [("u", f) for f in top_u]
        s5 = [("u", f) for f in bot_u]
        s3 = [("v2", f) for f in corner_list_cw(G, v2, e2)]
        s7 = [("v1", f) for f in corner_list_cw(G, v1, e1)]

        cyc = s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7
        pos = {pt: i for i, pt in enumerate(cyc)}
        assert len(pos) == len(cyc)

        def in_arc(X, A, B):
            px, pa, pb = pos[X], pos[A], pos[B]
            if pa < pb:
                return pa < px < pb
            return px > pa or px < pb

        # Build all chords: f -> (X1, X2, delta, meets_fn)
        chords = {}
        for f in range(G.m):
            if f == e1 or f == e2:
                continue
            tf, hf = G.edges[f]
            if u in (tf, hf):
                continue
            if {tf, hf} == {v1, v2}:
                delta = 1 if tf == v1 else -1
                chords[f] = (("v1", f), ("v2", f), delta, lambda g, _f=f: True)
            elif v1 in (tf, hf):
                if tf == v1:
                    chords[f] = (
                        ("v1", f),
                        ("e2", f, "tail"),
                        1,
                        lambda g, _f=f, _e2=e2: rank[_f][g] < rank[_f][_e2],
                    )
                else:
                    chords[f] = (
                        ("v1", f),
                        ("e2", f, "head"),
                        -1,
                        lambda g, _f=f, _e2=e2: rank[_f][_e2] < rank[_f][g],
                    )
            elif v2 in (tf, hf):
                if hf == v2:
                    chords[f] = (
                        ("e1", f, "head"),
                        ("v2", f),
                        1,
                        lambda g, _f=f, _e1=e1: rank[_f][_e1] < rank[_f][g],
                    )
                else:
                    chords[f] = (
                        ("e1", f, "tail"),
                        ("v2", f),
                        -1,
                        lambda g, _f=f, _e1=e1: rank[_f][g] < rank[_f][_e1],
                    )
            else:
                # Independent of both e1 and e2
                if rank[f][e1] < rank[f][e2]:
                    chords[f] = (
                        ("e1", f, "head"),
                        ("e2", f, "tail"),
                        1,
                        lambda g, _f=f, _e1=e1, _e2=e2: rank[_f][_e1] < rank[_f][g] < rank[_f][_e2],
                    )
                else:
                    chords[f] = (
                        ("e1", f, "tail"),
                        ("e2", f, "head"),
                        -1,
                        lambda g, _f=f, _e1=e1, _e2=e2: rank[_f][_e2] < rank[_f][g] < rank[_f][_e1],
                    )

        # 1. Check Chord-Chord
        chord_edges = sorted(chords.keys())
        for i in range(len(chord_edges)):
            f = chord_edges[i]
            X1f, X2f, df, mf = chords[f]
            for j in range(i + 1, len(chord_edges)):
                g = chord_edges[j]
                X1g, X2g, dg, mg = chords[g]
                rhs = int(in_arc(X1g, X1f, X2f)) - int(in_arc(X2g, X1f, X2f))
                if not G.is_indep[f][g]:
                    lhs = 0
                else:
                    cross = mf(g) and mg(f)
                    lhs = (df * dg * sgn[(f, g)]) if cross else 0
                if lhs != rhs:
                    return False, (
                        f"D_({e1},{e2}) Chord-Chord failed on ({f},{g}): lhs={lhs} != rhs={rhs}"
                    )

        # 2. Check Chord-Leg side consistency for every chord f and interior vertex z
        for f, (X1f, X2f, df, mf) in chords.items():
            for z in range(G.n):
                if z in (v1, u, v2):
                    continue
                side_vals = set()
                for g in G.incident[z]:
                    tg, hg = G.edges[g]
                    eps_z = 1 if hg == z else -1  # leg oriented Q -> z
                    if u in (tg, hg):
                        Q = ("u", g)
                        meets_leg = True
                    elif v1 in (tg, hg):
                        Q = ("e2", g, "head" if z == hg else "tail")
                        meets_leg = (rank[g][e2] < rank[g][f]) if (G.is_indep[f][g] and z == hg) else (
                            (rank[g][f] < rank[g][e2]) if G.is_indep[f][g] else False
                        )
                    elif v2 in (tg, hg):
                        Q = ("e1", g, "head" if z == hg else "tail")
                        meets_leg = (rank[g][e1] < rank[g][f]) if (G.is_indep[f][g] and z == hg) else (
                            (rank[g][f] < rank[g][e1]) if G.is_indep[f][g] else False
                        )
                    else:
                        if z == tg:
                            if rank[g][e1] < rank[g][e2]:
                                Q = ("e1", g, "tail")
                                meets_leg = G.is_indep[f][g] and (rank[g][f] < rank[g][e1])
                            else:
                                Q = ("e2", g, "tail")
                                meets_leg = G.is_indep[f][g] and (rank[g][f] < rank[g][e2])
                        else:
                            if rank[g][e1] < rank[g][e2]:
                                Q = ("e2", g, "head")
                                meets_leg = G.is_indep[f][g] and (rank[g][e2] < rank[g][f])
                            else:
                                Q = ("e1", g, "head")
                                meets_leg = G.is_indep[f][g] and (rank[g][e1] < rank[g][f])

                    q_in = int(in_arc(Q, X1f, X2f))
                    if G.is_indep[f][g] and mf(g) and meets_leg:
                        cross_val = df * eps_z * sgn[(f, g)]
                    else:
                        cross_val = 0
                    # q_in - side_z == cross_val => side_z == q_in - cross_val
                    side_z = q_in - cross_val
                    if side_z not in (0, 1):
                        return False, (
                            f"D_({e1},{e2}) Chord-Leg sign impossible for C_{f}, z={z}, g={g}: "
                            f"q_in={q_in}, cross_val={cross_val}"
                        )
                    side_vals.add(side_z)
                if len(side_vals) > 1:
                    return False, (
                        f"D_({e1},{e2}) Chord-Leg inconsistent side for C_{f}, z={z}: {side_vals}"
                    )

    return True, "OK (all D_{e1 U e2} Chord-Chord & Chord-Leg verified directly)"


# ---------------------------------------------------------------------------
# CNF Encoder for (K) + D_{e1 U e2} (subclassing TKEncoder)
# ---------------------------------------------------------------------------

class HybridTKEncoder(TKEncoder):
    """
    Modular encoder inheriting exact pattern vars, linear orders, (T), and (K)
    from TKEncoder, plus 100% sound 2-edge disk cuts D_{e1 U e2}.
    """

    def encode_modular(
        self,
        include_T: bool = False,
        include_K: bool = True,
        include_disk2: bool = False,
        include_chord_leg: bool = True,
    ) -> CNFBuilder:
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
            self._encode_all_disk2(include_chord_leg=include_chord_leg)
        c_D2 = len(self.cnf.clauses) - c_ord - c_T - c_K
        v_D2 = self.cnf.num_vars - v_ord - v_T - v_K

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
            "total_vars": self.cnf.num_vars,
            "total_clauses": len(self.cnf.clauses),
        }
        return self.cnf

    def _encode_all_disk2(self, include_chord_leg: bool = True) -> None:
        for u, e1, e2, v1, v2 in get_adjacent_edge_pairs(self.G):
            self._encode_disk2_cut(u, e1, e2, v1, v2, include_chord_leg=include_chord_leg)

    def _xnor_lits(self, items: List[object]) -> object:
        """
        Product of +/-1 values represented as bools/literals (True = +1, False = -1).
        """
        sign = 1
        lits: List[int] = []
        for it in items:
            if isinstance(it, bool):
                if not it:
                    sign = -sign
            else:
                lits.append(it)
        if not lits:
            return sign == 1
        cur = lits[0]
        for nxt in lits[1:]:
            # XNOR(cur, nxt) = -XOR(cur, nxt)
            cur = -self.cnf.add_xor2(cur, nxt)
        return cur if sign == 1 else -cur

    def _encode_disk2_cut(
        self, u: int, e1: int, e2: int, v1: int, v2: int, include_chord_leg: bool = True
    ) -> None:
        G = self.G
        sig1 = 1 if G.edges[e1] == (v1, u) else -1
        sig2 = 1 if G.edges[e2] == (u, v2) else -1

        top_u, bot_u = split_corner_u(G, u, e1, e2)
        top_u_set = set(top_u)
        cv1 = {e: i for i, e in enumerate(corner_list_cw(G, v1, e1))}
        cv2 = {e: i for i, e in enumerate(corner_list_cw(G, v2, e2))}

        def ord_along(e_idx: int, sig: int, f: int, g: int) -> int:
            return self.ord_lit(e_idx, f, g) if sig == 1 else self.ord_lit(e_idx, g, f)

        def sgn_along(f: int, e_idx: int, sig: int) -> int:
            return self.sgn_lit(f, e_idx) if sig == 1 else -self.sgn_lit(f, e_idx)

        # Precompute chord info for every edge f not incident to u (and != e1, e2):
        # Each chord has:
        #   x1_kind: "v1" or "e1"; t1: None (if v1) or int lit (True iff Stretch 0)
        #   x2_kind: "v2" or "e2"; t2: None (if v2) or int lit (True iff Stretch 2)
        #   delta: bool or int lit (True iff X1->X2 agrees with f)
        #   meets_cache: dict g -> bool or int lit (True iff f cap g lies on C_f)
        chords: Dict[int, Dict[str, object]] = {}
        for f in range(G.m):
            if f == e1 or f == e2:
                continue
            tf, hf = G.edges[f]
            if u in (tf, hf):
                continue
            if {tf, hf} == {v1, v2}:
                chords[f] = {
                    "x1_kind": "v1",
                    "t1": None,
                    "x2_kind": "v2",
                    "t2": None,
                    "delta": (tf == v1),
                    "mode": "v1v2",
                }
            elif v1 in (tf, hf):
                s2 = sgn_along(f, e2, sig2)
                if tf == v1:
                    chords[f] = {
                        "x1_kind": "v1",
                        "t1": None,
                        "x2_kind": "e2",
                        "t2": s2,
                        "delta": True,
                        "mode": "v1_tail",
                    }
                else:
                    chords[f] = {
                        "x1_kind": "v1",
                        "t1": None,
                        "x2_kind": "e2",
                        "t2": -s2,
                        "delta": False,
                        "mode": "v1_head",
                    }
            elif v2 in (tf, hf):
                s1 = sgn_along(f, e1, sig1)
                if hf == v2:
                    chords[f] = {
                        "x1_kind": "e1",
                        "t1": -s1,
                        "x2_kind": "v2",
                        "t2": None,
                        "delta": True,
                        "mode": "v2_head",
                    }
                else:
                    chords[f] = {
                        "x1_kind": "e1",
                        "t1": s1,
                        "x2_kind": "v2",
                        "t2": None,
                        "delta": False,
                        "mode": "v2_tail",
                    }
            else:
                o_f = self.ord_lit(f, e1, e2)
                s1 = sgn_along(f, e1, sig1)
                s2 = sgn_along(f, e2, sig2)
                t1 = self.cnf.add_xor2(o_f, s1)
                t2 = -self.cnf.add_xor2(o_f, s2)
                chords[f] = {
                    "x1_kind": "e1",
                    "t1": t1,
                    "x2_kind": "e2",
                    "t2": t2,
                    "delta": o_f,
                    "mode": "mid",
                }

        meets_chord_cache: Dict[Tuple[int, int], object] = {}

        def meets_chord(g: int, f: int):
            """Bool or int lit: True iff f cap g lies on chord C_f (requires g in I(f))."""
            key = (g, f)
            if key in meets_chord_cache:
                return meets_chord_cache[key]
            mode = chords[f]["mode"]
            if mode == "v1v2":
                res = True
            elif mode == "v1_tail":
                res = self.ord_lit(f, g, e2)
            elif mode == "v1_head":
                res = self.ord_lit(f, e2, g)
            elif mode == "v2_head":
                res = self.ord_lit(f, e1, g)
            elif mode == "v2_tail":
                res = self.ord_lit(f, g, e1)
            else:  # mid
                res = self.cnf.add_xor2(self.ord_lit(f, e1, g), self.ord_lit(f, e2, g))
            meets_chord_cache[key] = res
            return res

        # Caches for in_arc_e1(g, t_q, f) and in_arc_e2(g, t_q, f)
        e1_cache: Dict[Tuple[int, int, int, int], int] = {}
        e2_cache: Dict[Tuple[int, int, int, int], int] = {}

        def in_arc_e1_pt(g: int, q_kind: str, t_q: Optional[int], f: int):
            """Returns bool or int lit for Q (on Stretch 0/6/7) in (X1_f, X2_f)."""
            cf = chords[f]
            fk = cf["x1_kind"]
            t1_f = cf["t1"]
            if fk == "v1":
                if q_kind == "v1":
                    return cv1[f] < cv1[g]
                # Q on e1 (Stretch 0 or 6): in (7, 2/3/4) iff Q on Stretch 0
                assert t_q is not None
                return t_q
            else:
                assert t1_f is not None
                if q_kind == "v1":
                    return -t1_f
                assert t_q is not None
                if g == f:
                    return -t1_f
                key = (f, t1_f, g, t_q)
                if key in e1_cache:
                    return e1_cache[key]
                O1 = ord_along(e1, sig1, f, g)
                z = self.cnf.new_var()
                self.cnf.add_clause(-t1_f, t_q, -z)
                self.cnf.add_clause(t1_f, -t_q, z)
                self.cnf.add_clause(-t1_f, -t_q, -O1, z)
                self.cnf.add_clause(-t1_f, -t_q, O1, -z)
                self.cnf.add_clause(t1_f, t_q, O1, z)
                self.cnf.add_clause(t1_f, t_q, -O1, -z)
                e1_cache[key] = z
                return z

        def in_arc_e2_pt(g: int, q_kind: str, t_q: Optional[int], f: int):
            """Returns bool or int lit for Q (on Stretch 2/3/4) in (X1_f, X2_f) == prec(Q, X2_f)."""
            cf = chords[f]
            fk = cf["x2_kind"]
            t2_f = cf["t2"]
            if fk == "v2":
                if q_kind == "v2":
                    return cv2[g] < cv2[f]
                assert t_q is not None
                return t_q
            else:
                assert t2_f is not None
                if q_kind == "v2":
                    return -t2_f
                assert t_q is not None
                if g == f:
                    return -t2_f
                key = (f, t2_f, g, t_q)
                if key in e2_cache:
                    return e2_cache[key]
                O2 = ord_along(e2, sig2, g, f)
                z = self.cnf.new_var()
                self.cnf.add_clause(-t_q, t2_f, z)
                self.cnf.add_clause(t_q, -t2_f, -z)
                self.cnf.add_clause(-t_q, -t2_f, -O2, z)
                self.cnf.add_clause(-t_q, -t2_f, O2, -z)
                self.cnf.add_clause(t_q, t2_f, O2, z)
                self.cnf.add_clause(t_q, t2_f, -O2, -z)
                e2_cache[key] = z
                return z

        # 1. Chord-Chord signed crossing constraints
        chord_edges = sorted(chords.keys())
        for i in range(len(chord_edges)):
            f = chord_edges[i]
            cf = chords[f]
            for j in range(i + 1, len(chord_edges)):
                g = chord_edges[j]
                cg = chords[g]
                b1 = in_arc_e1_pt(g, cg["x1_kind"], cg["t1"], f)
                b2 = in_arc_e2_pt(g, cg["x2_kind"], cg["t2"], f)
                if not G.is_indep[f][g]:
                    self._encode_signed_sum_eq_diff([], b1, b2)
                else:
                    m1 = meets_chord(g, f)
                    m2 = meets_chord(f, g)
                    if m1 is True and m2 is True:
                        act = True
                    elif m1 is True:
                        act = m2
                    elif m2 is True:
                        act = m1
                    else:
                        act = self.cnf.add_and(m1, m2)
                    pos = self._xnor_lits([cf["delta"], cg["delta"], self.sgn_lit(f, g)])
                    assert not isinstance(pos, bool)
                    self._encode_signed_sum_eq_diff([(act, pos)], b1, b2)

        if not include_chord_leg:
            return

        # 2. Chord-Leg side consistency for every chord f and interior vertex z
        # For each (f, z), allocate side_z in {0, 1}, and for each edge g incident to z,
        # enforce: in_arc(Q, X1_f, X2_f) - side_z == 1[L(g,z) crosses C_f] * delta_f * eps_z * sgn(f,g)
        def emit_chord_leg_eq(guard: List[int], q_in, side_z: int, act, pos):
            """
            Under guard (all literals in guard FALSE => active):
              q_in - side_z == act * (2*pos - 1)
            """
            if act is False:
                # q_in == side_z
                self._encode_rhs_eq_val(guard, 0, q_in, side_z)
                return
            for v in (-1, 0, 1):
                g_lits = self._term_guard_lits(act, pos, v)
                if g_lits is not None:
                    self._encode_rhs_eq_val(guard + g_lits, v, q_in, side_z)

        for f in chord_edges:
            cf = chords[f]
            for z in range(G.n):
                if z in (v1, u, v2):
                    continue
                side_z = self.cnf.new_var()
                for g in G.incident[z]:
                    tg, hg = G.edges[g]
                    eps_z = (hg == z)  # True (+1) iff g directed towards z
                    indep_fg = G.is_indep[f][g]
                    if indep_fg:
                        pos_fg = self._xnor_lits([cf["delta"], eps_z, self.sgn_lit(f, g)])
                        mf_g = meets_chord(g, f)
                    else:
                        pos_fg = None
                        mf_g = False

                    def combine_act(m_leg):
                        if not indep_fg or m_leg is False or mf_g is False:
                            return False
                        if mf_g is True and m_leg is True:
                            return True
                        if mf_g is True:
                            return m_leg
                        if m_leg is True:
                            return mf_g
                        return self.cnf.add_and(mf_g, m_leg)

                    if u in (tg, hg):
                        q_in = g in top_u_set
                        act = combine_act(True)
                        emit_chord_leg_eq([], q_in, side_z, act, pos_fg)
                    elif v1 in (tg, hg):
                        s2_g = sgn_along(g, e2, sig2)
                        t_q = -s2_g if (z == hg) else s2_g
                        q_in = in_arc_e2_pt(g, "e2", t_q, f)
                        m_leg = (
                            (self.ord_lit(g, e2, f) if (z == hg) else self.ord_lit(g, f, e2))
                            if indep_fg
                            else False
                        )
                        act = combine_act(m_leg)
                        emit_chord_leg_eq([], q_in, side_z, act, pos_fg)
                    elif v2 in (tg, hg):
                        s1_g = sgn_along(g, e1, sig1)
                        t_q = -s1_g if (z == hg) else s1_g
                        q_in = in_arc_e1_pt(g, "e1", t_q, f)
                        m_leg = (
                            (self.ord_lit(g, e1, f) if (z == hg) else self.ord_lit(g, f, e1))
                            if indep_fg
                            else False
                        )
                        act = combine_act(m_leg)
                        emit_chord_leg_eq([], q_in, side_z, act, pos_fg)
                    else:
                        # g independent of both e1 and e2: branch on o_g = [e1 <_g e2]
                        o_g = self.ord_lit(g, e1, e2)
                        s1_g = sgn_along(g, e1, sig1)
                        s2_g = sgn_along(g, e2, sig2)
                        if z == tg:
                            # Case o_g == True (guard [-o_g]): hits e1 (tail side, t_q = s1_g)
                            q_in_1 = in_arc_e1_pt(g, "e1", s1_g, f)
                            m_leg_1 = self.ord_lit(g, f, e1) if indep_fg else False
                            emit_chord_leg_eq([-o_g], q_in_1, side_z, combine_act(m_leg_1), pos_fg)
                            # Case o_g == False (guard [o_g]): hits e2 (tail side, t_q = s2_g)
                            q_in_2 = in_arc_e2_pt(g, "e2", s2_g, f)
                            m_leg_2 = self.ord_lit(g, f, e2) if indep_fg else False
                            emit_chord_leg_eq([o_g], q_in_2, side_z, combine_act(m_leg_2), pos_fg)
                        else:
                            # z == hg
                            # Case o_g == True (guard [-o_g]): hits e2 (head side, t_q = -s2_g)
                            q_in_1 = in_arc_e2_pt(g, "e2", -s2_g, f)
                            m_leg_1 = self.ord_lit(g, e2, f) if indep_fg else False
                            emit_chord_leg_eq([-o_g], q_in_1, side_z, combine_act(m_leg_1), pos_fg)
                            # Case o_g == False (guard [o_g]): hits e1 (head side, t_q = -s1_g)
                            q_in_2 = in_arc_e1_pt(g, "e1", -s1_g, f)
                            m_leg_2 = self.ord_lit(g, e1, f) if indep_fg else False
                            emit_chord_leg_eq([o_g], q_in_2, side_z, combine_act(m_leg_2), pos_fg)


# ---------------------------------------------------------------------------
# All-SAT Enumeration on Small Graphs (C5, C6) & Lazy-(T) CEGAR
# ---------------------------------------------------------------------------

def enumerate_all_models(
    G: Graph,
    enc: HybridTKEncoder,
    tag: str,
    max_models: int = 100,
    timeout_s: int = 10,
) -> List[Dict[int, bool]]:
    """Enumerates all distinct pattern assignments (over sgn_var + ord_var)."""
    os.makedirs(TMP_DIR, exist_ok=True)
    pat_vars = sorted(list(enc.sgn_var.values()) + list(enc.ord_var.values()))
    models: List[Dict[int, bool]] = []
    cnf_path = os.path.join(TMP_DIR, f"enum_{tag}.cnf")
    while len(models) < max_models:
        enc.cnf.write_dimacs(cnf_path)
        res = run_cadical(cnf_path, timeout_s=timeout_s, need_model=True)
        if res["verdict"] == "UNSAT":
            break
        assert res["verdict"] == "SAT", f"Unexpected verdict {res['verdict']} on {tag}"
        assign = res["assignment"]
        pat = {v: assign[v] for v in pat_vars}
        models.append(pat)
        # Block this pattern assignment
        block = tuple(-v if pat[v] else v for v in pat_vars)
        enc.cnf.add_clause(*block)
    return models


def find_violated_triangles(
    G: Graph, enc: TKEncoder, assignment: Dict[int, bool]
) -> List[Tuple[int, int, int, int]]:
    """Checks all triangles (u; e1, e2; r) via F_2 Gaussian elimination and returns violated ones."""
    _, rank = extract_pattern(G, enc, assignment)
    violated = []
    for u in range(G.n):
        inc = G.incident[u]
        for i in range(len(inc)):
            e1 = inc[i]
            for j in range(i + 1, len(inc)):
                e2 = inc[j]
                for r in G.indep[e1]:
                    if not G.is_indep[e2][r]:
                        continue
                    tri_set = {e1, e2, r}
                    vid = {}
                    nxt = 0
                    for z in range(G.n):
                        if z != u:
                            vid[("v", z)] = nxt
                            nxt += 1
                    for e in range(G.m):
                        if e in tri_set:
                            continue
                        for f in G.indep[e]:
                            if f > e and f not in tri_set:
                                vid[("x", e, f)] = nxt
                                nxt += 1

                    def meets_tau(e, s):
                        if s == r:
                            a, b, c = rank[r][e1], rank[r][e2], rank[r][e]
                            return (a < c < b) or (b < c < a)
                        if G.edges[s][0] == u:
                            return rank[s][e] < rank[s][r]
                        return rank[s][r] < rank[s][e]

                    eqs = []
                    for e in range(G.m):
                        if e in tri_set:
                            continue
                        te, he = G.edges[e]
                        pts = []
                        if te != u:
                            pts.append((-1, vid[("v", te)]))
                        for f in G.indep[e]:
                            if f not in tri_set:
                                key = ("x", e, f) if e < f else ("x", f, e)
                                pts.append((rank[e][f], vid[key]))
                        if he != u:
                            pts.append((len(G.indep[e]), vid[("v", he)]))
                        pts.sort()
                        meeting_positions = [
                            rank[e][s]
                            for s in (e1, e2, r)
                            if G.is_indep[e][s] and meets_tau(e, s)
                        ]
                        for idx_p in range(len(pts) - 1):
                            pos1, v1_id = pts[idx_p]
                            pos2, v2_id = pts[idx_p + 1]
                            cnt = sum(1 for mp in meeting_positions if pos1 < mp < pos2)
                            eqs.append(([v1_id, v2_id], cnt % 2))
                    if not gf2_system_consistent(nxt, eqs):
                        violated.append((u, e1, e2, r))
    return violated


def run_lazy_T_cegar(G: Graph, tag: str, timeout_s: int = 10, max_iters: int = 30):
    """
    Runs (K) + Lazy-(T) CEGAR: starts with linear orders + (K), and at each SAT model
    instantiates _encode_triangle ONLY for violated triangles tau.
    """
    os.makedirs(TMP_DIR, exist_ok=True)
    t_start = time.monotonic()
    enc = HybridTKEncoder(G)
    enc.encode_modular(include_T=False, include_K=True, include_disk2=False)
    added_tris: Set[Tuple[int, int, int, int]] = set()
    iters = 0
    total_solver_s = 0.0
    total_conflicts = 0
    cnf_path = os.path.join(TMP_DIR, f"lazyT_{tag}.cnf")
    verdict = "UNKNOWN"

    while iters < max_iters:
        iters += 1
        enc.cnf.write_dimacs(cnf_path)
        res = run_cadical(cnf_path, timeout_s=timeout_s, need_model=True)
        total_solver_s += float(res["wall_s"])
        total_conflicts += int(res["conflicts"] or 0)
        if res["verdict"] != "SAT":
            verdict = str(res["verdict"])
            break
        viol = find_violated_triangles(G, enc, res["assignment"])
        if not viol:
            verdict = "SAT"
            break
        new_added = 0
        for tri in viol:
            if tri not in added_tris:
                enc._encode_triangle(*tri)
                added_tris.add(tri)
                new_added += 1
        assert new_added > 0, "Violated triangle already encoded!"

    wall_total = time.monotonic() - t_start
    return {
        "verdict": verdict,
        "iters": iters,
        "tris_instantiated": len(added_tris),
        "final_vars": enc.cnf.num_vars,
        "final_clauses": len(enc.cnf.clauses),
        "solver_s": total_solver_s,
        "wall_s": wall_total,
        "conflicts": total_conflicts,
    }


# ---------------------------------------------------------------------------
# Part 2: Exact R-III / Higher Bruhat Order B(m,2) Audit
# ---------------------------------------------------------------------------

def solve_triangle_regions_f2(G: Graph, rank: List[Dict[int, int]], e1: int, e2: int, e3: int):
    """
    For 3 mutually independent edges {e1, e2, e3}, solves the F_2 2-coloring of
    all vertices V(G) and crossings X(G) \ {e1,e2,e3} induced by the simple closed curve
    Delta(e1, e2, e3) formed by the segments between the 3 crossings.
    Returns (consistent, region_of_vertex, side_crossings_count).
    """
    tri_edges = (e1, e2, e3)
    tri_set = {e1, e2, e3}

    def meets_side(e: int, s: int) -> bool:
        others = [x for x in tri_edges if x != s]
        a, b = rank[s][others[0]], rank[s][others[1]]
        c = rank[s][e]
        return (a < c < b) or (b < c < a)

    # Count other edges crossing each side of Delta
    side_crossings = {s: [] for s in tri_edges}
    for s in tri_edges:
        for e in G.indep[s]:
            if e not in tri_set and meets_side(e, s):
                side_crossings[s].append(e)

    # Build graph of (vertices + non-tri crossings) connected by parity-labeled edges
    # along every edge e not in tri_set, PLUS the 6 outer rays of e1, e2, e3!
    # Wait: the 6 endpoints of e1, e2, e3 are also connected to the corners of Delta,
    # and we only need parity along every edge e not in tri_set (if G - {e1,e2,e3} is connected,
    # or using crossings of e1, e2, e3 with other edges!).
    # Better: assign color 0 or 1 to every vertex z in V(G) and every crossing (e, f) with {e,f} disjoint from tri_set.
    # For each edge e not in tri_set, consecutive points along e change color iff an odd number of
    # Delta-side crossings lie between them.
    adj: Dict[object, List[Tuple[object, int]]] = {}

    def add_edge(a, b, w):
        adj.setdefault(a, []).append((b, w))
        adj.setdefault(b, []).append((a, w))

    for e in range(G.m):
        if e in tri_set:
            continue
        te, he = G.edges[e]
        pts = [(-1, ("v", te))]
        for f in G.indep[e]:
            if f not in tri_set:
                key = ("x", e, f) if e < f else ("x", f, e)
                pts.append((rank[e][f], key))
        pts.append((len(G.indep[e]), ("v", he)))
        pts.sort()
        mps = [rank[e][s] for s in tri_edges if G.is_indep[e][s] and meets_side(e, s)]
        for i in range(len(pts) - 1):
            p1, n1 = pts[i]
            p2, n2 = pts[i + 1]
            cnt = sum(1 for mp in mps if p1 < mp < p2)
            add_edge(n1, n2, cnt % 2)

    # Also along each side edge s in tri_edges, the outer rays (outside the segment [a, b])
    # connect t(s) and h(s) to any crossing (s, e) outside [a, b] with parity 0!
    # We don't even need (s, e) nodes if we just check connected components of V(G) via edges not in tri_set.
    # Let's include outer-ray crossings (s, e) where e does NOT meet Delta on s, connected to both
    # the vertex of s and the adjacent points on e!
    for s in tri_edges:
        others = [x for x in tri_edges if x != s]
        lo = min(rank[s][others[0]], rank[s][others[1]])
        hi = max(rank[s][others[0]], rank[s][others[1]])
        ts, hs = G.edges[s]
        for e in G.indep[s]:
            if e in tri_set:
                continue
            r_se = rank[s][e]
            if r_se < lo:
                # crossing (s, e) is on the tail ray of s -> same region as t(s)
                add_edge(("v", ts), ("xs", s, e), 0)
            elif r_se > hi:
                # crossing (s, e) is on the head ray of s -> same region as h(s)
                add_edge(("v", hs), ("xs", s, e), 0)
            # Connect ("xs", s, e) to the nearest point on e (without crossing Delta):
            if r_se < lo or r_se > hi:
                te, he = G.edges[e]
                pts = [(-1, ("v", te))]
                for f in G.indep[e]:
                    if f not in tri_set:
                        key = ("x", e, f) if e < f else ("x", f, e)
                        pts.append((rank[e][f], key))
                pts.append((len(G.indep[e]), ("v", he)))
                pts.sort()
                mps = [rank[e][s2] for s2 in tri_edges if G.is_indep[e][s2] and meets_side(e, s2)]
                pos_s = rank[e][s]
                # Connect to t(e) with parity = # of Delta-meetings on e before pos_s
                cnt = sum(1 for mp in mps if mp < pos_s)
                add_edge(("v", te), ("xs", s, e), cnt % 2)

    # BFS 2-coloring
    col: Dict[object, int] = {}
    consistent = True
    comps = 0
    for v in range(G.n):
        node = ("v", v)
        if node in col:
            continue
        comps += 1
        col[node] = 0
        q = deque([node])
        while q:
            cur = q.popleft()
            for nxt, w in adj.get(cur, ()):
                nc = col[cur] ^ w
                if nxt in col:
                    if col[nxt] != nc:
                        consistent = False
                else:
                    col[nxt] = nc
                    q.append(nxt)
    v_regs = {v: col[("v", v)] for v in range(G.n)}
    return consistent, v_regs, side_crossings, comps


def apply_r3_flip(G: Graph, enc: TKEncoder, pat: Dict[int, bool], e1: int, e2: int, e3: int) -> Dict[int, bool]:
    """Flips the relative order of the other two edges on each of e1, e2, e3."""
    new_pat = dict(pat)
    for a, b, c in ((e1, e2, e3), (e2, e1, e3), (e3, e1, e2)):
        u_e, v_e = (b, c) if b < c else (c, b)
        var = enc.ord_var[(a, u_e, v_e)]
        new_pat[var] = not new_pat[var]
    return new_pat


def audit_r3_on_graph(G: Graph, models: List[Dict[int, bool]], enc: TKEncoder, label: str):
    print(f"\n=== R-III / Higher Bruhat Order B(m,2) Audit on {label} ({len(models)} models) ===")
    # Find all mutually independent triples
    triples = []
    for e1 in range(G.m):
        for e2 in range(e1 + 1, G.m):
            if not G.is_indep[e1][e2]:
                continue
            for e3 in range(e2 + 1, G.m):
                if G.is_indep[e1][e3] and G.is_indep[e2][e3]:
                    triples.append((e1, e2, e3))
    print(f"Mutually independent edge triples ({len(triples)}): {triples}")

    pat_to_idx = {tuple(sorted(m.items())): idx for idx, m in enumerate(models)}
    r3_edges = []

    stats = {
        "total_tri_instances": 0,
        "edge_free": 0,
        "edge_free_and_vertex_empty": 0,
        "edge_free_not_vertex_empty": 0,
        "flip_valid_when_edge_free_vertex_empty": 0,
        "flip_invalid_when_edge_free_vertex_empty": 0,
        "flip_valid_when_edge_free_not_vertex_empty": 0,
        "flip_invalid_when_edge_free_not_vertex_empty": 0,
        "flip_valid_when_not_edge_free": 0,
    }

    for midx, pat in enumerate(models):
        _, rank = extract_pattern(G, enc, pat)
        for e1, e2, e3 in triples:
            stats["total_tri_instances"] += 1
            cons, v_regs, side_x, comps = solve_triangle_regions_f2(G, rank, e1, e2, e3)
            edge_free = all(len(side_x[s]) == 0 for s in (e1, e2, e3))
            reg0 = [v for v, r in v_regs.items() if r == 0]
            reg1 = [v for v, r in v_regs.items() if r == 1]
            vertex_empty = (comps == 1) and (len(reg0) == 0 or len(reg1) == 0)

            flipped = apply_r3_flip(G, enc, pat, e1, e2, e3)
            ok_flip, msg_flip = verify_model_directly(G, enc, flipped)

            if edge_free:
                stats["edge_free"] += 1
                if vertex_empty:
                    stats["edge_free_and_vertex_empty"] += 1
                    if ok_flip:
                        stats["flip_valid_when_edge_free_vertex_empty"] += 1
                    else:
                        stats["flip_invalid_when_edge_free_vertex_empty"] += 1
                else:
                    stats["edge_free_not_vertex_empty"] += 1
                    if ok_flip:
                        stats["flip_valid_when_edge_free_not_vertex_empty"] += 1
                    else:
                        stats["flip_invalid_when_edge_free_not_vertex_empty"] += 1
                if ok_flip:
                    f_key = tuple(sorted(flipped.items()))
                    target = pat_to_idx.get(f_key, -1)
                    r3_edges.append((midx, target, (e1, e2, e3), vertex_empty, (reg0, reg1)))
                if midx < 4 or (not ok_flip and edge_free):
                    print(
                        f"  Model {midx:2d}, tri={e1,e2,e3}: edge_free={edge_free}, "
                        f"comps={comps}, reg0={reg0}, reg1={reg1}, v_empty={vertex_empty}, "
                        f"R3_flip_valid={ok_flip}" + ("" if ok_flip else f" ({msg_flip})")
                    )
            else:
                if ok_flip:
                    stats["flip_valid_when_not_edge_free"] += 1

    print(f"Summary stats on {label}:")
    for k, v in stats.items():
        print(f"  {k}: {v}")

    # Connected components under valid R-III flips (if all models enumerated)
    if len(models) <= 32:
        adj_m = {i: set() for i in range(len(models))}
        for a, b, tri, ve, _ in r3_edges:
            if b >= 0:
                adj_m[a].add(b)
                adj_m[b].add(a)
        seen = set()
        r3_classes = []
        for i in range(len(models)):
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
            r3_classes.append(sorted(comp))
        print(f"R-III equivalence classes on {label}: {len(r3_classes)} classes, sizes={[len(c) for c in r3_classes]}")
        for idx, c in enumerate(r3_classes):
            print(f"  Class {idx}: models {c}")

    return stats


# ---------------------------------------------------------------------------
# Main Driver
# ---------------------------------------------------------------------------

def main():
    os.makedirs(TMP_DIR, exist_ok=True)
    print("==========================================================================")
    print("PHASE 1: 100% Soundness Calibration of D_{e1 U e2} on C5, C6, C4")
    print("==========================================================================")

    # 1. C5: expect 2 models
    G_c5 = make_cycle(5)
    enc_c5_tk = HybridTKEncoder(G_c5)
    enc_c5_tk.encode_modular(include_T=True, include_K=True, include_disk2=False)
    models_c5 = enumerate_all_models(G_c5, enc_c5_tk, "C5_TK")
    print(f"[C5] (T)+(K) models: {len(models_c5)} (expected 2)")
    assert len(models_c5) == 2
    for i, m in enumerate(models_c5):
        ok, msg = verify_disk2_directly(G_c5, enc_c5_tk, m)
        assert ok, f"C5 model {i} failed verify_disk2_directly: {msg}"
    enc_c5_kd2 = HybridTKEncoder(G_c5)
    enc_c5_kd2.encode_modular(include_T=False, include_K=True, include_disk2=True, include_chord_leg=True)
    models_c5_kd2 = enumerate_all_models(G_c5, enc_c5_kd2, "C5_KD2")
    print(
        f"[C5] (K)+D2 models: {len(models_c5_kd2)} | vars={enc_c5_kd2.stats['total_vars']} "
        f"(D2_aux={enc_c5_kd2.stats['D2_aux_vars']}) clauses={enc_c5_kd2.stats['total_clauses']}"
    )
    assert {tuple(sorted(m.items())) for m in models_c5}.issubset(
        {tuple(sorted(m.items())) for m in models_c5_kd2}
    ), "SOUNDNESS BUG: C5 lost a real model!"
    print("[C5] 100% SOUNDNESS VERIFIED: all 2/2 real models preserved.")

    # 2. C6: expect 16 models
    G_c6 = make_cycle(6)
    enc_c6_tk = HybridTKEncoder(G_c6)
    enc_c6_tk.encode_modular(include_T=True, include_K=True, include_disk2=False)
    models_c6 = enumerate_all_models(G_c6, enc_c6_tk, "C6_TK")
    print(f"[C6] (T)+(K) models: {len(models_c6)} (expected 16)")
    assert len(models_c6) == 16
    for i, m in enumerate(models_c6):
        ok, msg = verify_disk2_directly(G_c6, enc_c6_tk, m)
        assert ok, f"C6 model {i} failed verify_disk2_directly: {msg}"
    enc_c6_kd2 = HybridTKEncoder(G_c6)
    enc_c6_kd2.encode_modular(include_T=False, include_K=True, include_disk2=True, include_chord_leg=True)
    models_c6_kd2 = enumerate_all_models(G_c6, enc_c6_kd2, "C6_KD2")
    print(
        f"[C6] (K)+D2 models: {len(models_c6_kd2)} | vars={enc_c6_kd2.stats['total_vars']} "
        f"(D2_aux={enc_c6_kd2.stats['D2_aux_vars']}) clauses={enc_c6_kd2.stats['total_clauses']}"
    )
    set_c6_tk = {tuple(sorted(m.items())) for m in models_c6}
    set_c6_kd2 = {tuple(sorted(m.items())) for m in models_c6_kd2}
    assert set_c6_tk.issubset(set_c6_kd2), "SOUNDNESS BUG: C6 lost a real model!"
    print(f"[C6] 100% SOUNDNESS VERIFIED: all 16/16 real models preserved (extra spurious in (K)+D2: {len(set_c6_kd2 - set_c6_tk)}).")

    # 3. C4: UNSAT
    G_c4 = make_cycle(4)
    enc_c4_kd2 = HybridTKEncoder(G_c4)
    enc_c4_kd2.encode_modular(include_T=False, include_K=True, include_disk2=True, include_chord_leg=True)
    p_c4 = os.path.join(TMP_DIR, "C4_KD2.cnf")
    enc_c4_kd2.cnf.write_dimacs(p_c4)
    r_c4 = run_cadical(p_c4, timeout_s=10)
    print(f"[C4] (K)+D2 verdict={r_c4['verdict']} (expected UNSAT) wall={r_c4['wall_s']:.4f}s")
    assert r_c4["verdict"] == "UNSAT"

    print("\n==========================================================================")
    print("PHASE 2: Benchmark on Theta(3,3,3) (rot0 & rot1): Eager vs (K)+D2 vs Lazy-(T)")
    print("==========================================================================")
    for rk in ("rot0", "rot1"):
        G_th = make_theta(3, 3, 3, rk)
        print(f"\n--- {G_th.name} ({G_th.lps_info}) ---")
        for label, inc_T, inc_K, inc_D2, inc_CL in [
            ("(T)+(K) eager", True, True, False, False),
            ("(K) only", False, True, False, False),
            ("(K)+D2 (chord-only)", False, True, True, False),
            ("(K)+D2 (chord+leg)", False, True, True, True),
        ]:
            t0 = time.monotonic()
            enc = HybridTKEncoder(G_th)
            enc.encode_modular(include_T=inc_T, include_K=inc_K, include_disk2=inc_D2, include_chord_leg=inc_CL)
            enc_s = time.monotonic() - t0
            cnf_p = os.path.join(TMP_DIR, f"{G_th.name}_{label.replace(' ', '_')}.cnf")
            enc.cnf.write_dimacs(cnf_p)
            res = run_cadical(cnf_p, timeout_s=10)
            print(
                f"  {label:20s} | vars={enc.stats['total_vars']:6d} (T={enc.stats['T_aux_vars']:5d}, "
                f"K={enc.stats['K_aux_vars']:4d}, D2={enc.stats['D2_aux_vars']:4d}) "
                f"clauses={enc.stats['total_clauses']:6d} enc={enc_s:.3f}s | "
                f"{res['verdict']:5s} wall={res['wall_s']:.4f}s proc={res['proc_s']}s conf={res['conflicts']}"
            )
        lazy = run_lazy_T_cegar(G_th, G_th.name, timeout_s=10)
        print(
            f"  {'(K)+Lazy-(T) CEGAR':20s} | iters={lazy['iters']} tris_added={lazy['tris_instantiated']} "
            f"final_vars={lazy['final_vars']} final_clauses={lazy['final_clauses']} | "
            f"{lazy['verdict']:5s} solver_s={lazy['solver_s']:.4f}s wall={lazy['wall_s']:.4f}s conf={lazy['conflicts']}"
        )

    print("\n==========================================================================")
    print("PHASE 3: DB(6,6,6) rot0 + SymBreak order 16 with (K) + D_{e1 U e2} (10s probe)")
    print("==========================================================================")
    G_db = make_dumbbell(6, 6, 6, "rot0")
    t0 = time.monotonic()
    enc_db = HybridTKEncoder(G_db)
    enc_db.encode_modular(include_T=False, include_K=True, include_disk2=True, include_chord_leg=True)
    enc_s = time.monotonic() - t0
    _, _, h_map = analyze_db666_symmetry(G_db, enc_db)
    sym_clauses, _ = build_sound_symbreak_clauses(G_db, enc_db, h_map, lex_depth=8)
    for cl in sym_clauses:
        enc_db.cnf.clauses.append(cl)
    print(
        f"\n[DB(6,6,6) rot0 (K)+D2+SymBreak16] vars={enc_db.cnf.num_vars} "
        f"(pat={enc_db.stats['pattern_vars']}, K_aux={enc_db.stats['K_aux_vars']}, "
        f"D2_aux={enc_db.stats['D2_aux_vars']}) clauses={len(enc_db.cnf.clauses)} "
        f"(ord={enc_db.stats['ord_clauses']}, K={enc_db.stats['K_clauses']}, "
        f"D2={enc_db.stats['D2_clauses']}, sym={len(sym_clauses)}) enc={enc_s:.2f}s"
    )
    cnf_db = os.path.join(TMP_DIR, "DB666_rot0_KD2_sym16.cnf")
    enc_db.cnf.write_dimacs(cnf_db)
    res_db = run_cadical(cnf_db, timeout_s=10, need_model=True)
    print(
        f"[DB(6,6,6) 10s probe] verdict={res_db['verdict']} wall={res_db['wall_s']:.3f}s "
        f"proc={res_db['proc_s']}s conflicts={res_db['conflicts']} "
        f"decisions={res_db['decisions']} propagations={res_db['propagations']}"
    )
    if res_db["verdict"] == "SAT":
        viol_db = find_violated_triangles(G_db, enc_db, res_db["assignment"])
        print(f"  -> SAT model found in (K)+D2! Violated (T) triangles: {len(viol_db)}")

    print("\n==========================================================================")
    print("PHASE 4: Exact R-III / Higher Bruhat Order B(m,2) Audit on C6 & C7")
    print("==========================================================================")
    audit_r3_on_graph(G_c6, models_c6, enc_c6_tk, "C6")

    # Also sample models on C7 (m=7) to check non-empty vertex-containing triangles!
    G_c7 = make_cycle(7)
    enc_c7_tk = HybridTKEncoder(G_c7)
    enc_c7_tk.encode_modular(include_T=True, include_K=True, include_disk2=False)
    models_c7 = enumerate_all_models(G_c7, enc_c7_tk, "C7_TK", max_models=20)
    audit_r3_on_graph(G_c7, models_c7, enc_c7_tk, "C7 (first 20 models)")


if __name__ == "__main__":
    main()
