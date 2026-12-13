#!/usr/bin/env python3
"""
Round 3 Mathematical Reflection & Experimentation Probe:
  1. 100% sound R-III sink encoder: edge_free(e1, e2, e3) => (e2 <_{e1} e3)
     for mutually independent triples e1 < e2 < e3.
     Calibrated on C5 (2 models), C6 (exact 4 sink models = 1 per R-III class),
     C4 (UNSAT), and Theta(3,3,3) rot0 (UNSAT, comparing (K)+D2 vs (K)+D2+R3).
  2. Exact construction, LPS parity check, automorphism group & pure-sgn SymBreak
     for the 3 key n=17, m=18 graphs:
       (A) DB(6,6,6) rot0
       (B) Theta(2,6,10) rot1
       (C) DB(8,8,2) rot0
  3. Unit propagation (BCP) ranking over sgn & ord variables, plus Song-style
     sign-pair collapse scan.
  4. Cube-and-conquer probes (4 to 8 cubes per graph) with CaDiCaL (-t 30,
     OMP_NUM_THREADS=1), plus Lazy-(T) violation count on any SAT model.

Does NOT modify any existing file. Writes temporaries only to /tmp/tk_r3_cubes/.
"""

import argparse
import os
import sys
import time
from collections import deque
from typing import Dict, List, Optional, Sequence, Set, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from tk_db666_proto import (  # noqa: E402
    Graph,
    TKEncoder,
    lps_parity_dumbbell,
    lps_parity_theta,
    make_cycle,
    make_dumbbell,
    make_theta,
    run_cadical,
    verify_model_directly,
)
from tk_db666_sym import (  # noqa: E402
    SymElement,
    act_on_lit,
    act_on_rotation,
    build_sym_element,
    canonical_rot_key,
    compose_sym,
    describe_var,
    write_augmented_dimacs,
)
from tk_hybrid_probe import (  # noqa: E402
    HybridTKEncoder,
    apply_r3_flip,
    enumerate_all_models,
    extract_pattern,
    find_violated_triangles,
    verify_disk2_directly,
)

TMP_DIR = "/tmp/tk_r3_cubes"


# ---------------------------------------------------------------------------
# 1. R-III Sink Encoder & Independent Verifier
# ---------------------------------------------------------------------------

def get_indep_triples(G: Graph) -> List[Tuple[int, int, int]]:
    """All mutually independent edge triples (e1, e2, e3) with e1 < e2 < e3."""
    triples = []
    for e1 in range(G.m):
        for e2 in range(e1 + 1, G.m):
            if not G.is_indep[e1][e2]:
                continue
            for e3 in range(e2 + 1, G.m):
                if G.is_indep[e1][e3] and G.is_indep[e2][e3]:
                    triples.append((e1, e2, e3))
    return triples


def verify_r3_sink_directly(
    G: Graph, enc: TKEncoder, assignment: Dict[int, bool]
) -> Tuple[bool, str]:
    """
    Independently verifies that for every mutually independent triple e1 < e2 < e3,
    if no fourth edge crosses any of the three sides of Delta(e1, e2, e3),
    then rank[e1][e2] < rank[e1][e3].
    """
    _, rank = extract_pattern(G, enc, assignment)
    for e1, e2, e3 in get_indep_triples(G):
        tri_set = {e1, e2, e3}
        edge_free = True
        for s, a, b in ((e1, e2, e3), (e2, e1, e3), (e3, e1, e2)):
            lo = min(rank[s][a], rank[s][b])
            hi = max(rank[s][a], rank[s][b])
            for f in G.indep[s]:
                if f in tri_set:
                    continue
                if lo < rank[s][f] < hi:
                    edge_free = False
                    break
            if not edge_free:
                break
        if edge_free and not (rank[e1][e2] < rank[e1][e3]):
            return False, f"R-III sink violated on edge-free triple ({e1}, {e2}, {e3})"
    return True, "OK (R-III sink verified on all mutually independent triples)"


class R3HybridEncoder(HybridTKEncoder):
    """
    Extends HybridTKEncoder with 100% sound R-III sink clauses:
      edge_free(e1, e2, e3) => ord(e1, e2, e3)
    using Plaisted-Greenbaum one-way polarity for B(s, a, b; f) = (a <_s f) XOR (b <_s f).
    """

    def encode_r3_modular(
        self,
        include_T: bool = False,
        include_K: bool = True,
        include_disk2: bool = True,
        include_chord_leg: bool = False,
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
            self._encode_all_disk2(include_chord_leg=include_chord_leg)
        c_D2 = len(self.cnf.clauses) - c_ord - c_T - c_K
        v_D2 = self.cnf.num_vars - v_ord - v_T - v_K

        if include_r3_sink:
            self._encode_r3_sink()
        c_R3 = len(self.cnf.clauses) - c_ord - c_T - c_K - c_D2
        v_R3 = self.cnf.num_vars - v_ord - v_T - v_K - v_D2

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
            "R3_aux_vars": v_R3,
            "R3_clauses": c_R3,
            "total_vars": self.cnf.num_vars,
            "total_clauses": len(self.cnf.clauses),
        }
        return self.cnf

    def _encode_r3_sink(self) -> None:
        G = self.G
        triples = get_indep_triples(G)
        for e1, e2, e3 in triples:
            tri_set = {e1, e2, e3}
            blocker_lits: List[int] = []
            for s, a, b in ((e1, e2, e3), (e2, e1, e3), (e3, e1, e2)):
                for f in G.indep[s]:
                    if f in tri_set:
                        continue
                    # One-way Plaisted-Greenbaum:
                    # B => (a <_s f) XOR (b <_s f)
                    # Equivalent to: (-B v -x v -y) and (-B v x v y).
                    # Since B only appears positively in the sink clause,
                    # if x == y (not between), B is forced to False;
                    # if x != y (between), B may be set True to satisfy sink clause.
                    x = self.ord_lit(s, a, f)
                    y = self.ord_lit(s, b, f)
                    b_var = self.cnf.new_var()
                    self.cnf.add_clause(-b_var, -x, -y)
                    self.cnf.add_clause(-b_var, x, y)
                    blocker_lits.append(b_var)
            # Sink clause: (OR blocker_lits) OR (e2 <_{e1} e3)
            blocker_lits.append(self.ord_lit(e1, e2, e3))
            self.cnf.add_clause(*blocker_lits)


# ---------------------------------------------------------------------------
# 2. General Automorphism Group & 100% Sound Pure-sgn SymBreak
# ---------------------------------------------------------------------------

def generate_group(G: Graph, gens: List[SymElement]) -> List[SymElement]:
    ident = build_sym_element(G, "id", list(range(G.n)), +1)
    elems: Dict[Tuple[Tuple[int, ...], int], SymElement] = {ident.key(): ident}
    q = deque([ident])
    while q:
        cur = q.popleft()
        for gen in gens:
            nxt_name = gen.name if cur.name == "id" else f"{gen.name}*{cur.name}"
            nxt = compose_sym(G, gen, cur, nxt_name)
            if nxt.key() not in elems:
                elems[nxt.key()] = nxt
                q.append(nxt)
    return list(elems.values())


def build_dumbbell_sym_group(G: Graph, p: int, q: int, ell: int) -> List[SymElement]:
    """Exact Aut(DB(p, p, ell)) x C_2 of order 16 when p == q."""
    assert p == q and G.n == p + q + ell - 1 and G.m == p + q + ell
    id_perm = list(range(G.n))

    r1_perm = list(range(G.n))
    for i in range(1, p):
        r1_perm[i] = p - i

    r2_perm = list(range(G.n))
    for i in range(1, q):
        r2_perm[p + i] = p + (q - i)

    s_perm = list(range(G.n))
    for i in range(p):
        s_perm[i] = p + i
        s_perm[p + i] = i
    # Bridge internal vertices: p+q .. p+q+ell-2 reversed
    b_verts = list(range(p + q, G.n))
    for idx, v in enumerate(b_verts):
        s_perm[v] = b_verts[len(b_verts) - 1 - idx]

    gens = [
        build_sym_element(G, "r1", r1_perm, +1),
        build_sym_element(G, "r2", r2_perm, +1),
        build_sym_element(G, "s", s_perm, +1),
        build_sym_element(G, "rho", id_perm, -1),
    ]
    group = generate_group(G, gens)
    assert len(group) == 16, f"Expected order 16 for DB({p},{q},{ell}), got {len(group)}"
    return group


def build_theta_distinct_sym_group(G: Graph, a: int, b: int, c: int) -> List[SymElement]:
    """
    Exact Aut(Theta(a, b, c)) x C_2 of order 4 when a, b, c are pairwise distinct:
      tau: swap branch vertices 0 <-> 1 and reverse each of the 3 paths
      rho: global sphere reflection (eps = -1)
    """
    assert len({a, b, c}) == 3
    id_perm = list(range(G.n))
    tau_perm = list(range(G.n))
    tau_perm[0], tau_perm[1] = 1, 0

    next_v = 2
    for length in (a, b, c):
        if length > 1:
            internals = list(range(next_v, next_v + length - 1))
            next_v += length - 1
            for idx, v in enumerate(internals):
                tau_perm[v] = internals[len(internals) - 1 - idx]
    assert next_v == G.n

    gens = [
        build_sym_element(G, "tau", tau_perm, +1),
        build_sym_element(G, "rho", id_perm, -1),
    ]
    group = generate_group(G, gens)
    assert len(group) == 4, f"Expected order 4 for Theta({a},{b},{c}), got {len(group)}"
    return group


def analyze_and_build_sgn_symbreak(
    G: Graph,
    enc: TKEncoder,
    group: List[SymElement],
    lex_depth: int = 10,
) -> Dict[str, object]:
    """
    100% sound pure-sgn symmetry breaking for Stab(rot) inside `group`:
      1. Computes exact rotation orbits and Stab(rot).
      2. Greedily adds unit clauses on self-flipped sgn variables (each kills >= half of remaining H).
      3. For any remaining non-trivial elements h in H, adds a 100% sound lex-leader constraint
         X <=_lex h(X) over a fixed ordered tuple X of sgn variables (using only sgn + fresh aux vars).
    Because every constraint depends ONLY on sgn variables, it commutes 100% with R-III sink!
    """
    deg3_rots = {v: tuple(G.rotations[v]) for v in range(G.n) if len(G.incident[v]) >= 3}
    rot_key = canonical_rot_key(deg3_rots)

    orbit_rots: Dict[Tuple, List[str]] = {}
    stabilizer: List[SymElement] = []
    for g in group:
        img_rot = act_on_rotation(G, g, deg3_rots)
        rk = canonical_rot_key(img_rot)
        orbit_rots.setdefault(rk, []).append(g.name)
        if rk == rot_key:
            stabilizer.append(g)

    sgn_vars = sorted(enc.sgn_var.values())
    sgn_var_set = set(sgn_vars)

    clauses: List[Tuple[int, ...]] = []
    notes: List[str] = []
    v_before = enc.cnf.num_vars

    # Step 1: Greedy unit clauses on self-flipped sgn variables
    rem_H = list(stabilizer)
    fixed_sgn_vars: Set[int] = set()
    while len(rem_H) > 1:
        best_v = None
        best_killed = 0
        for v in sgn_vars:
            if v in fixed_sgn_vars:
                continue
            # Must be invariant up to sign under ALL elements of rem_H!
            # (Otherwise fixing v = +1 could break soundness if some h maps v to another var w != +/-v)
            imgs = [act_on_lit(enc, h, v) for h in rem_H]
            if not all(abs(im) == v for im in imgs):
                continue
            killed = sum(1 for im in imgs if im == -v)
            if killed > best_killed:
                best_killed = killed
                best_v = v
        if best_v is None or best_killed == 0:
            break
        clauses.append((best_v,))
        fixed_sgn_vars.add(best_v)
        killed_names = [h.name for h in rem_H if act_on_lit(enc, h, best_v) == -best_v]
        rem_H = [h for h in rem_H if act_on_lit(enc, h, best_v) == best_v]
        notes.append(
            f"UNIT: {describe_var(G, enc, best_v)} = +1 "
            f"(kills {len(killed_names)}: {killed_names}; |rem_H|={len(rem_H)})"
        )

    # Step 2: Sound lex-leader X <=_lex h(X) for all h in rem_H \ {id}
    non_id_H = [h for h in rem_H if h.name != "id"]
    if non_id_H:
        # Choose a fixed tuple X of sgn variables that are moved by at least one h in non_id_H
        X_vars: List[int] = []
        used_in_X: Set[int] = set(fixed_sgn_vars)
        for v in sgn_vars:
            if v in used_in_X:
                continue
            if any(act_on_lit(enc, h, v) != v for h in non_id_H):
                X_vars.append(v)
                used_in_X.add(v)
                if len(X_vars) >= lex_depth:
                    break

        for h in non_id_H:
            # Build (x_i, y_i = h(x_i)), skipping positions where y_i == x_i
            pairs: List[Tuple[int, int]] = []
            for x in X_vars:
                y = act_on_lit(enc, h, x)
                assert abs(y) in sgn_var_set, "SymBreak MUST only touch sgn variables!"
                if y == x:
                    continue
                pairs.append((x, y))
            if not pairs:
                continue
            eq_prev: Optional[int] = None
            for idx, (x, y) in enumerate(pairs):
                if y == -x:
                    # x <= -x means x = False, i.e. (-x)
                    if eq_prev is None:
                        clauses.append((-x,))
                    else:
                        clauses.append((-eq_prev, -x))
                    break  # Cannot be equal since x != -x
                else:
                    if eq_prev is None:
                        clauses.append((-x, y))
                    else:
                        clauses.append((-eq_prev, -x, y))
                    if idx + 1 < len(pairs):
                        eq_next = enc.cnf.new_var()
                        if eq_prev is None:
                            clauses.append((-x, -y, eq_next))
                            clauses.append((x, y, eq_next))
                        else:
                            clauses.append((-eq_prev, -x, -y, eq_next))
                            clauses.append((-eq_prev, x, y, eq_next))
                        eq_prev = eq_next
            sample = ", ".join(
                f"{describe_var(G, enc, x)}<={'-' if y < 0 else ''}{describe_var(G, enc, abs(y))}"
                for x, y in pairs[:3]
            )
            notes.append(f"LEX-LEADER({h.name}, k={len(pairs)}): {sample} ...")

    sym_aux_vars = enc.cnf.num_vars - v_before
    # Soundness assertion: every non-aux variable appearing in clauses MUST be in sgn_var_set
    for cl in clauses:
        for lit in cl:
            v = abs(lit)
            assert (v in sgn_var_set) or (v > v_before), (
                f"SOUNDNESS BUG: SymBreak touched non-sgn var {v}!"
            )

    return {
        "group_order": len(group),
        "rot_orbit_size": len(orbit_rots),
        "stab_order": len(stabilizer),
        "stab_names": [h.name for h in stabilizer],
        "sym_clauses": clauses,
        "sym_aux_vars": sym_aux_vars,
        "notes": notes,
    }


# ---------------------------------------------------------------------------
# 3. Fast Pure-Python BCP Evaluator (optimized array copy)
# ---------------------------------------------------------------------------

class FastBCP2:
    """Optimized pure-Python unit propagation (BCP) engine."""

    def __init__(self, num_vars: int, clauses: Sequence[Tuple[int, ...]]):
        self.num_vars = num_vars
        self.clauses = list(clauses)
        self.n_cl = len(self.clauses)
        self.init_rem = [len(cl) for cl in self.clauses]
        self.occ_pos: List[List[int]] = [[] for _ in range(num_vars + 1)]
        self.occ_neg: List[List[int]] = [[] for _ in range(num_vars + 1)]
        self.unit_lits: List[int] = []
        for ci, cl in enumerate(self.clauses):
            if len(cl) == 1:
                self.unit_lits.append(cl[0])
            for lit in cl:
                if lit > 0:
                    self.occ_pos[lit].append(ci)
                else:
                    self.occ_neg[-lit].append(ci)

        # Pre-propagate unit clauses once to obtain base state
        self.base_conflict, self.base_val, self.base_sat, self.base_rem = self._propagate_from(
            {}, [False] * self.n_cl, list(self.init_rem), self.unit_lits
        )

    def _propagate_from(
        self,
        val: Dict[int, bool],
        clause_sat: List[bool],
        clause_rem: List[int],
        seeds: Sequence[int],
    ) -> Tuple[bool, Dict[int, bool], List[bool], List[int]]:
        q: deque = deque()
        clauses = self.clauses
        occ_pos = self.occ_pos
        occ_neg = self.occ_neg

        for lit in seeds:
            v = abs(lit)
            b = lit > 0
            if v in val:
                if val[v] != b:
                    return True, val, clause_sat, clause_rem
            else:
                val[v] = b
                q.append(lit)

        while q:
            lit = q.popleft()
            if lit > 0:
                sat_list = occ_pos[lit]
                fal_list = occ_neg[lit]
            else:
                sat_list = occ_neg[-lit]
                fal_list = occ_pos[-lit]

            for ci in sat_list:
                clause_sat[ci] = True
            for ci in fal_list:
                if clause_sat[ci]:
                    continue
                rem = clause_rem[ci] - 1
                clause_rem[ci] = rem
                if rem == 0:
                    return True, val, clause_sat, clause_rem
                if rem == 1:
                    for x in clauses[ci]:
                        vx = abs(x)
                        if vx not in val:
                            val[vx] = x > 0
                            q.append(x)
                            break
                        elif val[vx] == (x > 0):
                            clause_sat[ci] = True
                            break
        return False, val, clause_sat, clause_rem

    def propagate(self, assumptions: Sequence[int]) -> Tuple[bool, int]:
        if self.base_conflict:
            return True, len(self.base_val)
        val = dict(self.base_val)
        sat = self.base_sat.copy()
        rem = self.base_rem.copy()
        conf, val, _, _ = self._propagate_from(val, sat, rem, assumptions)
        return conf, len(val)


# ---------------------------------------------------------------------------
# 4. Phase 1: 100% Soundness Calibration of R-III Sink
# ---------------------------------------------------------------------------

def run_phase1_calibration() -> None:
    os.makedirs(TMP_DIR, exist_ok=True)
    print("==========================================================================")
    print("PHASE 1: 100% Soundness Calibration of R-III Sink")
    print("==========================================================================")

    # 1. C5: 2 models
    G_c5 = make_cycle(5)
    enc_c5 = R3HybridEncoder(G_c5)
    enc_c5.encode_r3_modular(include_T=False, include_K=True, include_disk2=True, include_chord_leg=False, include_r3_sink=True)
    m_c5 = enumerate_all_models(G_c5, enc_c5, "r3_C5")
    assert len(m_c5) == 2, f"Expected 2 models on C5, got {len(m_c5)}"
    for m in m_c5:
        ok, msg = verify_model_directly(G_c5, enc_c5, m)
        assert ok, msg
        ok2, msg2 = verify_r3_sink_directly(G_c5, enc_c5, m)
        assert ok2, msg2
    print(f"[C5] (K)+D2(chord)+R3: {len(m_c5)} models (expected 2) | triples={len(get_indep_triples(G_c5))} | PASS")

    # 2. C6: exact 4 sink models (1 per R-III class of the 16 real models)
    G_c6 = make_cycle(6)
    enc_c6_full = R3HybridEncoder(G_c6)
    enc_c6_full.encode_r3_modular(include_T=True, include_K=True, include_disk2=False, include_r3_sink=False)
    m_c6_all16 = enumerate_all_models(G_c6, enc_c6_full, "r3_C6_all16")
    assert len(m_c6_all16) == 16

    # Compute exact R-III equivalence classes among the 16 models
    triples_c6 = get_indep_triples(G_c6)
    pat_to_idx = {tuple(sorted(m.items())): idx for idx, m in enumerate(m_c6_all16)}
    adj_m = {i: set() for i in range(16)}
    for idx, pat in enumerate(m_c6_all16):
        _, rank = extract_pattern(G_c6, enc_c6_full, pat)
        for e1, e2, e3 in triples_c6:
            tri_set = {e1, e2, e3}
            ef = True
            for s, a, b in ((e1, e2, e3), (e2, e1, e3), (e3, e1, e2)):
                lo, hi = min(rank[s][a], rank[s][b]), max(rank[s][a], rank[s][b])
                if any(lo < rank[s][f] < hi for f in G_c6.indep[s] if f not in tri_set):
                    ef = False
                    break
            if ef:
                fl = apply_r3_flip(G_c6, enc_c6_full, pat, e1, e2, e3)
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

    for label, inc_T, inc_D2 in [
        ("(T)+(K)+R3", True, False),
        ("(K)+D2(chord)+R3", False, True),
    ]:
        enc_c6_r3 = R3HybridEncoder(G_c6)
        enc_c6_r3.encode_r3_modular(
            include_T=inc_T, include_K=True, include_disk2=inc_D2, include_chord_leg=False, include_r3_sink=True
        )
        m_c6_r3 = enumerate_all_models(G_c6, enc_c6_r3, f"r3_C6_{inc_T}_{inc_D2}")
        assert len(m_c6_r3) == 4, f"Expected 4 models on C6 {label}, got {len(m_c6_r3)}"
        hit_classes = []
        for m in m_c6_r3:
            ok1, msg1 = verify_model_directly(G_c6, enc_c6_r3, m)
            assert ok1, msg1
            ok2, msg2 = verify_disk2_directly(G_c6, enc_c6_r3, m)
            assert ok2, msg2
            ok3, msg3 = verify_r3_sink_directly(G_c6, enc_c6_r3, m)
            assert ok3, msg3
            midx = pat_to_idx[tuple(sorted(m.items()))]
            for cidx, cset in enumerate(r3_classes):
                if midx in cset:
                    hit_classes.append(cidx)
        assert sorted(hit_classes) == [0, 1, 2, 3], f"Did not hit 1 model per R-III class: {hit_classes}"
        print(
            f"[C6] {label:18s}: {len(m_c6_r3)} models (EXACT 1 per R-III class of 4x4=16) | "
            f"R3_aux={enc_c6_r3.stats['R3_aux_vars']}, R3_cl={enc_c6_r3.stats['R3_clauses']} | PASS"
        )

    # 3. C4: UNSAT
    G_c4 = make_cycle(4)
    enc_c4 = R3HybridEncoder(G_c4)
    enc_c4.encode_r3_modular(include_T=False, include_K=True, include_disk2=True, include_chord_leg=False, include_r3_sink=True)
    p_c4 = os.path.join(TMP_DIR, "C4_KD2_R3.cnf")
    enc_c4.cnf.write_dimacs(p_c4)
    r_c4 = run_cadical(p_c4, timeout_s=10)
    assert r_c4["verdict"] == "UNSAT"
    print(f"[C4] (K)+D2(chord)+R3: {r_c4['verdict']} in {r_c4['wall_s']:.4f}s | PASS")

    # 4. Theta(3,3,3) rot0: UNSAT comparison (K)+D2(chord) vs (K)+D2(chord)+R3
    G_th = make_theta(3, 3, 3, "rot0")
    print(f"\n[Theta(3,3,3) rot0] n={G_th.n} m={G_th.m} disj={G_th.disjoint_pair_count()} triples={len(get_indep_triples(G_th))} ({G_th.lps_info})")
    for label, inc_r3 in [
        ("(K)+D2(chord)", False),
        ("(K)+D2(chord)+R3", True),
    ]:
        t0 = time.monotonic()
        enc = R3HybridEncoder(G_th)
        enc.encode_r3_modular(include_T=False, include_K=True, include_disk2=True, include_chord_leg=False, include_r3_sink=inc_r3)
        enc_s = time.monotonic() - t0
        cnf_p = os.path.join(TMP_DIR, f"Theta333_rot0_{'R3' if inc_r3 else 'noR3'}.cnf")
        enc.cnf.write_dimacs(cnf_p)
        res = run_cadical(cnf_p, timeout_s=20)
        assert res["verdict"] == "UNSAT", f"Theta(3,3,3) rot0 {label} failed: {res['verdict']}"
        print(
            f"  {label:18s} | vars={enc.stats['total_vars']:5d} "
            f"(pat={enc.stats['pattern_vars']}, K={enc.stats['K_aux_vars']}, "
            f"D2={enc.stats['D2_aux_vars']}, R3={enc.stats['R3_aux_vars']}) "
            f"clauses={enc.stats['total_clauses']:6d} (R3_cl={enc.stats['R3_clauses']}) enc={enc_s:.3f}s | "
            f"{res['verdict']} wall={res['wall_s']:.4f}s proc={res['proc_s']}s conf={res['conflicts']}"
        )


# ---------------------------------------------------------------------------
# 5. Build the 3 Target Graphs & Run BCP / Cube-and-Conquer
# ---------------------------------------------------------------------------

def build_target_instances():
    targets = []

    # (A) DB(6,6,6) rot0
    G_db666 = make_dumbbell(6, 6, 6, "rot0")
    assert G_db666.n == 17 and G_db666.m == 18
    assert lps_parity_dumbbell(6, 6, 6) is True
    grp_db666 = build_dumbbell_sym_group(G_db666, 6, 6, 6)
    targets.append(("DB666_rot0", G_db666, grp_db666))

    # (B) Theta(2,6,10) rot1
    assert lps_parity_theta(2, 6, 10, "rot0") is False, "Theta(2,6,10) rot0 must be LPS-FORBIDDEN!"
    assert lps_parity_theta(2, 6, 10, "rot1") is True, "Theta(2,6,10) rot1 must be LPS-ALLOWED!"
    G_th2610 = make_theta(2, 6, 10, "rot1")
    assert G_th2610.n == 17 and G_th2610.m == 18
    grp_th2610 = build_theta_distinct_sym_group(G_th2610, 2, 6, 10)
    targets.append(("Theta2_6_10_rot1", G_th2610, grp_th2610))

    # (C) DB(8,8,2) rot0
    G_db882 = make_dumbbell(8, 8, 2, "rot0")
    assert G_db882.n == 17 and G_db882.m == 18
    assert lps_parity_dumbbell(8, 8, 2) is True
    grp_db882 = build_dumbbell_sym_group(G_db882, 8, 8, 2)
    targets.append(("DB882_rot0", G_db882, grp_db882))

    return targets


def run_target_analysis(
    tag: str,
    G: Graph,
    group: List[SymElement],
    run_cubes: bool = True,
    cube_depth: int = 2,
    timeout_s: int = 30,
) -> Dict[str, object]:
    os.makedirs(TMP_DIR, exist_ok=True)
    print("\n==========================================================================")
    print(f"TARGET: {tag} (n={G.n}, m={G.m}, disj={G.disjoint_pair_count()}, triples={len(get_indep_triples(G))}, {G.lps_info})")
    print("==========================================================================")

    t0 = time.monotonic()
    enc = R3HybridEncoder(G)
    enc.encode_r3_modular(
        include_T=False,
        include_K=True,
        include_disk2=True,
        include_chord_leg=False,
        include_r3_sink=True,
    )
    sym_info = analyze_and_build_sgn_symbreak(G, enc, group, lex_depth=10)
    enc_s = time.monotonic() - t0

    sym_clauses = sym_info["sym_clauses"]
    all_clauses = enc.cnf.clauses + sym_clauses
    total_vars = enc.cnf.num_vars
    total_clauses = len(all_clauses)

    print(
        f"[Symmetry] |Aut(G)xC2|={sym_info['group_order']}, rot_orbit={sym_info['rot_orbit_size']}, "
        f"|Stab(rot)|={sym_info['stab_order']} ({sym_info['stab_names']})"
    )
    for note in sym_info["notes"]:
        print(f"  * {note}")
    print(
        f"[CNF] vars={total_vars} (pat={enc.stats['pattern_vars']} [sgn={enc.stats['sgn_vars']}, ord={enc.stats['ord_vars']}], "
        f"K_aux={enc.stats['K_aux_vars']}, D2_aux={enc.stats['D2_aux_vars']}, "
        f"R3_aux={enc.stats['R3_aux_vars']}, sym_aux={sym_info['sym_aux_vars']}) | "
        f"clauses={total_clauses} (ord={enc.stats['ord_clauses']}, K={enc.stats['K_clauses']}, "
        f"D2={enc.stats['D2_clauses']}, R3={enc.stats['R3_clauses']}, sym={len(sym_clauses)}) | enc={enc_s:.2f}s"
    )

    # --- BCP Study ---
    t_bcp = time.monotonic()
    bcp = FastBCP2(total_vars, all_clauses)
    base_conf, base_prop = bcp.propagate([])
    print(f"[BCP Base] conflict={base_conf}, propagated={base_prop} (init={time.monotonic()-t_bcp:.2f}s)")

    # 1. Rank ALL sgn variables
    sgn_scores = []
    sgn_unit_conflicts = []
    for (e, f), v in sorted(enc.sgn_var.items()):
        cp, ap = bcp.propagate([v])
        cn, an = bcp.propagate([-v])
        if cp or cn:
            sgn_unit_conflicts.append((v, cp, ap, cn, an))
        score_min = min(ap, an)
        score_sum = ap + an
        sgn_scores.append((score_min, score_sum, ap, an, cp, cn, v, (e, f)))
    sgn_scores.sort(key=lambda x: (x[0], x[1]), reverse=True)

    print(f"\n[Top 10 sgn variables by BCP min(prop+, prop-)] (unit conflicts: {len(sgn_unit_conflicts)}):")
    for sc_min, sc_sum, ap, an, cp, cn, v, (e, f) in sgn_scores[:10]:
        print(
            f"  {describe_var(G, enc, v):28s} | +1: {ap:5d} (conf={str(cp):5s}) | "
            f"-1: {an:5d} (conf={str(cn):5s}) | min={sc_min:5d} sum={sc_sum:5d}"
        )

    # 2. Rank a broad sample of ord variables (all ord vars where e is adjacent to deg-3 or bridge/central, up to 200)
    deg3_edges = set()
    for u in range(G.n):
        if len(G.incident[u]) >= 3:
            deg3_edges.update(G.incident[u])
    ord_candidates = []
    for (e, f, g), v in sorted(enc.ord_var.items()):
        if (e in deg3_edges) or (f in deg3_edges and g in deg3_edges):
            ord_candidates.append((v, (e, f, g)))
    # Cap at 200 evenly spaced if large
    if len(ord_candidates) > 200:
        step = len(ord_candidates) / 200.0
        ord_candidates = [ord_candidates[int(i * step)] for i in range(200)]

    ord_scores = []
    ord_unit_conflicts = []
    for v, (e, f, g) in ord_candidates:
        cp, ap = bcp.propagate([v])
        cn, an = bcp.propagate([-v])
        if cp or cn:
            ord_unit_conflicts.append((v, cp, ap, cn, an))
        ord_scores.append((min(ap, an), ap + an, ap, an, cp, cn, v, (e, f, g)))
    ord_scores.sort(key=lambda x: (x[0], x[1]), reverse=True)

    print(f"\n[Top 8 ord variables by BCP (sampled {len(ord_candidates)} deg3-related ord vars)] (unit conflicts: {len(ord_unit_conflicts)}):")
    for sc_min, sc_sum, ap, an, cp, cn, v, (e, f, g) in ord_scores[:8]:
        print(
            f"  {describe_var(G, enc, v):28s} | +1: {ap:5d} (conf={str(cp):5s}) | "
            f"-1: {an:5d} (conf={str(cn):5s}) | min={sc_min:5d} sum={sc_sum:5d}"
        )

    # 3. Song-style sign-pair collapse scan over top 15 sgn variables
    top_sgn = [x[6] for x in sgn_scores[:15]]
    pair_collapses = []
    best_pair_min = (-1, -1, None)
    for i in range(len(top_sgn)):
        v1 = top_sgn[i]
        for j in range(i + 1, len(top_sgn)):
            v2 = top_sgn[j]
            props = []
            confs = []
            for s1, s2, lbl in ((1, 1, "++"), (1, -1, "+-"), (-1, 1, "-+"), (-1, -1, "--")):
                c, p = bcp.propagate([s1 * v1, s2 * v2])
                props.append(p)
                confs.append((lbl, c, p))
                if c:
                    pair_collapses.append((v1, v2, lbl, p))
            pmin = min(props)
            psum = sum(props)
            if (pmin, psum) > (best_pair_min[0], best_pair_min[1]):
                best_pair_min = (pmin, psum, (v1, v2, confs))

    print(f"\n[Sign-pair BCP scan on top {len(top_sgn)} sgn vars ({len(top_sgn)*(len(top_sgn)-1)//2} pairs x 4 polarities)]:")
    print(f"  Instant BCP collapses found: {len(pair_collapses)}")
    for v1, v2, lbl, p in pair_collapses[:8]:
        print(f"    COLLAPSE ({lbl}): {describe_var(G, enc, v1)} & {describe_var(G, enc, v2)} -> conflict after {p} props")
    if best_pair_min[2] is not None:
        v1, v2, confs = best_pair_min[2]
        c_str = ", ".join(f"{l}:{p}{'*' if c else ''}" for l, c, p in confs)
        print(
            f"  Strongest sgn pair (max min-prop): {describe_var(G, enc, v1)} & {describe_var(G, enc, v2)} | "
            f"[{c_str}]"
        )

    cube_results = []
    if run_cubes:
        # Select top `cube_depth` split variables:
        # Use best sgn pair (if collapses exist, include collapsing pair; else top sgn vars by min-prop,
        # optionally mixing top ord var if it beats sgn significantly)
        split_vars: List[int] = []
        if pair_collapses:
            v1, v2, _, _ = pair_collapses[0]
            split_vars.extend([v1, v2])
        elif best_pair_min[2] is not None:
            v1, v2, _ = best_pair_min[2]
            split_vars.extend([v1, v2])
        for x in sgn_scores:
            if len(split_vars) >= cube_depth:
                break
            if x[6] not in split_vars:
                split_vars.append(x[6])
        # If cube_depth == 3 and best ord var has higher min-prop than 3rd sgn var, consider it
        if cube_depth == 3 and ord_scores and ord_scores[0][0] > sgn_scores[2][0] * 1.2:
            split_vars[2] = ord_scores[0][6]

        split_vars = split_vars[:cube_depth]
        print(
            f"\n[Cube-and-Conquer: {2**len(split_vars)} cubes (depth {len(split_vars)}), "
            f"CaDiCaL -t {timeout_s}, OMP_NUM_THREADS=1]"
        )
        print("  Split vars: " + ", ".join(describe_var(G, enc, v) for v in split_vars))

        for mask in range(1 << len(split_vars)):
            lits = []
            bits = []
            for bit_i, v in enumerate(split_vars):
                is_pos = ((mask >> (len(split_vars) - 1 - bit_i)) & 1) == 0
                lits.append(v if is_pos else -v)
                bits.append("+" if is_pos else "-")
            cube_lbl = "".join(bits)
            c_bcp, p_bcp = bcp.propagate(lits)
            if c_bcp:
                print(
                    f"  Cube {cube_lbl}: BCP_CONFLICT (props={p_bcp}) -> UNSAT in 0.000s (instant BCP!)"
                )
                cube_results.append({
                    "cube": cube_lbl,
                    "bcp_props": p_bcp,
                    "bcp_conf": True,
                    "verdict": "UNSAT",
                    "wall_s": 0.0,
                    "conflicts": 0,
                    "violated_T": None,
                })
                continue

            cnf_p = os.path.join(TMP_DIR, f"{tag}_cube_{cube_lbl}.cnf")
            extra = [(lit,) for lit in lits]
            write_augmented_dimacs(total_vars, all_clauses, extra, cnf_p)
            res = run_cadical(cnf_p, timeout_s=timeout_s, need_model=True)
            viol_T = None
            if res["verdict"] == "SAT":
                full_assign = {v: res["assignment"].get(v, False) for v in range(1, total_vars + 1)}
                viol_list = find_violated_triangles(G, enc, full_assign)
                viol_T = len(viol_list)
            print(
                f"  Cube {cube_lbl}: BCP={p_bcp:5d} | {res['verdict']:7s} "
                f"wall={res['wall_s']:.3f}s proc={res['proc_s']}s "
                f"conf={res['conflicts']} dec={res['decisions']} props={res['propagations']}"
                + (f" | violated_(T)={viol_T}" if viol_T is not None else "")
            )
            sys.stdout.flush()
            cube_results.append({
                "cube": cube_lbl,
                "bcp_props": p_bcp,
                "bcp_conf": False,
                "verdict": res["verdict"],
                "wall_s": res["wall_s"],
                "conflicts": res["conflicts"],
                "violated_T": viol_T,
            })

    return {
        "tag": tag,
        "stats": enc.stats,
        "sym_info": sym_info,
        "total_vars": total_vars,
        "total_clauses": total_clauses,
        "enc_s": enc_s,
        "base_prop": base_prop,
        "top_sgn": sgn_scores[:5],
        "top_ord": ord_scores[:5],
        "pair_collapses": len(pair_collapses),
        "cube_results": cube_results,
    }


def main():
    parser = argparse.ArgumentParser(description="Round 3 R-III sink + Song-style cubes probe")
    parser.add_argument("--skip-phase1", action="store_true", help="Skip Phase 1 calibration")
    parser.add_argument("--no-cubes", action="store_true", help="Only run CNF build + BCP (no CaDiCaL cubes)")
    parser.add_argument("--depth", type=int, default=2, choices=[2, 3], help="Cube depth (2 -> 4 cubes, 3 -> 8 cubes)")
    parser.add_argument("--timeout", type=int, default=30, help="CaDiCaL timeout per cube (max 30s)")
    parser.add_argument("--only", type=str, default="", help="Filter target tag substring")
    args = parser.parse_args()
    assert args.timeout <= 30, "Timeout capped at 30s!"

    if not args.skip_phase1:
        run_phase1_calibration()

    targets = build_target_instances()
    for tag, G, grp in targets:
        if args.only and args.only not in tag:
            continue
        run_target_analysis(
            tag, G, grp, run_cubes=(not args.no_cubes), cube_depth=args.depth, timeout_s=args.timeout
        )


if __name__ == "__main__":
    main()
