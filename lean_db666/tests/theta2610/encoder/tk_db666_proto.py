#!/usr/bin/env python3
"""
Exploratory SAT encoder for Filkovic (2026) local conditions (T) + (K)
(arXiv:2612.01414v1) on simple graphs, calibrated on C6, C4, Theta(3,3,3)
and evaluated on DB(6,6,6).

Generates DIMACS CNF files in /tmp/tk_proto/ and invokes CaDiCaL with
OMP_NUM_THREADS=1 and strict time limits (<= 20s).
"""

import os
import re
import subprocess
import sys
import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple


CADICAL_BIN = "/home/spark/src/cadical-rel-3.1.0/build/cadical"
TMP_DIR = "/tmp/tk_proto"


@dataclass
class Graph:
    name: str
    n: int
    edges: List[Tuple[int, int]]  # directed: (tail, head)
    rotations: Dict[int, List[int]]  # vertex -> CCW cyclic order of incident edge indices
    lps_info: Optional[str] = None

    def __post_init__(self):
        self.m = len(self.edges)
        self.incident: List[List[int]] = [[] for _ in range(self.n)]
        for ei, (u, v) in enumerate(self.edges):
            assert 0 <= u < self.n and 0 <= v < self.n and u != v
            self.incident[u].append(ei)
            self.incident[v].append(ei)
        # Check simple graph
        seen = set()
        for u, v in self.edges:
            key = (min(u, v), max(u, v))
            assert key not in seen, f"Duplicate edge {key}"
            seen.add(key)
        # Fill default rotations for deg <= 2 vertices
        for u in range(self.n):
            if u not in self.rotations:
                assert len(self.incident[u]) <= 2, f"Missing rotation at vertex {u} (deg={len(self.incident[u])})"
                self.rotations[u] = list(self.incident[u])
            else:
                assert sorted(self.rotations[u]) == sorted(self.incident[u]), (
                    f"Invalid rotation at vertex {u}: {self.rotations[u]} vs {self.incident[u]}"
                )
        # Precompute independence
        self.indep: List[List[int]] = [[] for _ in range(self.m)]
        self.is_indep: List[List[bool]] = [[False] * self.m for _ in range(self.m)]
        for e in range(self.m):
            u1, v1 = self.edges[e]
            for f in range(self.m):
                u2, v2 = self.edges[f]
                if u1 != u2 and u1 != v2 and v1 != u2 and v1 != v2:
                    self.indep[e].append(f)
                    self.is_indep[e][f] = True

    def disjoint_pair_count(self) -> int:
        return sum(len(self.indep[e]) for e in range(self.m)) // 2


# ---------------------------------------------------------------------------
# LPS mod-2 parity check (Filkovic 2026, Lemma 3.3)
# ---------------------------------------------------------------------------

def lps_parity_theta(a: int, b: int, c: int, rot_kind: str) -> bool:
    """
    Lemma 3.3(c): For Theta(a, b, c) with rot0 (same cyclic order) or rot1 (opposite),
    thrackleability requires: a*b + b*c + c*a + 1_{rot == rot0} == 0 (mod 2).
    Returns True if allowed, False if forbidden by LPS parity.
    """
    assert rot_kind in ("rot0", "rot1")
    indicator = 1 if rot_kind == "rot0" else 0
    return ((a * b + b * c + c * a + indicator) % 2) == 0


def lps_parity_dumbbell(p: int, q: int, ell: int) -> bool:
    """
    Lemma 3.3(b): For DB(p, q, ell), thrackleability requires p*q == 0 (mod 2).
    Returns True if allowed, False if forbidden by LPS parity.
    """
    return ((p * q) % 2) == 0


def lps_parity_figure_eight(p: int, q: int, rot_kind: str) -> bool:
    """
    Lemma 3.3(a): For figure-eight(p, q) with rot0 (touching) or rot1 (crossing),
    thrackleability requires (p*q - 4) + 1_{rot == rot1} == 0 (mod 2).
    """
    assert rot_kind in ("rot0", "rot1")
    indicator = 1 if rot_kind == "rot1" else 0
    return (((p * q - 4) + indicator) % 2) == 0


# ---------------------------------------------------------------------------
# Graph constructors
# ---------------------------------------------------------------------------

def make_cycle(k: int) -> Graph:
    edges = [(i, (i + 1) % k) for i in range(k)]
    return Graph(name=f"C{k}", n=k, edges=edges, rotations={})


def make_theta(a: int, b: int, c: int, rot_kind: str) -> Graph:
    """
    Theta(a, b, c) with branch vertices 0 and 1, paths oriented 0 -> 1.
    rot0: paths leave 0 and 1 in the SAME cyclic order.
    rot1: paths leave 0 and 1 in OPPOSITE cyclic orders.
    """
    assert a >= 1 and b >= 2 and c >= 2
    assert rot_kind in ("rot0", "rot1")
    edges: List[Tuple[int, int]] = []
    next_v = 2
    path_ends: List[Tuple[int, int]] = []  # (first_edge_at_0, last_edge_at_1)

    for length in (a, b, c):
        if length == 1:
            e_idx = len(edges)
            edges.append((0, 1))
            path_ends.append((e_idx, e_idx))
        else:
            prev = 0
            first_e = len(edges)
            for _ in range(length - 1):
                cur = next_v
                next_v += 1
                edges.append((prev, cur))
                prev = cur
            last_e = len(edges)
            edges.append((prev, 1))
            path_ends.append((first_e, last_e))

    e0_a, e1_a = path_ends[0]
    e0_b, e1_b = path_ends[1]
    e0_c, e1_c = path_ends[2]

    rot0_at_0 = [e0_a, e0_b, e0_c]
    if rot_kind == "rot0":
        rot_at_1 = [e1_a, e1_b, e1_c]
    else:
        rot_at_1 = [e1_a, e1_c, e1_b]

    allowed = lps_parity_theta(a, b, c, rot_kind)
    return Graph(
        name=f"Theta_{a}_{b}_{c}_{rot_kind}",
        n=next_v,
        edges=edges,
        rotations={0: rot0_at_0, 1: rot_at_1},
        lps_info=f"LPS_parity={'ALLOWED' if allowed else 'FORBIDDEN'}",
    )


def make_dumbbell(p: int, q: int, ell: int, rot_kind: str) -> Graph:
    """
    DB(p, q, ell): two disjoint cycles of lengths p and q joined by a path of length ell >= 1.
    Cycle 1: vertices 0..p-1, attachment vertex u = 0.
    Cycle 2: vertices p..p+q-1, attachment vertex v = p.
    Bridge path of length ell from u = 0 to v = p.
    rot0 vs rot1 differ in the cyclic order at vertex v = p.
    """
    assert p >= 3 and q >= 3 and ell >= 1
    assert rot_kind in ("rot0", "rot1")
    edges: List[Tuple[int, int]] = []

    # Cycle 1: 0 -> 1 -> ... -> p-1 -> 0
    for i in range(p):
        edges.append((i, (i + 1) % p))
    c1_out = 0      # (0, 1)
    c1_in = p - 1   # (p-1, 0)

    # Cycle 2: p -> p+1 -> ... -> p+q-1 -> p
    c2_base = len(edges)
    for i in range(q):
        edges.append((p + i, p + ((i + 1) % q)))
    c2_out = c2_base          # (p, p+1)
    c2_in = c2_base + q - 1   # (p+q-1, p)

    # Bridge path from 0 to p of length ell
    next_v = p + q
    if ell == 1:
        b_start = len(edges)
        edges.append((0, p))
        b_end = b_start
    else:
        prev = 0
        b_start = len(edges)
        for _ in range(ell - 1):
            cur = next_v
            next_v += 1
            edges.append((prev, cur))
            prev = cur
        b_end = len(edges)
        edges.append((prev, p))

    rot_u = [c1_out, c1_in, b_start]
    if rot_kind == "rot0":
        rot_v = [c2_out, c2_in, b_end]
    else:
        rot_v = [c2_out, b_end, c2_in]

    allowed = lps_parity_dumbbell(p, q, ell)
    return Graph(
        name=f"DB_{p}_{q}_{ell}_{rot_kind}",
        n=next_v,
        edges=edges,
        rotations={0: rot_u, p: rot_v},
        lps_info=f"LPS_parity={'ALLOWED' if allowed else 'FORBIDDEN'}",
    )


# ---------------------------------------------------------------------------
# CNF Builder and (T) + (K) Encoder
# ---------------------------------------------------------------------------

class CNFBuilder:
    def __init__(self):
        self.num_vars = 0
        self.clauses: List[Tuple[int, ...]] = []

    def new_var(self) -> int:
        self.num_vars += 1
        return self.num_vars

    def add_clause(self, *lits: int) -> None:
        # Filter constants: None is not used; 0 is never passed
        self.clauses.append(lits)

    def add_eq(self, a: int, b: int) -> None:
        self.clauses.append((-a, b))
        self.clauses.append((a, -b))

    def add_and(self, a: int, b: int) -> int:
        z = self.new_var()
        self.clauses.append((-z, a))
        self.clauses.append((-z, b))
        self.clauses.append((z, -a, -b))
        return z

    def add_xor2(self, a: int, b: int) -> int:
        z = self.new_var()
        self.clauses.append((-a, -b, -z))
        self.clauses.append((-a, b, z))
        self.clauses.append((a, -b, z))
        self.clauses.append((a, b, -z))
        return z

    def add_xor_zero(self, lits: List[int]) -> None:
        """Enforce XOR(lits) == 0."""
        k = len(lits)
        if k == 0:
            return
        if k == 1:
            self.clauses.append((-lits[0],))
            return
        if k == 2:
            a, b = lits
            self.clauses.append((-a, b))
            self.clauses.append((a, -b))
            return
        if k == 3:
            a, b, c = lits
            self.clauses.append((-a, -b, -c))
            self.clauses.append((-a, b, c))
            self.clauses.append((a, -b, c))
            self.clauses.append((a, b, -c))
            return
        if k == 4:
            a, b, c, d = lits
            # Forbid odd number of True literals (1 or 3)
            for mask in range(16):
                if bin(mask).count("1") % 2 == 1:
                    cl = []
                    for i, lit in enumerate((a, b, c, d)):
                        cl.append(-lit if (mask >> i) & 1 else lit)
                    self.clauses.append(tuple(cl))
            return
        # For k >= 5, split recursively with a Tseitin variable
        aux = self.add_xor2(lits[0], lits[1])
        self.add_xor_zero([aux] + lits[2:])

    def add_xor_one(self, lits: List[int]) -> None:
        """Enforce XOR(lits) == 1."""
        assert len(lits) >= 1
        self.add_xor_zero([-lits[0]] + lits[1:])

    def write_dimacs(self, path: str) -> None:
        with open(path, "w", encoding="ascii") as f:
            f.write(f"p cnf {self.num_vars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


class TKEncoder:
    """
    Exact, 100% sound CNF encoder of Filkovic (2026) conditions (T) + (K).
    """

    def __init__(self, G: Graph):
        self.G = G
        self.cnf = CNFBuilder()
        # Primary pattern variables:
        # sgn_var[(e, f)] for e < f independent: True iff sgn(e, f) = +1
        self.sgn_var: Dict[Tuple[int, int], int] = {}
        # ord_var[(e, f, g)] for f < g both independent of e: True iff f <_e g
        self.ord_var: Dict[Tuple[int, int, int], int] = {}
        self.stats: Dict[str, int] = {}

    def sgn_lit(self, e: int, f: int) -> int:
        """Literal that is True iff sgn(e, f) = +1."""
        assert self.G.is_indep[e][f]
        if e < f:
            return self.sgn_var[(e, f)]
        return -self.sgn_var[(f, e)]

    def ord_lit(self, e: int, f: int, g: int) -> int:
        """Literal that is True iff f <_e g."""
        assert f != g and self.G.is_indep[e][f] and self.G.is_indep[e][g]
        if f < g:
            return self.ord_var[(e, f, g)]
        return -self.ord_var[(e, g, f)]

    def encode(self) -> CNFBuilder:
        self._alloc_pattern_vars()
        self._encode_linear_orders()
        c_ord = len(self.cnf.clauses)
        v_ord = self.cnf.num_vars

        self._encode_condition_T()
        c_T = len(self.cnf.clauses) - c_ord
        v_T = self.cnf.num_vars - v_ord

        self._encode_condition_K()
        c_K = len(self.cnf.clauses) - c_ord - c_T
        v_K = self.cnf.num_vars - v_ord - v_T

        self.stats = {
            "pattern_vars": len(self.sgn_var) + len(self.ord_var),
            "sgn_vars": len(self.sgn_var),
            "ord_vars": len(self.ord_var),
            "ord_clauses": c_ord,
            "T_aux_vars": v_T,
            "T_clauses": c_T,
            "K_aux_vars": v_K,
            "K_clauses": c_K,
            "total_vars": self.cnf.num_vars,
            "total_clauses": len(self.cnf.clauses),
        }
        return self.cnf

    def _alloc_pattern_vars(self) -> None:
        G = self.G
        for e in range(G.m):
            for f in G.indep[e]:
                if e < f:
                    self.sgn_var[(e, f)] = self.cnf.new_var()
        for e in range(G.m):
            ind = G.indep[e]
            for i in range(len(ind)):
                f = ind[i]
                for j in range(i + 1, len(ind)):
                    g = ind[j]
                    self.ord_var[(e, f, g)] = self.cnf.new_var()

    def _encode_linear_orders(self) -> None:
        """Transitivity of <_e for every edge e (2 clauses per unordered triple)."""
        G = self.G
        for e in range(G.m):
            ind = G.indep[e]
            k = len(ind)
            for i in range(k):
                f = ind[i]
                for j in range(i + 1, k):
                    g = ind[j]
                    o_fg = self.ord_var[(e, f, g)]
                    for l in range(j + 1, k):
                        h = ind[l]
                        o_gh = self.ord_var[(e, g, h)]
                        o_fh = self.ord_var[(e, f, h)]
                        # Forbid f < g < h < f
                        self.cnf.add_clause(-o_fg, -o_gh, o_fh)
                        # Forbid h < g < f < h
                        self.cnf.add_clause(o_fg, o_gh, -o_fh)

    # -----------------------------------------------------------------------
    # Condition (T): Triangles (Definition 2.2 & Section 3.2)
    # -----------------------------------------------------------------------
    def _encode_condition_T(self) -> None:
        G = self.G
        for u in range(G.n):
            inc = G.incident[u]
            deg = len(inc)
            for i in range(deg):
                e1 = inc[i]
                for j in range(i + 1, deg):
                    e2 = inc[j]
                    # r independent of both e1 and e2
                    for r in G.indep[e1]:
                        if G.is_indep[e2][r]:
                            self._encode_triangle(u, e1, e2, r)

    def _encode_triangle(self, u: int, e1: int, e2: int, r: int) -> None:
        G = self.G
        tri_edges = (e1, e2, r)
        tri_set = {e1, e2, r}

        # Colour variable c(z) for every vertex z != u
        col_v: Dict[int, int] = {}
        for z in range(G.n):
            if z != u:
                col_v[z] = self.cnf.new_var()

        # Colour variable c(e, f) for every unordered independent pair {e, f} disjoint from {e1, e2, r}
        col_x: Dict[Tuple[int, int], int] = {}
        for e in range(G.m):
            if e in tri_set:
                continue
            for f in G.indep[e]:
                if f > e and f not in tri_set:
                    col_x[(e, f)] = self.cnf.new_var()

        # Precompute m_tau(e, r) = (e1 <_r e) XOR (e2 <_r e) for e in I(r) \ {e1, e2}
        meet_r: Dict[int, int] = {}
        for e in G.indep[r]:
            if e not in tri_set:
                meet_r[e] = self.cnf.add_xor2(self.ord_lit(r, e1, e), self.ord_lit(r, e2, e))

        def meet_lit(e: int, s: int) -> int:
            """Literal that is True iff e meets side s on tau."""
            if s == r:
                return meet_r[e]
            # s is e1 or e2 (incident to u)
            if G.edges[s][0] == u:  # u == t(s)
                return self.ord_lit(s, e, r)
            else:  # u == h(s)
                return self.ord_lit(s, r, e)

        # For each edge e not in {e1, e2, r}, emit tail-referenced equations
        for e in range(G.m):
            if e in tri_set:
                continue
            te, he = G.edges[e]
            c_ref = col_v[te] if te != u else self.cnf.new_var()

            # Sides of tau independent of e
            sides_indep = [s for s in tri_edges if G.is_indep[e][s]]
            side_meet_lits = [(s, meet_lit(e, s)) for s in sides_indep]

            # 1) Equation for head h(e) (if h(e) != u)
            if he != u:
                lits = [c_ref, col_v[he]] + [ml for _, ml in side_meet_lits]
                self.cnf.add_xor_zero(lits)

            # 2) Equation for each crossing f in I(e) \ {e1, e2, r}
            for f in G.indep[e]:
                if f in tri_set:
                    continue
                c_ef = col_x[(e, f)] if e < f else col_x[(f, e)]
                rhs_lits: List[int] = []
                for s, ml in side_meet_lits:
                    # e meets s on tau AND s <_e f
                    o_sf = self.ord_lit(e, s, f)
                    rhs_lits.append(self.cnf.add_and(ml, o_sf))
                self.cnf.add_xor_zero([c_ref, c_ef] + rhs_lits)

    # -----------------------------------------------------------------------
    # Condition (K): Cuts along each edge r (Definition 2.4 & Condition (K))
    # -----------------------------------------------------------------------
    def _encode_condition_K(self) -> None:
        for r in range(self.G.m):
            self._encode_cut(r)

    def _encode_cut(self, r: int) -> None:
        G = self.G
        x, y = G.edges[r]  # tail x, head y

        # Build corner orderings (Stretch 1 at y, Stretch 3 at x):
        # Opposite to rot(v), beginning with the edge preceding r in rot(v).
        def corner_order(v: int) -> Dict[int, int]:
            rot = G.rotations[v]
            idx = rot.index(r)
            # Edges other than r in reverse cyclic order starting just before r
            k = len(rot)
            order = {}
            pos = 0
            for step in range(1, k):
                e = rot[(idx - step) % k]
                order[e] = pos
                pos += 1
            return order

        corner_y = corner_order(y)  # Stretch 1
        corner_x = corner_order(x)  # Stretch 3

        def leg_on_left_lit(e: int, z: int) -> int:
            """For e in I(r) with endpoint z, literal True iff E(e, z) is on left side of r (Stretch 0)."""
            s_er = self.sgn_lit(e, r)
            if G.edges[e][0] == z:  # z == t(e)
                return s_er
            else:  # z == h(e)
                return -s_er

        # Cache linear precedence P <_r Q for leg ends P = (e, z), Q = (f, w).
        # Value is either bool (constant) or int (CNF literal).
        prec_cache: Dict[Tuple[Tuple[int, int], Tuple[int, int]], object] = {}

        def prec(P: Tuple[int, int], Q: Tuple[int, int]):
            """Returns bool or CNF literal for P <_r Q (strict linear order along stretches 0,1,2,3)."""
            assert P != Q
            if P > Q:
                res = prec(Q, P)
                return (not res) if isinstance(res, bool) else -res
            key = (P, Q)
            if key in prec_cache:
                return prec_cache[key]

            e, z = P
            f, w = Q
            e_adj_y = e in corner_y
            e_adj_x = e in corner_x
            f_adj_y = f in corner_y
            f_adj_x = f in corner_x
            e_ind = not (e_adj_y or e_adj_x)
            f_ind = not (f_adj_y or f_adj_x)

            if not e_ind and not f_ind:
                sP = 1 if e_adj_y else 3
                sQ = 1 if f_adj_y else 3
                if sP != sQ:
                    res = sP < sQ
                elif sP == 1:
                    res = corner_y[e] < corner_y[f]
                else:
                    res = corner_x[e] < corner_x[f]
            elif not e_ind and f_ind:
                # P is at corner y (stretch 1) or x (stretch 3); Q is stretch 0 (left) or 2 (right)
                if e_adj_x:
                    res = False  # stretch 3 > stretch 0, 2
                else:
                    # stretch 1 < stretch 2 (right), > stretch 0 (left)
                    res = -leg_on_left_lit(f, w)
            elif e_ind and not f_ind:
                if f_adj_x:
                    res = True  # stretch 0, 2 < stretch 3
                else:
                    # stretch 0 (left) < stretch 1 < stretch 2 (right)
                    res = leg_on_left_lit(e, z)
            else:
                # Both independent of r
                Lp = leg_on_left_lit(e, z)
                Lq = leg_on_left_lit(f, w)
                if e == f:
                    # Two ends of same edge are on opposite sides: P < Q iff P is on left
                    res = Lp
                else:
                    O = self.ord_lit(r, e, f)  # e <_r f
                    p = self.cnf.new_var()
                    # Lp=1, Lq=0 => p=1
                    self.cnf.add_clause(-Lp, Lq, p)
                    # Lp=0, Lq=1 => p=0
                    self.cnf.add_clause(Lp, -Lq, -p)
                    # Lp=1, Lq=1, O=1 => p=1
                    self.cnf.add_clause(-Lp, -Lq, -O, p)
                    # Lp=1, Lq=1, O=0 => p=0
                    self.cnf.add_clause(-Lp, -Lq, O, -p)
                    # Lp=0, Lq=0, O=0 => p=1
                    self.cnf.add_clause(Lp, Lq, O, p)
                    # Lp=0, Lq=0, O=1 => p=0
                    self.cnf.add_clause(Lp, Lq, -O, -p)
                    res = p

            prec_cache[key] = res
            return res

        def in_arc(X: Tuple[int, int], P: Tuple[int, int], Q: Tuple[int, int]):
            """
            Returns bool or CNF literal for X in (P, Q) in cyclic order on dD.
            Uses exact identity: X in (P, Q) iff [P < Q] XOR [Q < X] XOR [X < P] == 1.
            """
            vals = [prec(P, Q), prec(Q, X), prec(X, P)]
            parity = 1  # target XOR = 1
            lits: List[int] = []
            for v in vals:
                if isinstance(v, bool):
                    if v:
                        parity ^= 1
                else:
                    lits.append(v)
            if not lits:
                # Need 0 == parity -> True iff parity == 0
                return parity == 0
            if len(lits) == 1:
                return lits[0] if parity == 1 else -lits[0]
            if len(lits) == 2:
                z = self.cnf.add_xor2(lits[0], lits[1])
                return z if parity == 1 else -z
            # len(lits) == 3
            t = self.cnf.add_xor2(lits[0], lits[1])
            z = self.cnf.add_xor2(t, lits[2])
            return z if parity == 1 else -z

        # --- (K1): Rotational order at every vertex z not in {x, y} ---
        for z in range(G.n):
            if z == x or z == y:
                continue
            rot = G.rotations[z]
            d = len(rot)
            if d < 3:
                continue
            for i in range(d):
                for j in range(i + 1, d):
                    for k in range(j + 1, d):
                        a, b, c = rot[i], rot[j], rot[k]
                        # a, b, c occur in this cyclic order in rot(z)
                        # Require E(b, z) in (E(a, z), E(c, z))
                        Pa, Pb, Pc = (a, z), (b, z), (c, z)
                        vals = [prec(Pa, Pc), prec(Pc, Pb), prec(Pb, Pa)]
                        parity = 1
                        lits: List[int] = []
                        for v in vals:
                            if isinstance(v, bool):
                                if v:
                                    parity ^= 1
                            else:
                                lits.append(v)
                        if not lits:
                            if parity != 0:
                                # Unsatisfiable constant!
                                self.cnf.add_clause()
                        elif parity == 1:
                            self.cnf.add_xor_one(lits)
                        else:
                            self.cnf.add_xor_zero(lits)

        # --- (K2): Signed crossings of leg-pairs at distinct vertices z < w not in {x, y} ---
        def meets_leg_lit(f: int, e: int, z: int):
            """
            Returns True (constant) or CNF literal for: f (in I(e)) meets the leg of e attached to z.
            """
            if not G.is_indep[e][r]:
                return True  # e is adjacent to r -> single leg = whole edge e
            if G.edges[e][0] == z:  # z == t(e)
                return self.ord_lit(e, f, r)
            else:  # z == h(e)
                return self.ord_lit(e, r, f)

        verts = [v for v in range(G.n) if v != x and v != y]
        for iz in range(len(verts)):
            z = verts[iz]
            inc_z = G.incident[z]
            if len(inc_z) < 2:
                continue
            for iw in range(iz + 1, len(verts)):
                w = verts[iw]
                inc_w = G.incident[w]
                if len(inc_w) < 2:
                    continue
                for i1 in range(len(inc_z)):
                    e1 = inc_z[i1]
                    for i2 in range(i1 + 1, len(inc_z)):
                        e2 = inc_z[i2]
                        P1, P2 = (e1, z), (e2, z)
                        for j1 in range(len(inc_w)):
                            f1 = inc_w[j1]
                            for j2 in range(j1 + 1, len(inc_w)):
                                f2 = inc_w[j2]
                                Q1, Q2 = (f1, w), (f2, w)
                                self._encode_k2_pair(
                                    r, z, w, e1, e2, f1, f2, P1, P2, Q1, Q2,
                                    in_arc, meets_leg_lit
                                )

    def _encode_k2_pair(
        self, r, z, w, e1, e2, f1, f2, P1, P2, Q1, Q2, in_arc, meets_leg_lit
    ) -> None:
        G = self.G
        # RHS = [Q1 in (P1, P2)] - [Q2 in (P1, P2)]
        b1 = in_arc(Q1, P1, P2)  # bool or int lit
        b2 = in_arc(Q2, P1, P2)  # bool or int lit

        # Build up to 4 terms (act, pos) where:
        # act is True or int lit; pos is int lit (True iff term sign is +1)
        terms: List[Tuple[object, int]] = []
        for e, is_e1 in ((e1, True), (e2, False)):
            # eps_z(e1) = +1 iff e1 directed towards z (h(e1) == z)
            # eps_z(e2) = +1 iff e2 directed away from z (t(e2) == z)
            if is_e1:
                eps_z = 1 if G.edges[e][1] == z else -1
            else:
                eps_z = 1 if G.edges[e][0] == z else -1

            for f, is_f1 in ((f1, True), (f2, False)):
                if not G.is_indep[e][f]:
                    continue
                if is_f1:
                    eps_w = 1 if G.edges[f][1] == w else -1
                else:
                    eps_w = 1 if G.edges[f][0] == w else -1

                m1 = meets_leg_lit(f, e, z)
                m2 = meets_leg_lit(e, f, w)
                if m1 is True and m2 is True:
                    act = True
                elif m1 is True:
                    act = m2
                elif m2 is True:
                    act = m1
                else:
                    act = self.cnf.add_and(m1, m2)

                s_ef = self.sgn_lit(e, f)
                pos = s_ef if (eps_z * eps_w == 1) else -s_ef
                terms.append((act, pos))

        self._encode_signed_sum_eq_diff(terms, b1, b2)

    def _add_clause_with_const(self, lits: List[object]) -> None:
        """Adds a clause where elements may be bool constants or int literals."""
        out: List[int] = []
        for x in lits:
            if isinstance(x, bool):
                if x:
                    return  # tautology
                # False literal dropped
            else:
                out.append(x)
        self.cnf.clauses.append(tuple(out))

    def _encode_rhs_eq_val(self, prefix_lits: List[object], val: int, b1, b2) -> None:
        """Enforce: if all negations of prefix_lits hold (i.e. prefix_lits are FALSE), then b1 - b2 == val."""
        if val not in (-1, 0, 1):
            self._add_clause_with_const(prefix_lits)
            return
        if val == 1:
            # b1 = 1 and b2 = 0
            self._add_clause_with_const(prefix_lits + [b1])
            self._add_clause_with_const(prefix_lits + [not b2 if isinstance(b2, bool) else -b2])
        elif val == -1:
            # b1 = 0 and b2 = 1
            self._add_clause_with_const(prefix_lits + [not b1 if isinstance(b1, bool) else -b1])
            self._add_clause_with_const(prefix_lits + [b2])
        else:  # val == 0 -> b1 == b2
            nb1 = (not b1) if isinstance(b1, bool) else -b1
            nb2 = (not b2) if isinstance(b2, bool) else -b2
            self._add_clause_with_const(prefix_lits + [nb1, b2])
            self._add_clause_with_const(prefix_lits + [b1, nb2])

    def _term_guard_lits(self, act, pos: int, val: int) -> Optional[List[object]]:
        """
        Returns list of literals that are ALL FALSE iff the term equals `val` (-1, 0, +1).
        Returns None if `val` is impossible (e.g. val == 0 when act is constant True).
        """
        if val == 0:
            if act is True:
                return None
            return [act]  # False iff act == False
        elif val == 1:
            if act is True:
                return [-pos]
            return [-act, -pos]  # both False iff act==True and pos==True
        else:  # val == -1
            if act is True:
                return [pos]
            return [-act, pos]  # both False iff act==True and pos==False

    def _encode_signed_sum_eq_diff(self, terms: List[Tuple[object, int]], b1, b2) -> None:
        K = len(terms)
        if K == 0:
            self._encode_rhs_eq_val([], 0, b1, b2)
            return
        if K == 1:
            act, pos = terms[0]
            for v in (-1, 0, 1):
                g = self._term_guard_lits(act, pos, v)
                if g is not None:
                    self._encode_rhs_eq_val(g, v, b1, b2)
            return
        if K == 2:
            (a1, p1), (a2, p2) = terms
            for v1 in (-1, 0, 1):
                g1 = self._term_guard_lits(a1, p1, v1)
                if g1 is None:
                    continue
                for v2 in (-1, 0, 1):
                    g2 = self._term_guard_lits(a2, p2, v2)
                    if g2 is None:
                        continue
                    self._encode_rhs_eq_val(g1 + g2, v1 + v2, b1, b2)
            return

        # K == 3 or K == 4: split into left pair (2 terms) and right group (1 or 2 terms)
        left_terms = terms[:2]
        right_terms = terms[2:]

        def encode_group_onehot(gterms: List[Tuple[object, int]]) -> Dict[int, int]:
            # Map possible sum values -> indicator variable U_s
            possible_vals = set()
            if len(gterms) == 1:
                a1, p1 = gterms[0]
                for v1 in (-1, 0, 1):
                    if self._term_guard_lits(a1, p1, v1) is not None:
                        possible_vals.add(v1)
                u_vars = {s: self.cnf.new_var() for s in sorted(possible_vals)}
                for v1 in (-1, 0, 1):
                    g1 = self._term_guard_lits(a1, p1, v1)
                    if g1 is not None:
                        self._add_clause_with_const(g1 + [u_vars[v1]])
                return u_vars
            else:
                (a1, p1), (a2, p2) = gterms
                for v1 in (-1, 0, 1):
                    if self._term_guard_lits(a1, p1, v1) is None:
                        continue
                    for v2 in (-1, 0, 1):
                        if self._term_guard_lits(a2, p2, v2) is None:
                            continue
                        possible_vals.add(v1 + v2)
                u_vars = {s: self.cnf.new_var() for s in sorted(possible_vals)}
                for v1 in (-1, 0, 1):
                    g1 = self._term_guard_lits(a1, p1, v1)
                    if g1 is None:
                        continue
                    for v2 in (-1, 0, 1):
                        g2 = self._term_guard_lits(a2, p2, v2)
                        if g2 is None:
                            continue
                        self._add_clause_with_const(g1 + g2 + [u_vars[v1 + v2]])
                return u_vars

        U = encode_group_onehot(left_terms)
        V = encode_group_onehot(right_terms)
        for u_val, u_var in U.items():
            for v_val, v_var in V.items():
                self._encode_rhs_eq_val([-u_var, -v_var], u_val + v_val, b1, b2)


# ---------------------------------------------------------------------------
# Independent Direct Verifier for SAT models (soundness cross-check)
# ---------------------------------------------------------------------------

def gf2_system_consistent(num_vars: int, equations: List[Tuple[List[int], int]]) -> bool:
    """Checks if a linear system over F_2 (list of (var_indices, rhs)) has a solution."""
    basis: Dict[int, int] = {}  # pivot_bit -> row_mask (bit num_vars is rhs)
    rhs_bit = 1 << num_vars
    for vlist, rhs in equations:
        row = rhs_bit if (rhs & 1) else 0
        for v in vlist:
            row ^= (1 << v)
        while True:
            var_part = row & (rhs_bit - 1)
            if var_part == 0:
                if row & rhs_bit:
                    return False
                break
            piv = var_part.bit_length() - 1
            if piv in basis:
                row ^= basis[piv]
            else:
                basis[piv] = row
                break
    return True


def verify_model_directly(G: Graph, enc: TKEncoder, assignment: Dict[int, bool]) -> Tuple[bool, str]:
    """
    Independently verifies that the pattern extracted from a SAT assignment satisfies
    linear orders, (T), (K1), and (K2) directly from Filkovic's mathematical definitions.
    """
    # Extract signs and orders
    sgn = {}
    for (e, f), var in enc.sgn_var.items():
        val = 1 if assignment[var] else -1
        sgn[(e, f)] = val
        sgn[(f, e)] = -val

    # Extract linear order rank along each edge
    rank: List[Dict[int, int]] = [{} for _ in range(G.m)]
    for e in range(G.m):
        ind = G.indep[e]
        # Verify transitivity and compute rank
        lt = {}
        for i in range(len(ind)):
            f = ind[i]
            for j in range(i + 1, len(ind)):
                g = ind[j]
                v = assignment[enc.ord_var[(e, f, g)]]
                lt[(f, g)] = v
                lt[(g, f)] = not v
        for f in ind:
            for g in ind:
                if f == g:
                    continue
                for h in ind:
                    if h == f or h == g:
                        continue
                    if lt[(f, g)] and lt[(g, h)] and not lt[(f, h)]:
                        return False, f"Transitivity failed on edge {e}: {f},{g},{h}"
        for f in ind:
            rank[e][f] = sum(1 for g in ind if g != f and lt[(g, f)])

    # Check (T) directly via F_2 Gaussian elimination for every triangle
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
                        # Ordered list of coloured points on e: (pos, var_id)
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
                            pos1, v1 = pts[idx_p]
                            pos2, v2 = pts[idx_p + 1]
                            cnt = sum(1 for mp in meeting_positions if pos1 < mp < pos2)
                            eqs.append(([v1, v2], cnt % 2))
                    if not gf2_system_consistent(nxt, eqs):
                        return False, f"Condition (T) failed on triangle ({u}; {e1}, {e2}; {r})"

    # Check (K1) and (K2) directly for every edge r
    for r in range(G.m):
        x, y = G.edges[r]
        # Build explicit cyclic list of leg ends
        left_ends = []
        right_ends = []
        for e in sorted(G.indep[r], key=lambda ee: rank[r][ee]):
            te, he = G.edges[e]
            if sgn[(e, r)] == 1:
                left_ends.append((e, te))
                right_ends.append((e, he))
            else:
                left_ends.append((e, he))
                right_ends.append((e, te))
        right_ends.reverse()

        def corner_list(v):
            rot = G.rotations[v]
            idx = rot.index(r)
            out = []
            for step in range(1, len(rot)):
                e = rot[(idx - step) % len(rot)]
                other = G.edges[e][1] if G.edges[e][0] == v else G.edges[e][0]
                out.append((e, other))
            return out

        cyc = left_ends + corner_list(y) + right_ends + corner_list(x)
        pos = {leg: i for i, leg in enumerate(cyc)}

        def in_arc_dir(X, P, Q):
            px, pp, pq = pos[X], pos[P], pos[Q]
            if pp < pq:
                return pp < px < pq
            return px > pp or px < pq

        # (K1)
        for z in range(G.n):
            if z == x or z == y:
                continue
            rot = G.rotations[z]
            d = len(rot)
            for i in range(d):
                for j in range(i + 1, d):
                    for k in range(j + 1, d):
                        if not in_arc_dir((rot[j], z), (rot[i], z), (rot[k], z)):
                            return False, f"(K1) failed for r={r}, z={z}"

        # (K2)
        def meets_leg_dir(f, e, z):
            if not G.is_indep[e][r]:
                return True
            if G.edges[e][0] == z:
                return rank[e][f] < rank[e][r]
            return rank[e][r] < rank[e][f]

        verts = [v for v in range(G.n) if v != x and v != y]
        for iz in range(len(verts)):
            z = verts[iz]
            for iw in range(iz + 1, len(verts)):
                w = verts[iw]
                inc_z = G.incident[z]
                inc_w = G.incident[w]
                for i1 in range(len(inc_z)):
                    for i2 in range(i1 + 1, len(inc_z)):
                        e1, e2 = inc_z[i1], inc_z[i2]
                        P1, P2 = (e1, z), (e2, z)
                        for j1 in range(len(inc_w)):
                            for j2 in range(j1 + 1, len(inc_w)):
                                f1, f2 = inc_w[j1], inc_w[j2]
                                Q1, Q2 = (f1, w), (f2, w)
                                rhs = int(in_arc_dir(Q1, P1, P2)) - int(in_arc_dir(Q2, P1, P2))
                                lhs = 0
                                for e, is_e1 in ((e1, True), (e2, False)):
                                    eps_z = (1 if G.edges[e][1] == z else -1) if is_e1 else (1 if G.edges[e][0] == z else -1)
                                    for f, is_f1 in ((f1, True), (f2, False)):
                                        if not G.is_indep[e][f]:
                                            continue
                                        if meets_leg_dir(f, e, z) and meets_leg_dir(e, f, w):
                                            eps_w = (1 if G.edges[f][1] == w else -1) if is_f1 else (1 if G.edges[f][0] == w else -1)
                                            lhs += eps_z * eps_w * sgn[(e, f)]
                                if lhs != rhs:
                                    return False, f"(K2) failed for r={r}, z={z}, w={w}: lhs={lhs} != rhs={rhs}"

    return True, "OK (all linear orders, (T), (K1), (K2) verified directly)"


# ---------------------------------------------------------------------------
# CaDiCaL Runner
# ---------------------------------------------------------------------------

def run_cadical(cnf_path: str, timeout_s: int = 20, need_model: bool = False) -> Dict[str, object]:
    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = "1"
    cmd = [CADICAL_BIN, "--no-factor", "-t", str(timeout_s)]
    if not need_model:
        cmd.append("-n")
    cmd.append(cnf_path)

    t0 = time.monotonic()
    proc = subprocess.run(
        cmd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=timeout_s + 15,
    )
    wall = time.monotonic() - t0
    out = proc.stdout

    # Parse verdict
    verdict = "UNKNOWN"
    if "s SATISFIABLE" in out:
        verdict = "SAT"
    elif "s UNSATISFIABLE" in out:
        verdict = "UNSAT"
    elif "s UNKNOWN" in out:
        verdict = "TIMEOUT"

    def grab_int(pattern: str) -> Optional[int]:
        m = re.search(pattern, out)
        return int(m.group(1)) if m else None

    def grab_float(pattern: str) -> Optional[float]:
        m = re.search(pattern, out)
        return float(m.group(1)) if m else None

    conflicts = grab_int(r"c\s+conflicts:\s+(\d+)")
    decisions = grab_int(r"c\s+decisions:\s+(\d+)")
    propagations = grab_int(r"c\s+propagations:\s+(\d+)")
    proc_time = grab_float(r"c\s+total process time since initialization:\s+([0-9.]+)\s+seconds")

    assignment: Dict[int, bool] = {}
    if need_model and verdict == "SAT":
        for line in out.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    lit = int(tok)
                    if lit == 0:
                        continue
                    assignment[abs(lit)] = lit > 0

    return {
        "verdict": verdict,
        "exit_code": proc.returncode,
        "wall_s": wall,
        "proc_s": proc_time,
        "conflicts": conflicts,
        "decisions": decisions,
        "propagations": propagations,
        "assignment": assignment,
        "log": out,
    }


def evaluate_graph(G: Graph, timeout_s: int = 20, verify_sat: bool = False) -> Dict[str, object]:
    os.makedirs(TMP_DIR, exist_ok=True)
    t0 = time.monotonic()
    enc = TKEncoder(G)
    cnf = enc.encode()
    enc_s = time.monotonic() - t0

    cnf_path = os.path.join(TMP_DIR, f"{G.name}.cnf")
    log_path = os.path.join(TMP_DIR, f"{G.name}.log")
    cnf.write_dimacs(cnf_path)

    res = run_cadical(cnf_path, timeout_s=timeout_s, need_model=verify_sat)
    with open(log_path, "w", encoding="utf-8") as f:
        f.write(res["log"])

    verify_msg = None
    if verify_sat and res["verdict"] == "SAT":
        ok, msg = verify_model_directly(G, enc, res["assignment"])
        verify_msg = msg
        if not ok:
            raise RuntimeError(f"SOUNDNESS FAILURE on {G.name}: {msg}")

    print(
        f"[{G.name}] n={G.n} m={G.m} disj={G.disjoint_pair_count()} "
        f"{G.lps_info or ''} | "
        f"vars={enc.stats['total_vars']} (pat={enc.stats['pattern_vars']}: "
        f"sgn={enc.stats['sgn_vars']}, ord={enc.stats['ord_vars']}; "
        f"T_aux={enc.stats['T_aux_vars']}, K_aux={enc.stats['K_aux_vars']}) "
        f"clauses={enc.stats['total_clauses']} "
        f"(ord={enc.stats['ord_clauses']}, T={enc.stats['T_clauses']}, K={enc.stats['K_clauses']}) "
        f"enc={enc_s:.2f}s | "
        f"CaDiCaL: {res['verdict']} wall={res['wall_s']:.3f}s proc={res['proc_s']}s "
        f"conflicts={res['conflicts']} decisions={res['decisions']} propagations={res['propagations']}"
    )
    if verify_msg:
        print(f"    -> Direct verification: {verify_msg}")
    return {"graph": G.name, "stats": enc.stats, "enc_s": enc_s, "solver": res, "verify": verify_msg}


def main():
    print("=== Phase 1: Mandatory Soundness Calibration ===")
    c6 = make_cycle(6)
    r_c6 = evaluate_graph(c6, timeout_s=20, verify_sat=True)
    assert r_c6["solver"]["verdict"] == "SAT", "C6 MUST be SAT!"

    c4 = make_cycle(4)
    r_c4 = evaluate_graph(c4, timeout_s=20, verify_sat=False)
    assert r_c4["solver"]["verdict"] == "UNSAT", "C4 MUST be UNSAT!"

    # Theta(3,3,3) = DB(6,6,-3): rot0 is LPS-allowed, rot1 is LPS-forbidden
    for rk in ("rot0", "rot1"):
        th = make_theta(3, 3, 3, rk)
        r_th = evaluate_graph(th, timeout_s=20, verify_sat=False)
        assert r_th["solver"]["verdict"] == "UNSAT", f"Theta(3,3,3) {rk} MUST be UNSAT!"

    print("\n=== Phase 2: Fire Test on DB(6,6,6) (2 rotation classes, max 20s each) ===")
    for rk in ("rot0", "rot1"):
        db = make_dumbbell(6, 6, 6, rk)
        evaluate_graph(db, timeout_s=20, verify_sat=False)


if __name__ == "__main__":
    main()
