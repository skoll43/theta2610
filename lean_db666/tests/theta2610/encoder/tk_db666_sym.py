#!/usr/bin/env python3
"""
Exact order-16 symmetry breaking and cube-and-conquer probe for Filkovic (2026)
local conditions (T) + (K) (arXiv:2612.01414) on DB(6,6,6).

Imports the exact TKEncoder from tk_db666_proto.py without modifying it.
All temporary CNF/log files are written to /tmp/tk_proto/.
CaDiCaL is strictly capped at <= 15s with OMP_NUM_THREADS=1 (max 8 probes).
"""

import argparse
import os
import sys
import time
from collections import deque
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple

# Ensure we can import tk_db666_proto from the same directory
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from tk_db666_proto import (  # noqa: E402
    CADICAL_BIN,
    TMP_DIR,
    CNFBuilder,
    Graph,
    TKEncoder,
    make_cycle,
    make_dumbbell,
    run_cadical,
    verify_model_directly,
)


# ---------------------------------------------------------------------------
# Exact Group Action: Aut(G) x C_2 on (sgn, <_e, rot)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SymElement:
    name: str
    v_perm: Tuple[int, ...]       # old vertex -> new vertex
    e_perm: Tuple[int, ...]       # old edge -> new edge
    e_flip: Tuple[int, ...]       # +1 if orientation preserved, -1 if reversed
    eps: int                      # +1 orientation-preserving on S^2, -1 reflection

    def key(self) -> Tuple[Tuple[int, ...], int]:
        return (self.v_perm, self.eps)


def build_sym_element(G: Graph, name: str, v_perm: Sequence[int], eps: int) -> SymElement:
    assert len(v_perm) == G.n
    assert sorted(v_perm) == list(range(G.n)), f"Not a bijection: {v_perm}"
    assert eps in (1, -1)

    edge_lookup: Dict[Tuple[int, int], Tuple[int, int]] = {}
    for ei, (u, v) in enumerate(G.edges):
        edge_lookup[(u, v)] = (ei, 1)
        edge_lookup[(v, u)] = (ei, -1)

    e_perm = []
    e_flip = []
    for u, v in G.edges:
        nu, nv = v_perm[u], v_perm[v]
        assert (nu, nv) in edge_lookup, f"Not an automorphism on edge ({u},{v}) -> ({nu},{nv})"
        nei, fl = edge_lookup[(nu, nv)]
        e_perm.append(nei)
        e_flip.append(fl)

    return SymElement(
        name=name,
        v_perm=tuple(v_perm),
        e_perm=tuple(e_perm),
        e_flip=tuple(e_flip),
        eps=eps,
    )


def compose_sym(G: Graph, a: SymElement, b: SymElement, name: str = "") -> SymElement:
    """Returns a o b (apply b first, then a)."""
    v_perm = [a.v_perm[b.v_perm[v]] for v in range(G.n)]
    return build_sym_element(G, name, v_perm, a.eps * b.eps)


def act_on_rotation(G: Graph, g: SymElement, rots: Dict[int, Tuple[int, ...]]) -> Dict[int, Tuple[int, ...]]:
    """
    Canonical cyclic rotation image under g = (phi, eps).
    Each cyclic order is normalized to start at its minimum edge index.
    """
    out: Dict[int, Tuple[int, ...]] = {}
    for v, cyc in rots.items():
        nv = g.v_perm[v]
        mapped = [g.e_perm[e] for e in cyc]
        if g.eps == -1:
            mapped.reverse()
        m_idx = mapped.index(min(mapped))
        out[nv] = tuple(mapped[m_idx:] + mapped[:m_idx])
    return out


def canonical_rot_key(rots: Dict[int, Tuple[int, ...]]) -> Tuple[Tuple[int, Tuple[int, ...]], ...]:
    items = []
    for v in sorted(rots.keys()):
        cyc = list(rots[v])
        m_idx = cyc.index(min(cyc))
        items.append((v, tuple(cyc[m_idx:] + cyc[:m_idx])))
    return tuple(items)


def act_on_lit(enc: TKEncoder, g: SymElement, lit: int) -> int:
    """
    Computes the image literal g(lit) for any primary pattern literal (sgn or ord).
    If pattern P satisfies lit, then transformed pattern g(P) satisfies g(lit).
    """
    var = abs(lit)
    sign = 1 if lit > 0 else -1

    if not hasattr(enc, "_var_to_desc"):
        v2d: Dict[int, Tuple] = {}
        for (e, f), v in enc.sgn_var.items():
            v2d[v] = ("sgn", e, f)
        for (e, f, h), v in enc.ord_var.items():
            v2d[v] = ("ord", e, f, h)
        enc._var_to_desc = v2d  # type: ignore[attr-defined]

    desc = enc._var_to_desc[var]  # type: ignore[attr-defined]
    if desc[0] == "sgn":
        _, e, f = desc
        ne, nf = g.e_perm[e], g.e_perm[f]
        flip = g.eps * g.e_flip[e] * g.e_flip[f]
        base_lit = enc.sgn_lit(ne, nf)
        return (sign * flip) * base_lit
    else:
        _, e, f, h = desc
        ne, nf, nh = g.e_perm[e], g.e_perm[f], g.e_perm[h]
        base_lit = enc.ord_lit(ne, nf, nh)
        return (sign * g.e_flip[e]) * base_lit


def build_db666_sym_group(G: Graph) -> List[SymElement]:
    """
    Constructs the full group Aut(DB(6,6,6)) x C_2 of order 16 from generators:
      r1 : invert Cycle 1 (0 fixed, 1<->5, 2<->4, 3 fixed)
      r2 : invert Cycle 2 (6 fixed, 7<->11, 8<->10, 9 fixed)
      s  : swap Cycle 1 <-> Cycle 2 and reverse bridge (12<->16, 13<->15, 14 fixed)
      rho: global reflection of S^2 (v_perm = id, eps = -1)
    """
    assert G.n == 17 and G.m == 18

    id_perm = list(range(G.n))

    r1_perm = list(range(G.n))
    for i in range(1, 6):
        r1_perm[i] = 6 - i

    r2_perm = list(range(G.n))
    for i in range(1, 6):
        r2_perm[6 + i] = 6 + (6 - i)

    s_perm = list(range(G.n))
    for i in range(6):
        s_perm[i] = 6 + i
        s_perm[6 + i] = i
    s_perm[12], s_perm[16] = 16, 12
    s_perm[13], s_perm[15] = 15, 13
    s_perm[14] = 14

    gens = [
        build_sym_element(G, "r1", r1_perm, +1),
        build_sym_element(G, "r2", r2_perm, +1),
        build_sym_element(G, "s", s_perm, +1),
        build_sym_element(G, "rho", id_perm, -1),
    ]

    ident = build_sym_element(G, "id", id_perm, +1)
    elems: Dict[Tuple[Tuple[int, ...], int], SymElement] = {ident.key(): ident}
    queue = deque([ident])

    while queue:
        cur = queue.popleft()
        for gen in gens:
            nxt_name = gen.name if cur.name == "id" else f"{gen.name}*{cur.name}"
            nxt = compose_sym(G, gen, cur, nxt_name)
            if nxt.key() not in elems:
                elems[nxt.key()] = nxt
                queue.append(nxt)

    group = list(elems.values())
    assert len(group) == 16, f"Expected group of order 16, got {len(group)}"
    return group


def describe_var(G: Graph, enc: TKEncoder, var: int) -> str:
    if not hasattr(enc, "_var_to_desc"):
        act_on_lit(enc, build_sym_element(G, "id", list(range(G.n)), 1), var)
    desc = enc._var_to_desc[var]  # type: ignore[attr-defined]
    if desc[0] == "sgn":
        _, e, f = desc
        return f"sgn(e{e}{G.edges[e]}, e{f}{G.edges[f]})"
    else:
        _, e, f, h = desc
        return f"ord(e{e}: e{f} < e{h})"


def verify_action_on_c6() -> None:
    """
    Soundness cross-check of act_on_lit on a real SAT model of C6:
    applies the full D_6 x C_2 group (order 24) to a verified C6 SAT model
    and checks every transformed model with verify_model_directly().
    """
    G = make_cycle(6)
    enc = TKEncoder(G)
    cnf = enc.encode()
    os.makedirs(TMP_DIR, exist_ok=True)
    cnf_path = os.path.join(TMP_DIR, "sym_check_C6.cnf")
    cnf.write_dimacs(cnf_path)
    res = run_cadical(cnf_path, timeout_s=10, need_model=True)
    assert res["verdict"] == "SAT"
    base_assign = res["assignment"]
    ok, msg = verify_model_directly(G, enc, base_assign)
    assert ok, msg

    rot_perm = [(i + 1) % 6 for i in range(6)]
    rev_perm = [(-i) % 6 for i in range(6)]
    id_perm = list(range(6))
    gens = [
        build_sym_element(G, "rot", rot_perm, +1),
        build_sym_element(G, "rev", rev_perm, +1),
        build_sym_element(G, "rho", id_perm, -1),
    ]
    ident = build_sym_element(G, "id", id_perm, +1)
    elems = {ident.key(): ident}
    q = deque([ident])
    while q:
        cur = q.popleft()
        for gen in gens:
            nxt = compose_sym(G, gen, cur, f"{gen.name}*{cur.name}")
            if nxt.key() not in elems:
                elems[nxt.key()] = nxt
                q.append(nxt)
    assert len(elems) == 24

    all_pat_vars = list(enc.sgn_var.values()) + list(enc.ord_var.values())
    for g in elems.values():
        new_assign: Dict[int, bool] = {}
        for v in all_pat_vars:
            img_lit = act_on_lit(enc, g, v)
            val = base_assign[v]
            if img_lit > 0:
                new_assign[img_lit] = val
            else:
                new_assign[-img_lit] = not val
        ok_g, msg_g = verify_model_directly(G, enc, new_assign)
        assert ok_g, f"Group action failed on C6 for {g.name}: {msg_g}"
    print("[Soundness Check] C6 D_6 x C_2 (order 24): ALL 24 transformed models passed verify_model_directly().")


# ---------------------------------------------------------------------------
# Stabilizer Orbit Enumeration & 100% Sound Symmetry-Breaking Clauses
# ---------------------------------------------------------------------------

def analyze_db666_symmetry(G: Graph, enc: TKEncoder):
    group = build_db666_sym_group(G)

    deg3_rots = {v: tuple(G.rotations[v]) for v in range(G.n) if len(G.incident[v]) >= 3}
    rot0_key = canonical_rot_key(deg3_rots)

    orbit_rots: Dict[Tuple, List[str]] = {}
    stabilizer: List[SymElement] = []

    for g in group:
        img_rot = act_on_rotation(G, g, deg3_rots)
        rk = canonical_rot_key(img_rot)
        orbit_rots.setdefault(rk, []).append(g.name)
        if rk == rot0_key:
            stabilizer.append(g)

    print(f"=== Group Action Analysis on {G.name} ===")
    print(f"|Aut(DB(6,6,6)) x C_2| = {len(group)}")
    print(f"Distinct rotation systems in orbit of rot0 = {len(orbit_rots)} (all 4 possible deg-3 rotations => 1 single orbit!)")
    for idx, (rk, names) in enumerate(orbit_rots.items()):
        print(f"  Rot class {idx}: {rk}  <- {len(names)} elems: {names}")
    print(f"|Stab(rot0)| = {len(stabilizer)}: {[h.name for h in stabilizer]}")
    assert len(orbit_rots) == 4
    assert len(stabilizer) == 4

    all_pat_vars = sorted(list(enc.sgn_var.values()) + list(enc.ord_var.values()))
    self_flipped_by: Dict[str, List[int]] = {h.name: [] for h in stabilizer if h.name != "id"}
    self_fixed_by: Dict[str, List[int]] = {h.name: [] for h in stabilizer if h.name != "id"}

    orbit_sizes: Dict[int, int] = {}
    size1_vars: List[int] = []
    seen_vars: Set[int] = set()
    for v in all_pat_vars:
        for h in stabilizer:
            if h.name == "id":
                continue
            img = act_on_lit(enc, h, v)
            if img == -v:
                self_flipped_by[h.name].append(v)
            elif img == v:
                self_fixed_by[h.name].append(v)
        if v not in seen_vars:
            orb = {abs(act_on_lit(enc, h, v)) for h in stabilizer}
            seen_vars.update(orb)
            orbit_sizes[len(orb)] = orbit_sizes.get(len(orb), 0) + 1
            if len(orb) == 1:
                size1_vars.append(v)

    print(f"Pattern variable orbits under Stab(rot0) (size -> count of orbits): {orbit_sizes}")
    print(f"Size-1 variable orbits (invariant as singletons up to sign): {[describe_var(G, enc, v) for v in size1_vars]}")
    for h in stabilizer:
        if h.name == "id":
            continue
        fl = self_flipped_by[h.name]
        fx = self_fixed_by[h.name]
        print(f"  h = {h.name:12s} (eps={h.eps:+d}): self-flipped vars={len(fl)}, self-fixed vars={len(fx)}")
        if fl:
            sample = ", ".join(describe_var(G, enc, v) for v in fl[:6])
            print(f"      sample self-flipped: {sample}")

    h_map = {}
    for h in stabilizer:
        if h.name == "id":
            h_map["id"] = h
        elif h.eps == +1 and h.v_perm[0] == 6:
            h_map["h_swap"] = h
        elif h.eps == -1 and h.v_perm[0] == 0:
            h_map["h_ref"] = h
        elif h.eps == -1 and h.v_perm[0] == 6:
            h_map["h_both"] = h
    assert set(h_map.keys()) == {"id", "h_swap", "h_ref", "h_both"}

    hb_flips = self_flipped_by[h_map["h_both"].name]
    print(f"  => After fixing 1 size-1 sign (sgn(e12,e17)=+1), remaining stabilizer is {{id, {h_map['h_both'].name}}}.")
    print(f"  => Self-flipped vars under {h_map['h_both'].name}: {len(hb_flips)} (proves no 2nd unit clause can break it; lex-leader is required).")

    return group, stabilizer, h_map


def build_sound_symbreak_clauses(
    G: Graph,
    enc: TKEncoder,
    h_map: Dict[str, SymElement],
    lex_depth: int = 8,
) -> Tuple[List[Tuple[int, ...]], List[str]]:
    """
    Constructs 100% sound symmetry-breaking clauses for Stab(rot0) of order 4:
      1. Unit clause: sgn(e12, e17) = +1 (kills h_swap and h_ref; leaves {id, h_both}).
      2. Lex-leader constraint for the remaining involution h_both = (s*r1*r2, -1) on
         disjoint pairs (X_i, Y_i = h_both(X_i)), enforcing (X_0,...,X_{k-1}) <=_lex (Y_0,...,Y_{k-1}).
    """
    clauses: List[Tuple[int, ...]] = []
    notes: List[str] = []

    v_b12_17 = enc.sgn_lit(12, 17)
    assert act_on_lit(enc, h_map["h_swap"], v_b12_17) == -v_b12_17
    assert act_on_lit(enc, h_map["h_ref"], v_b12_17) == -v_b12_17
    assert act_on_lit(enc, h_map["h_both"], v_b12_17) == v_b12_17
    clauses.append((v_b12_17,))
    notes.append(f"UNIT: {describe_var(G, enc, abs(v_b12_17))} = +1 (kills h_swap & h_ref)")

    h_both = h_map["h_both"]
    candidate_lits = [
        enc.sgn_lit(12, 14),
        enc.sgn_lit(12, 15),
        enc.sgn_lit(12, 16),
        enc.sgn_lit(13, 15),
        enc.sgn_lit(13, 17),
        enc.sgn_lit(0, 6),
        enc.sgn_lit(0, 14),
        enc.sgn_lit(1, 14),
    ]
    pairs: List[Tuple[int, int]] = []
    used_vars: Set[int] = {abs(v_b12_17)}
    for x in candidate_lits:
        y = act_on_lit(enc, h_both, x)
        if abs(x) == abs(y):
            continue
        if abs(x) in used_vars or abs(y) in used_vars:
            continue
        assert act_on_lit(enc, h_both, y) == x
        pairs.append((x, y))
        used_vars.add(abs(x))
        used_vars.add(abs(y))
        if len(pairs) >= lex_depth:
            break

    eq_prev: Optional[int] = None
    for idx, (x, y) in enumerate(pairs):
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

    desc_pairs = [
        f"({describe_var(G, enc, abs(x))} <= {'-' if y < 0 else ''}{describe_var(G, enc, abs(y))})"
        for x, y in pairs[:3]
    ]
    notes.append(f"LEX-LEADER(h_both, k={len(pairs)}): " + "; ".join(desc_pairs) + " ...")
    return clauses, notes


# ---------------------------------------------------------------------------
# Fast Pure-Python Unit Propagation (BCP) Evaluator (0 CaDiCaL cost!)
# ---------------------------------------------------------------------------

class FastBCP:
    def __init__(self, num_vars: int, clauses: Sequence[Tuple[int, ...]]):
        self.num_vars = num_vars
        self.clauses = list(clauses)
        self.occ: Dict[int, List[int]] = {}
        self.unit_lits: List[int] = []
        for ci, cl in enumerate(self.clauses):
            if len(cl) == 1:
                self.unit_lits.append(cl[0])
            for lit in cl:
                self.occ.setdefault(lit, []).append(ci)

    def propagate(self, assumptions: Sequence[int]) -> Tuple[bool, int, int]:
        val: Dict[int, bool] = {}
        clause_sat = [False] * len(self.clauses)
        clause_rem = [len(cl) for cl in self.clauses]
        q: deque = deque()

        def assign(lit: int) -> bool:
            v = abs(lit)
            b = lit > 0
            if v in val:
                return val[v] == b
            val[v] = b
            q.append(lit)
            return True

        for u in self.unit_lits:
            if not assign(u):
                return True, len(val), 0
        for a in assumptions:
            if not assign(a):
                return True, len(val), 0

        while q:
            lit = q.popleft()
            for ci in self.occ.get(lit, ()):
                clause_sat[ci] = True
            for ci in self.occ.get(-lit, ()):
                if clause_sat[ci]:
                    continue
                rem = clause_rem[ci] - 1
                clause_rem[ci] = rem
                if rem == 0:
                    return True, len(val), len(val) - len(assumptions)
                if rem == 1:
                    for x in self.clauses[ci]:
                        vx = abs(x)
                        if vx not in val:
                            if not assign(x):
                                return True, len(val), len(val) - len(assumptions)
                            break

        return False, len(val), max(0, len(val) - len(assumptions))


def write_augmented_dimacs(
    base_num_vars: int,
    base_clauses: Sequence[Tuple[int, ...]],
    extra_clauses: Sequence[Tuple[int, ...]],
    path: str,
) -> None:
    total_clauses = len(base_clauses) + len(extra_clauses)
    with open(path, "w", encoding="ascii") as f:
        f.write(f"p cnf {base_num_vars} {total_clauses}\n")
        for cl in base_clauses:
            f.write(" ".join(str(x) for x in cl) + " 0\n")
        for cl in extra_clauses:
            f.write(" ".join(str(x) for x in cl) + " 0\n")


# ---------------------------------------------------------------------------
# Main Experiment Driver (<= 8 CaDiCaL probes, each <= 15s, OMP_NUM_THREADS=1)
# ---------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser(description="DB(6,6,6) order-16 symmetry breaking & cube-and-conquer probes")
    parser.add_argument("--analyze-only", action="store_true", help="Only run symmetry analysis & BCP (0 CaDiCaL probes)")
    parser.add_argument("--timeout", type=int, default=15, help="Per-probe CaDiCaL timeout in seconds (max 15)")
    args = parser.parse_args()
    assert args.timeout <= 15, "Strict safety cap: timeout must be <= 15s!"

    os.makedirs(TMP_DIR, exist_ok=True)

    # 1. Soundness verification of group action on C6
    verify_action_on_c6()

    # 2. Encode DB(6,6,6) rot0 via exact TKEncoder from tk_db666_proto.py
    t0 = time.monotonic()
    G = make_dumbbell(6, 6, 6, "rot0")
    enc = TKEncoder(G)
    cnf = enc.encode()
    enc_s = time.monotonic() - t0
    print(
        f"\n[Encoded {G.name}] vars={enc.stats['total_vars']} "
        f"(pat={enc.stats['pattern_vars']}: sgn={enc.stats['sgn_vars']}, ord={enc.stats['ord_vars']}) "
        f"clauses={enc.stats['total_clauses']} in {enc_s:.2f}s"
    )

    # 3. Analyze order-16 symmetry group and build 100% sound symmetry-breaking clauses
    _, _, h_map = analyze_db666_symmetry(G, enc)
    sym_clauses, sym_notes = build_sound_symbreak_clauses(G, enc, h_map, lex_depth=8)
    print("\n=== Sound Symmetry-Breaking Clauses Added (Order 16 -> 1) ===")
    for note in sym_notes:
        print(f"  * {note}")
    print(f"  Total sym-break clauses: {len(sym_clauses)} (new total_vars={cnf.num_vars})")

    base_clauses = cnf.clauses + sym_clauses

    # 4. Pure-Python BCP propagation study (0 CaDiCaL calls)
    print("\n=== Unit Propagation (BCP) Study on DB(6,6,6) rot0 + SymBreak ===")
    t_bcp = time.monotonic()
    bcp = FastBCP(cnf.num_vars, base_clauses)
    c0, a0, _ = bcp.propagate([])
    print(f"  Base (0 cube lits): conflict={c0}, propagated={a0} (index build + run: {time.monotonic()-t_bcp:.2f}s)")

    candidates: List[Tuple[str, int]] = [
        ("sgn(e12,e14) [bridge]", enc.sgn_lit(12, 14)),
        ("sgn(e12,e15) [bridge]", enc.sgn_lit(12, 15)),
        ("sgn(e12,e16) [bridge]", enc.sgn_lit(12, 16)),
        ("sgn(e13,e16) [bridge-sym]", enc.sgn_lit(13, 16)),
        ("sgn(e13,e15) [bridge]", enc.sgn_lit(13, 15)),
        ("sgn(e0,e6)   [C1-C2 adj]", enc.sgn_lit(0, 6)),
        ("sgn(e2,e8)   [C1-C2 opp]", enc.sgn_lit(2, 8)),
        ("sgn(e0,e2)   [C1-C1]", enc.sgn_lit(0, 2)),
        ("sgn(e0,e3)   [C1-C1 opp]", enc.sgn_lit(0, 3)),
        ("sgn(e0,e14)  [C1-bridge]", enc.sgn_lit(0, 14)),
        ("sgn(e2,e14)  [C1-bridge]", enc.sgn_lit(2, 14)),
        ("ord(e14: e12<e16)", enc.ord_lit(14, 12, 16)),
        ("ord(e14: e0<e6)", enc.ord_lit(14, 0, 6)),
        ("ord(e12: e14<e17)", enc.ord_lit(12, 14, 17)),
    ]

    for label, lit in candidates:
        cp, ap, _ = bcp.propagate([lit])
        cn, an, _ = bcp.propagate([-lit])
        print(f"  {label:26s} | +1: prop={ap:5d} (conf={str(cp):5s}) | -1: prop={an:5d} (conf={str(cn):5s})")

    if args.analyze_only:
        print("\n[--analyze-only] Skipping CaDiCaL probes.")
        return

    # 5. Run 8 CaDiCaL probes (each <= 15s, OMP_NUM_THREADS=1)
    #   P1: Base rot0 + order-16 SymBreak (0 extra cube vars)
    #   P2..P5: Full depth-2 cube (all 4 leaves) on bridge crossing signs (sgn(e13,e16), sgn(e12,e14))
    #   P6..P7: Depth-3 high-BCP bridge-order cube (sgn(e12,e14)=+1, ord(e12:e14<e17)=+1, ord(e14:e12<e16)=+/-1)
    #   P8: Depth-3 symmetric C6 + bridge sign cube (sgn(e12,e14)=+1, sgn(e0,e6)=+1, sgn(e2,e8)=+1)
    print(f"\n=== CaDiCaL Case-Split Probes (8 probes, -t {args.timeout}, OMP_NUM_THREADS=1) ===")

    v_s13_16 = enc.sgn_lit(13, 16)
    v_s12_14 = enc.sgn_lit(12, 14)
    v_s0_6 = enc.sgn_lit(0, 6)
    v_s2_8 = enc.sgn_lit(2, 8)
    v_o12 = enc.ord_lit(12, 14, 17)
    v_o14 = enc.ord_lit(14, 12, 16)

    probes: List[Tuple[str, List[Tuple[str, int]]]] = [
        ("P1_symbreak_base", []),
        ("P2_sgn2_++", [("sgn(e13,e16)=+1", v_s13_16), ("sgn(e12,e14)=+1", v_s12_14)]),
        ("P3_sgn2_+-", [("sgn(e13,e16)=+1", v_s13_16), ("sgn(e12,e14)=-1", -v_s12_14)]),
        ("P4_sgn2_-+", [("sgn(e13,e16)=-1", -v_s13_16), ("sgn(e12,e14)=+1", v_s12_14)]),
        ("P5_sgn2_--", [("sgn(e13,e16)=-1", -v_s13_16), ("sgn(e12,e14)=-1", -v_s12_14)]),
        ("P6_ord3_+++", [("sgn(e12,e14)=+1", v_s12_14), ("ord(e12:e14<e17)=+1", v_o12), ("ord(e14:e12<e16)=+1", v_o14)]),
        ("P7_ord3_++-", [("sgn(e12,e14)=+1", v_s12_14), ("ord(e12:e14<e17)=+1", v_o12), ("ord(e14:e12<e16)=-1", -v_o14)]),
        ("P8_c6sym3_+++", [("sgn(e12,e14)=+1", v_s12_14), ("sgn(e0,e6)=+1", v_s0_6), ("sgn(e2,e8)=+1", v_s2_8)]),
    ]
    assert len(probes) <= 8

    for pname, fixed in probes:
        extra = [(lit,) for _, lit in fixed]
        cnf_path = os.path.join(TMP_DIR, f"{pname}.cnf")
        log_path = os.path.join(TMP_DIR, f"{pname}.log")
        write_augmented_dimacs(cnf.num_vars, base_clauses, extra, cnf_path)

        c_cube, a_cube, _ = bcp.propagate([lit for _, lit in fixed])

        res = run_cadical(cnf_path, timeout_s=args.timeout, need_model=False)
        with open(log_path, "w", encoding="utf-8") as f:
            f.write(res["log"])

        fixed_str = ", ".join(lbl for lbl, _ in fixed) if fixed else "(only SymBreak)"
        print(
            f"[{pname:15s}] fixed=[{fixed_str}] | BCP={a_cube:4d} (conf={str(c_cube):5s}) | "
            f"verdict={res['verdict']:7s} wall={res['wall_s']:.3f}s proc={res['proc_s']}s "
            f"conflicts={res['conflicts']} decisions={res['decisions']} props={res['propagations']}"
        )
        sys.stdout.flush()


if __name__ == "__main__":
    main()
