#!/usr/bin/env python3
"""Cross-check the (T) cut witnesses by exact Boolean polynomial arithmetic.

Run with Python 3.10+ from any directory. This checks the recorded parity
equations against the witnesses and the suffix of the combined DIMACS file.
Use check_tables.py for reconstruction of the equations from the graph.
The calculation here is independent of the Lean partial evaluator and
does not test the LRAT proofs.
"""

import gzip
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
DATA = ROOT / "lean_db666/tests/theta2610/rot1"
BASE = 484_781
CUTS = 119_449
ORDERS = range(133, 1939)
WITNESS = re.compile(
    r"CUT tri=(\d+) tau=\((\d+);(\d+),(\d+);(\d+)\)(?: src=partial)? "
    r"len=(\d+) hops=(\d+) clause=\[([0-9 -]+)\] "
    r"cycle_nodes=\[(\d+(?:->\d+)+)\] bits=\[([01]+)\]"
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unpack(path, digest):
    data = gzip.decompress(path.read_bytes())
    require(sha256(data).hexdigest() == digest, f"Unexpected digest for {path.name}")
    return data


# A monomial is the set of its variables since x² = x. A polynomial is
# the set of monomials with odd coefficients. Addition is symmetric difference.
UNIT = frozenset()
ONE = {UNIT}


def literal(i):
    require(abs(i) in ORDERS, f"Invalid order literal {i}")
    variable = {frozenset([abs(i)])}
    return variable if i > 0 else variable ^ ONE


def multiply(left, right):
    product = set()
    for a in left:
        for b in right:
            product ^= {a | b}
    return product


def expand(tokens, count):
    """L = a, X = a+b, A = ac, XA = (a+b)c, with signed literals."""
    row = set()
    for _ in range(count):
        kind = next(tokens)
        require(kind in ("L", "X", "A", "XA"), f"Unknown term {kind}")
        term = literal(int(next(tokens)))
        if "X" in kind:
            term ^= literal(int(next(tokens)))
        if "A" in kind:
            term = multiply(term, literal(int(next(tokens))))
        row ^= term
    require(next(tokens, None) is None, "Extra terms in row")
    return row


def restrict(row, zeros, ones):
    """Discard products with a zero factor, erase ones and cancel again."""
    result = set()
    for monomial in row:
        if monomial.isdisjoint(zeros):
            result ^= {monomial - ones}
    return result


def parse_graphs(data):
    lines = iter(data.decode("ascii").splitlines())
    require(next(lines) == "# theta2610_cegar triangle parity metadata v1", "Wrong format")
    require(next(lines).split() == ["PAT_VARS", "1938", *map(str, range(1, 1939))],
            "Unexpected primary variables")
    require(next(lines) == "TRIANGLES 282", "Wrong contour count")
    graphs = {}
    for index in range(282):
        tag, number, u, a, b, r, nodes, count = next(lines).split()
        require(tag == "TRI" and int(number) == index, f"Wrong contour {index}")
        rows = {}
        for _ in range(int(count)):
            tokens = iter(next(lines).split())
            require(next(tokens) == "E", "Expected parity row")
            s, t = sorted([int(next(tokens)), int(next(tokens))])
            require(0 <= s < t < int(nodes) and (s, t) not in rows,
                    f"Invalid or ambiguous edge {s},{t} in contour {index}")
            terms = int(next(tokens))
            require(0 <= terms <= 3, "Unexpected term count")
            rows[s, t] = expand(tokens, terms)
        graphs[index] = (tuple(map(int, (u, a, b, r))), rows)
    require(next(lines, None) is None, "Extra graph data")
    require(sum(len(rows) for _, rows in graphs.values()) == 55_015, "Wrong row count")
    return graphs


def check_cut(line, graphs, dimacs_clause):
    match = WITNESS.fullmatch(line)
    require(match, "Malformed witness")
    tri, u, a, b, r, width, hops = map(int, match.groups()[:7])
    require(tri in graphs and graphs[tri][0] == (u, a, b, r), "Wrong contour")
    rows = graphs[tri][1]
    lits = list(map(int, match[8].split()))
    require(len(lits) == width == len(set(map(abs, lits))) and width > 0,
            "Invalid width or repeated variable")
    require(all(abs(i) in ORDERS for i in lits), "Non-order literal")
    expected = (" ".join(map(str, lits)) + " 0\n").encode("ascii")
    require(dimacs_clause == expected, "Witness and DIMACS clause differ")

    # Exactly the partial assignment forced when this clause is false.
    zeros = {i for i in lits if i > 0}
    ones = {-i for i in lits if i < 0}
    nodes = list(map(int, match[9].split("->")))
    bits = match[10]
    require(len(nodes) == hops + 1 and nodes[0] == nodes[-1] and len(bits) == hops,
            "Not a closed walk of the declared length")
    for s, t, bit in zip(nodes, nodes[1:], bits):
        key = (min(s, t), max(s, t))
        require(key in rows, f"Absent parity edge {key}")
        value = restrict(rows[key], zeros, ones)
        require(value == (ONE if bit == "1" else set()), f"Unproved bit on edge {key}")
    # Each node color cancels on a closed walk, so these forced bits are impossible.
    require(bits.count("1") % 2 == 1, "Even parity on the closed walk")
    return hops


def main():
    graphs = parse_graphs(unpack(
        DATA / "rot1.tri.gz",
        "9489b71813afac8969833584f543a8b0a8780f6496f589edfe2e3be995d251c1"))
    cuts = unpack(
        DATA / "theta2610_master_cuts_FINAL_119449.txt.gz",
        "f1fc8fae249d409d66bf02bbd827005731496ffb441f6e1ed2cb0011fb7bea20")
    cnf = BytesIO(unpack(
        ROOT / "rot1-with-cuts.cnf.gz",
        "9083f84a8328f9a6ba12f09a074533967b3ae567e82a50b69eae233fa6cfb521"))
    require(cnf.readline() == f"p cnf 103139 {BASE+CUTS}\n".encode(), "Wrong CNF header")
    for _ in range(BASE):
        next(cnf)
    steps = count = 0
    for count, line in enumerate(BytesIO(cuts), 1):
        try:
            steps += check_cut(line.decode("ascii").removesuffix("\n"), graphs, cnf.readline())
        except ValueError as error:
            raise ValueError(f"Cut {count}, clause {BASE+count}: {error}") from error
    require(count == CUTS and not cnf.read(1), "Wrong number of cuts or extra CNF data")
    print("Expanded 55015 parity rows in 282 contours over the Boolean ring.")
    print(f"Verified {steps} forced bits on {count} odd closed walks.")
    print(f"Matched DIMACS clauses {BASE+1} through {BASE+CUTS} in order.")


if __name__ == "__main__":
    try:
        main()
    except StopIteration:
        sys.exit("Parity check failed: truncated input")
    except (OSError, EOFError, ValueError) as exc:
        sys.exit(f"Parity check failed: {exc}")
