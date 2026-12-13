#!/usr/bin/env python3
import subprocess, tempfile
from pathlib import Path

BIN = Path(__file__).resolve().parent.parent / ".lake" / "build" / "bin" / "lrat_check_fast"
assert BIN.exists(), f"Missing binary: {BIN}"

VALID_LRAT = "3 0 1 2 0\n"
CASES = [
    ("valid_unsat", "p cnf 1 2\n1 0\n-1 0\n", VALID_LRAT, True),
    ("satlib_pct_eof", "p cnf 1 2\n1 0\n-1 0\n%\n0\n", VALID_LRAT, True),
    ("hdr_mismatch", "p cnf 1 3\n1 0\n-1 0\n", VALID_LRAT, False),
    ("neg_zero_cnf", "p cnf 1 2\n1 -0\n-1 0\n", VALID_LRAT, False),
    ("neg_double_zero_cnf", "p cnf 1 2\n1 -00\n-1 0\n", VALID_LRAT, False),
    ("neg_zero_lrat", "p cnf 1 2\n1 0\n-1 0\n", "3 -0 1 2 0\n", False),
    ("trailing_garbage", "p cnf 1 2\n1 0\n-1 0\n", "3 0 1 2 0junk\n", False),
    ("missing_space_after_p", "pcnf 1 2\n1 0\n-1 0\n", VALID_LRAT, False),
    ("header_after_clause", "1 0\n-1 0\np cnf 1 2\n", VALID_LRAT, False),
    ("percent_inline", "p cnf 1 2\n1 0 %junk\n-1 0\n", VALID_LRAT, False),
]

with tempfile.TemporaryDirectory() as td:
    td = Path(td)
    for name, cnf, lrat, expect_ok in CASES:
        cf = td / f"{name}.cnf"
        lf = td / f"{name}.lrat"
        cf.write_text(cnf)
        lf.write_text(lrat)
        r = subprocess.run([str(BIN), str(cf), str(lf)], capture_output=True, text=True)
        ok = (r.returncode == 0 and "VERIFIED UNSAT" in r.stdout)
        assert ok == expect_ok, f"FAIL {name}: rc={r.returncode}, stdout={r.stdout!r}, stderr={r.stderr!r}"
        print(f"PASS {name:24s} | expected_ok={str(expect_ok):5s} | rc={r.returncode}")

print(f"ALL {len(CASES)}/{len(CASES)} NATIVE CLI ADVERSARIAL TESTS PASSED!")
