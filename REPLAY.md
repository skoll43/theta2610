# Replaying the Θ(2,6,10) rot1 leaf checks

The historical v3 manifest reports successful LRAT verification for all 293 indexed leaves. **This supplement contains one historical LRAT file, shared by leaves 0 and 1.** The other 291 historical files are absent. The new replay.py driver reconstructs the formulas, checks the retained sample, or generates fresh certificates for independent verification.

## What the historical record establishes

The record is in [theta2610_293_cnf_lrat_manifest_v3.json](lean_db666/tests/theta2610/rot1/theta2610_293_cnf_lrat_manifest_v3.json). It identifies the solver as CaDiCaL 3.1.0 with the options shown below and the verifier as the compiled Lean 4.36.0 executable lrat_check_fast, version 3. It records a status, file sizes, SHA-256 digests and proof step counts for each indexed case.

| Historical manifest field | Recorded value |
| --- | ---: |
| Leaves marked VERIFIED_UNSAT | 293 of 293 |
| LRAT additions | 180,204,052 |
| LRAT deletion records | 90,548,289 |
| Total LRAT steps | 270,752,341 |
| Total uncompressed LRAT bytes across leaf records | 17,020,738,238 |

These are reported results of the historical computation. The [retained local audit](lean_db666/tests/audit-simetria/formulas.txt) records a later reconstruction of all 293 CNF identities and a replay of the historical certificate against the two different formulas for leaves 0 and 1. Each sample check has 237 additions and 235 deletion records.

The historical manifest names an earlier regeneration program. This supplement supplies a **new** driver. The new driver passed the input identity check for all 293 formulas and a sample replay of the shared proof on leaves 0 and 1 using the checker binary with the historical digest. See [input check](records/inputs.txt) and [sample check](records/sample.txt). The [revision checks](records/revision-checks.md) regenerated 14 selected proofs in strict mode using this driver and replayed 83 short proofs separately. The complete regeneration reported in the [10 December audit](records/audit-2026-12-10.md) used the earlier script.

## Files and prerequisites

Keep replay.py, rot1-with-cuts.cnf.gz and the unpacked lean_db666 directory side by side. The script resolves bundled inputs relative to its own location. User-supplied paths are relative to the current working directory unless absolute.

Use Python 3.10 or later with the standard library. The formula-only mode needs no external executable. Proof checks require a compatible lrat_check_fast. To build the bundled checker with the pinned Lean 4.36.0 toolchain, run the following from the supplement directory.

    (cd lean_db666 && lake build lrat_check_fast)

The default executable is lean_db666/.lake/build/bin/lrat_check_fast. A different build can be selected with --checker. The script prints the executable digest and whether it matches the historical binary. The manifest gives the historical checker SHA-256 as

    8f1e776239c86f3d9d76c5c144409b7103094e096fd510ff89c4aeb7638f25ae

Regeneration also requires an independently supplied CaDiCaL executable. Use version 3.1.0 for the closest comparison to the recorded run. The 10 December audit lists the SHA-256 digest of the solver executable used in that run. The driver reports the SHA-256 of the executable selected by the user.

## Commands

Run the examples from the supplement directory. Calling the script with no mode prints help. Add --dry-run to any mode to inspect the plan without reading the input data, writing temporary files or invoking either executable.

    python3 replay.py --help
    python3 replay.py --all --solver /path/to/cadical --checker /path/to/lrat_check_fast --dry-run

### Check the formulas alone

    python3 replay.py --check-inputs

This checks the v3 manifest and the decompressed combined DIMACS against their pinned SHA-256 digests. The combined formula contains 103,139 variables and 604,230 clauses, comprising 484,781 base clauses and 119,449 triangle cuts. Use --combined FILE.gz to specify another gzip container of the same DIMACS bytes.

| Object | SHA-256 |
| --- | --- |
| Manifest | 40c3d423547ad3e3ca0890ea54da13a7041e96698e634c373fb4aefe50e4eff9 |
| Uncompressed combined CNF | 9083f84a8328f9a6ba12f09a074533967b3ae567e82a50b69eae233fa6cfb521 |

For each leaf, the driver replaces the DIMACS header and appends one unit clause per literal in the exact recorded order. It checks the clause count, byte length and SHA-256 of every reconstructed formula. It reuses a hash state for equal-depth prefixes to avoid writing 293 copies. These checks establish file identity. Unsatisfiability requires proof verification.

### Replay the historical sample without a solver

    python3 replay.py --sample

The driver checks [leaf_0.lrat](lean_db666/tests/theta2610/rot1/leaf_0.lrat) once against each of leaves 0 and 1. Their units are −19, −87, +1917 and −19, −87, −1917 respectively. The historical records give the same 13,643-byte proof digest for both. The proof size, digest and checker counts must match both records.

### Regenerate selected leaves or the full partition

    python3 replay.py --leaf 97 --leaf 117 --solver /path/to/cadical
    python3 replay.py --all --solver /path/to/cadical --checker /path/to/lrat_check_fast
    python3 replay.py --all --solver /path/to/cadical --checker /path/to/lrat_check_fast --strict

Leaf IDs run from 0 through 292. Repeating --leaf selects multiple distinct indices. Both generation modes invoke the solver even for leaves 0 and 1. The driver uses the following command pattern.

    cadical --lrat --no-binary --no-factor LEAF.cnf LEAF.lrat
    lrat_check_fast LEAF.cnf LEAF.lrat

One leaf at a time is written to a fresh temporary directory. Use --work-dir DIR for an existing scratch directory with room for one formula, one uncompressed proof and any solver work files. The temporary directory is removed after the check. Redirect standard output to preserve the per-leaf record. The driver stores no permanent proof collection.

## Reading the outcome

The driver requires CaDiCaL to report UNSATISFIABLE with exit code 20, rechecks the on-disk CNF digest and invokes the checker on the actual files. A successful check requires checker exit code zero and the expected VERIFIED UNSAT summary with consistent counts. Failure stops the run with nonzero status.

- By default, a checked proof may have a different SHA-256 from its historical counterpart. The record then shows historical_proof=different. This provides fresh computational evidence about the same authenticated formula.
- With --strict, generation also requires the historical proof byte length, SHA-256, addition count, deletion count and total step count for every selected leaf. The driver stops at the first discrepancy. Proof choice may depend on solver build and environment. The checker binary digest is reported separately and does not determine strict-mode success.
- The final summary counts only selected leaf checks. A dry run, formula-only check or sample replay cannot establish acceptance of the complete proof collection.

The [Lean soundness theorem](lean_db666/Db666Verify/LratVerifyFast.lean) proves that successful parsing and verification with an unsatisfiability flag imply that the parsed database is unsatisfiable. The [partition and composition theorems](lean_db666/Db666Verify/Theta2610CubeCover293.lean) establish coverage, disjointness and the implication from all leaf refutations to unsatisfiability of the combined database. Running a compiled verifier still relies on native execution and file I/O. The driver does not evaluate the 293 proof checks in the Lean kernel, recheck the geometric reduction or validate the triangle-cut witnesses. The [project documentation](lean_db666/README.md) describes those separate obligations and the later work on smaller certificates.
