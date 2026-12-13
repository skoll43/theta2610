# Excluding Θ(2,6,10) from topological thrackles

**Lukas lee · December 2026 · Nine-page paper and verification notes**

[Read the paper](thrackle.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.theta-graph-topological-thrackles) · [Paper source](thrackle.tex) · [Verification notes](verification.pdf) · [Notes source](verification.tex) · [Run the leaf checks](REPLAY.md) · [Revision checks](records/revision-checks.md)

The paper proves that the theta graph with paths of lengths 2, 6 and 10 has no topological thrackle drawing. Its edge bound uses separate results of Filković and Song. The revised proof explains the sphere model, the local move and the face counts. Section 4.1 gives a complete one-line refutation for two leaves and ten clause pairs that account for 81 leaves. The two-page companion gives geometric details, worked parity rows, certificate totals, digests and replay commands. With TeX Live, compile both documents with `latexmk -pdf thrackle.tex verification.tex`.

The paper cites the [verification snapshot](https://github.com/skoll43/theta2610/tree/23cbf2026b036cd2c8c91fd5030561284bfe3560). The [revision checks](records/revision-checks.md) cover all 293 input formulas and all 119,449 parity witnesses. The compiled checker accepted [83 short proofs](records/one-step.tsv) and [14 regenerated solver proofs](records/strict-14.txt), with seven leaves in common. The [complete run](records/audit-2026-12-10.md) covers all 293 leaves.

## Evidence at a glance

1. The [concrete sphere reduction](lean_db666/External/TTheorem.lean) gives one assignment for the base and all accepted parity batches. Its two key results are `Concrete.theta_sat_T` and `ThetaT.of_refutations`. The conversion of a conventional drawing to the finite planarization data is explained in Section 2.
2. The [recorded triangle check](lean_db666/tests/audit-triangulos/formulas.txt) links the generated parity graphs, witnesses and 604,230 clauses to the combined file. [The symmetry log](lean_db666/tests/audit-simetria/formulas.txt) contains the byte comparison, the octant and tree checks and the retained two-input replay.
3. The [manifest](lean_db666/tests/theta2610/rot1/theta2610_293_cnf_lrat_manifest_v3.json) gives the units, byte sizes, SHA-256 digests and verification counts for all 293 indexed leaves. The [10 December audit](records/audit-2026-12-10.md) reports complete regeneration, 293 native checks and 293 exact proof digest matches. The original Spanish excerpt is included alongside the English summary. Raw logs from that historical regeneration are outside this distribution.
4. The [cube proof](lean_db666/Db666Verify/Theta2610CubeCover293.lean) and [LRAT soundness proof](lean_db666/Db666Verify/LratVerifyFast.lean) give the mathematical inference. The full computation uses compiled evaluation. The historical development files inside `lean_db666/` include Spanish progress notes about extending the **kernel-only** replay. Their 124/293 count describes that distinct experiment. The complete compiled computation is the one used in the manuscript.
5. The [counting module](lean_db666/Db666Verify/ThrackleCoreFactor5.lean) treats a combinatorial core with prescribed local hypotheses. The manuscript derives the face restrictions on paper, keeps a term counting copies of Θ(2,8,8) and specifies when it can be set to zero.

## Quick checks

Run these commands from the repository root with GNU coreutils and Python 3.10 or later. They use only the Python standard library. The [arithmetic checks](check_tables.py) reconstruct the graph, signed interval tests, clause totals, cube partition and local bounds. They also compare all 55,015 prefix equations in Section 4 with the [archived parity graphs](lean_db666/tests/theta2610/rot1/rot1.tri.gz). The [polynomial check](check_parity.py) verifies all 627,548 walk steps and the DIMACS clause order. The [short proof check](check_short.py) follows all 432 hints and recovers the ten clause pairs in Table 2.

```sh
sha256sum --check --quiet SHA256SUMS
python3 check_tables.py
python3 check_parity.py
python3 check_short.py
python3 replay.py --check-inputs
```

The retained sample can be checked using the finite Lean project. Use Lean 4.36.0 with the corresponding Lake version. For full certificate regeneration, supply CaDiCaL 3.1.0. See [REPLAY.md](REPLAY.md) for the individual command options.

```sh
(cd lean_db666 && lake build lrat_check_fast)
python3 replay.py --sample
python3 replay.py --all --solver cadical --strict > replay.log
```

The distribution includes the unmodified v3 manifest and the one historical LRAT trace shared by the first two inputs. The remaining 291 original proof files are generated on demand. A different solver build may produce different accepted proofs. Strict mode asks for byte identity as well. The sample and input checks performed on this supplement are recorded in [records/](records/). The checker path in the sample log has been abbreviated.

## Rebuilding the geometry and formula

Use a Linux shell with Bash, Python 3.10+, GNU coreutils, gzip, patch, git, Lean 4.36.0, Lake and leanchecker. The scripts expect a built Mathlib tree beside `lean_db666`. Mathlib and the solver are separate dependencies. Prepare a fresh checkout in this directory if needed.

```sh
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git mathlib4
(cd mathlib4 && git rev-parse HEAD && lake exe cache get)
```

The expected revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. A smaller cache selection is documented in [D2-01.md](lean_db666/D2-01.md). The source files imported from [Begué's Schönflies project](lean_db666/vendor/schoenflies-lean/PROVENANCE.txt), revision `05a43d29cde026618777db3d4e4316204ccca237`, are present under their own license. The build applies [the porting patch](lean_db666/tests/schoenflies-4.36.patch) to a separate copy.

Run the following from the directory containing this README. Rebuilding the full geometric layer is substantially more work than checking the leaf input identities. The archived build instructions and incremental audit are included in [Bloque-26.md](lean_db666/Bloque-26.md) and [Auditoria-26.txt](lean_db666/Auditoria-26.txt).

```sh
(
  set -euo pipefail
  cd lean_db666
  sha256sum --check --quiet tests/audit-26/fuentes.sha256
  lake --no-ansi --wfail build
  python3 -B tests/check_k_d2_trace.py tests/theta2610 --cnf .lake/original.cnf
  SYM_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
  bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
  cmp .lake/original.cnf .lake/d2/rot1.cnf
  gzip -dc ../rot1-with-cuts.cnf.gz | cmp - .lake/d2/rot1-with-cuts.cnf
)
```

The full project check uses the included small proof batches and invokes the parity checks. The separate `replay.py --all` command regenerates the large 293-leaf proof collection sequentially. Neither command publishes files or changes the original research archive.

## Locating the worked example

The witness used in the parity section is input clause 488,264. It is the 3,483rd line of the witness archive, since the base contains 484,781 clauses. The corresponding Lean term is at the start of [C26Tri.lean](lean_db666/Continuous/C26Tri.lean).

```sh
gzip -dc lean_db666/tests/theta2610/rot1/theta2610_master_cuts_FINAL_119449.txt.gz | sed -n '3483p'
```


## Lean source index

The manuscript abbreviates theorem names by omitting outer namespaces. All paths below are relative to `lean_db666/`.

| Source file | Role in the proof |
| --- | --- |
| [`Continuous/D2ConcreteSphere.lean`](lean_db666/Continuous/D2ConcreteSphere.lean) | Arcs and transverse crossing predicate |
| [`Continuous/D2Regularization.lean`](lean_db666/Continuous/D2Regularization.lean) | Marked polygonal redrawing |
| [`Continuous/KIdentity.lean`](lean_db666/Continuous/KIdentity.lean) | Integer identity for two chords |
| [`Continuous/SphereForced.lean`](lean_db666/Continuous/SphereForced.lean) | Second pole from the first rotation |
| [`Continuous/D2PairTheta.lean`](lean_db666/Continuous/D2PairTheta.lean) | Two-edge constraints |
| [`Continuous/K13Sphere.lean`](lean_db666/Continuous/K13Sphere.lean) | Extension for both three-spoke cuts |
| [`External/R3Theorem.lean`](lean_db666/External/R3Theorem.lean) | Realization of a free move |
| [`External/SymTheorem.lean`](lean_db666/External/SymTheorem.lean) | Normal representative and full base |
| [`Db666Verify/TCutVerifyFast.lean`](lean_db666/Db666Verify/TCutVerifyFast.lean) | Soundness of odd-parity witnesses |
| [`External/TTheorem.lean`](lean_db666/External/TTheorem.lean) | Uniform reduction and composition |
| [`Db666Verify/Theta2610CubeCover293.lean`](lean_db666/Db666Verify/Theta2610CubeCover293.lean) | Partition of all assignments |
| [`Db666Verify/LratVerifyFast.lean`](lean_db666/Db666Verify/LratVerifyFast.lean) | Soundness on parsed clause databases |
