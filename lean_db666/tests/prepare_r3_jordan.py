#!/usr/bin/env python3
"""Build a checked subset of TuriMath's Jordan proof in an empty directory.

The shell driver supplies LEAN_PATH with that directory first. Only files
in that directory are generated. The checkout and Mathlib remain read-only.
"""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

REVISION = "7036580051a2cbc211c8464397cc59b684c93f1f"
PREFIX = Path("Theorems/JordanCurveTheorem")
NAMESPACE = "TuriMath.JordanCurveTheorem"

# Full upstream .lean files, before adapting the imports, in compilation order.
# Verify content instead of requiring git metadata in a source archive.
HASHES = {
    "B": "8354c0fc5aef0f18267280cfd30dccf94acba95af44a046c7395abe0fc6b830e",
    "Equiv": "fda3bce65ca6bc331f91bd99a3b5cd5da23e5db9417e98c8031d3a9e69aca24e",
    "Proof/Log": "3914699c98841641802d142f758c18fb67131ef7812c747039a05fad07c7550a",
    "Proof/Crossing": "0cc7c1557a5b5d87b5cdcf4300ff5ecf9e81881a8f16e718eaed53d01abb7539",
    "Proof/Sets": "dc8ea93997f7fe5a543147617855343aa9244f76ce7b7bbc0475503bea200877",
    "Proof/Basic": "c13657f94122521a048bf5565a3f2f5d22dc7d21e9b251e295c9bbc7bad19596",
    "Proof/Arc": "55dbd35294de8920f46d9d37a1b73d8e05532c27f5df615279cd5dd63696d62e",
    "Proof/Core": "b4c88402727ff13ef0c9e705afe2a6ab274893564f8d46bd9f92505f439857e6",
    "Proof/Curve": "1615fa5bc18f76c5800b88c207f51f23bea93dc2da89b74ff575d4f0a33f3964",
    "Proof/Assemble": "acee99102198dede2f9bbe78b883a98a01bfe9da6cb48bc21bfee00abd4e244e",
    "Proof": "f8acec4a769a863761323a988bbf4721697ee10406642a82b3159f19b9602ac8",
}

LOG_IMPORTS = """import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible"""
BASIC_IMPORTS = """import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.LocallyConnected"""
TIETZE = "Mathlib.Topology.TietzeExtension"


def read_pinned(root):
    sources = {}
    for name, expected in HASHES.items():
        path = root / PREFIX / (name + ".lean")
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != expected:
            raise SystemExit(f"SHA-256 mismatch for {path}. Expected TuriMath at {REVISION}.")
        sources[name] = raw.decode("utf-8")
    print(f"Verified {len(sources)} sources from TuriMath/jordan-curve-theorem at {REVISION}.")
    return sources


def adapt(name, src):
    if name == "Equiv":
        # Retain only BConc, the definitional equivalence, and transport.
        return ("import Theorems.JordanCurveTheorem.B\n\n"
                + src[src.index("namespace " + NAMESPACE):src.index("/-! ### 1.")]
                + src[src.index("/-! ### 2."):src.index("/-- The identification")]
                + "end " + NAMESPACE + "\n")
    if name == "Proof":
        src = src[:src.index("/-- **The Jordan curve theorem** (statement A).")]
        return (src.replace("TuriMath.JordanCurveTheorem.main : A.Statement",
                            "TuriMath.JordanCurveTheorem.statementB : B.Statement")
                + "end " + NAMESPACE + "\n")
    if name == "B":
        src = src[:src.index("/-! ## Sanity section")]
        return src.replace("import Mathlib", BASIC_IMPORTS, 1) + "end " + NAMESPACE + ".B\n"
    if name == "Proof/Log":
        return src.replace("import Mathlib", LOG_IMPORTS, 1)
    if name == "Proof/Basic":
        # The unit circle in ℂ is the range of a continuous function of ℝ.
        # This specialization avoids the rank-based general sphere theorem.
        src = src.replace("import Mathlib", BASIC_IMPORTS, 1)
        return src.replace(":=\n    isConnected_sphere (by rw [Complex.rank_real_complex]; "
                           "norm_num) 0 zero_le_one",
                           ":= by\n    rw [← Complex.range_exp_mul_I]\n"
                           "    exact isConnected_range (by fun_prop)")
    if name == "Proof/Arc":
        return f"import {TIETZE}\n" + src
    return src


def compile_module(root, out, rel):
    target = out / rel.with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    print(f"Compiling {rel}", flush=True)
    subprocess.run(["lean", "-j2", "-DwarningAsError=true", f"--root={root}",
                    "-o", str(target), str(root / rel)], check=True)


def complete_mathlib(mathlib, out):
    """Build the missing Tietze imports in dependency order, if necessary."""
    lib = mathlib / ".lake/build/lib/lean"
    seen = set()
    missing = []

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        path = Path(*module.split("."))
        if (lib / path.with_suffix(".olean")).is_file():
            return
        rel = path.with_suffix(".lean")
        text = (mathlib / rel).read_text(encoding="utf-8")
        text = re.sub(r"/-.*?-/", "", text, flags=re.S)
        for dep in re.findall(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+"
                              r"(?:all\s+)?(Mathlib\.\w+(?:\.\w+)*)", text):
            visit(dep)
        missing.append(rel)

    visit(TIETZE)
    if not missing:
        return
    print(f"Preparing an isolated overlay for {len(missing)} missing Mathlib modules.")
    # Lean chooses a single directory per top-level module. Mirror available
    # module artifacts by file links, with actual directories for local builds.
    generated = {str(rel.with_suffix("")) for rel in missing}
    for base, _, files in os.walk(lib / "Mathlib"):
        rel = Path(base).relative_to(lib)
        (out / rel).mkdir(parents=True, exist_ok=True)
        for name in files:
            stem, _, ext = name.partition(".")
            if ext in {"olean", "olean.private", "olean.server", "ir", "ir.sig"}:
                if str(rel / stem) not in generated:
                    (out / rel / name).symlink_to(Path(base) / name)
    for rel in missing:
        compile_module(mathlib, out, rel)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    mathlib, checkout, out = (p.resolve() for p in (args.mathlib, args.checkout, args.output))
    if any(parent == out or parent in out.parents for parent in (mathlib, checkout)):
        parser.error("Choose a separate build directory outside both source trees.")
    if not out.is_dir() or any(out.iterdir()):
        parser.error("An empty output directory is required.")
    sources = read_pinned(checkout)
    complete_mathlib(mathlib, out)
    for name, src in sources.items():
        rel = PREFIX / (name + ".lean")
        (out / rel.parent).mkdir(parents=True, exist_ok=True)
        (out / rel).write_text(adapt(name, src), encoding="utf-8")
        compile_module(out, out, rel)


if __name__ == "__main__":
    main()
