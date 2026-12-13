#!/usr/bin/env python3
"""Rebuild the exact Jordan–Schoenflies import closure for Lean 4.36.0.

Use a local copy of https://github.com/alonamaloh/schoenflies-lean at REV,
or the same files extracted from an archive. No checkout is modified.
Set LEAN_PATH to the matching Mathlib and its dependencies first.

  python3 prepare_schoenflies.py ./schoenflies-lean ./out --jobs 3
  source ./out/lean-path.sh

Use --sources-only to prepare the source tree without invoking Lean.
"""

import argparse
import concurrent.futures as futures
import hashlib
import os
from pathlib import Path
import re
import shlex
import subprocess
import time

REV = "05a43d29cde026618777db3d4e4316204ccca237"
ROOT = "Schoenflies.JordanSchoenflies"
ORIGINAL = "02d6124d109e2a9e51f30084553d5d96b5e43e15d3addb27bfc5a6001f01e6c3"
PATCH = "be7944249d35a31ea2ec7103c41a13d7c24c5aee9967706f52791d69e55b890d"
PORT = "82b2c4df1b12a4a2e1e57d31f8c07add9e1bf2b42e52b53f1092695cb9cac4e4"
CHECK = ("squareExtension", "closed_interior_extension", "jordan_curve_theorem",
         "crosscut_theorem", "jordan_schoenflies", "jordan_schoenflies_homeomorph",
         "jordan_schoenflies_of_homeomorph")


def source(name):
    return Path(*name.split(".")).with_suffix(".lean")


def closure(root):
    deps = {}

    def visit(name):
        if name in deps:
            return
        text = (root / source(name)).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"(?m)^import (Schoenflies(?:\.\w+)+)", text))
        for dep in sorted(deps[name]):
            visit(dep)

    visit(ROOT)
    if len(deps) != 128:
        raise ValueError(f"Expected 128 modules, found {len(deps)}")
    return deps


def fingerprint(data):
    # Bind both filenames and byte-for-byte contents, including the licence.
    h = hashlib.sha256()
    for path in sorted(data):
        h.update(path.as_posix().encode("utf-8") + b"\0")
        h.update(hashlib.sha256(data[path]).digest())
    return h.hexdigest()


def prepare(root, out):
    deps = closure(root)
    files = [source(m) for m in deps] + [Path("LICENSE")]
    data = {f: (root / f).read_bytes() for f in files}
    if fingerprint(data) != ORIGINAL:
        raise ValueError(f"Sources do not match alonamaloh/schoenflies-lean@{REV}")
    patch = Path(__file__).with_name("schoenflies-4.36.patch").read_bytes()
    if hashlib.sha256(patch).hexdigest() != PATCH:
        raise ValueError("Unexpected porting patch")
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError(f"Please supply an empty output directory: {out}")
    for f, body in data.items():
        (out / f).parent.mkdir(parents=True, exist_ok=True)
        (out / f).write_bytes(body)
    if patch:
        subprocess.run(["patch", "--batch", "--fuzz=0", "-p1"], input=patch,
                       cwd=out, check=True)
    if fingerprint({f: (out / f).read_bytes() for f in files}) != PORT or closure(out) != deps:
        raise ValueError("Ported sources or import graph changed")
    print(f"Verified {len(deps)} modules and LICENSE at {REV}", flush=True)
    return deps


def build(out, deps, jobs, env):
    start = time.monotonic()
    logs = out / "logs"
    logs.mkdir()
    total = len(deps)

    def run(name, threads):
        f = source(name)
        cmd = ["lean", f"-j{threads}", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
               f"--root={out}", "-o", str(out / f.with_suffix(".olean")), str(out / f)]
        log = logs / (name + ".log")
        with log.open("w", encoding="utf-8") as stream:
            ret = subprocess.run(cmd, env=env, stdout=stream, stderr=subprocess.STDOUT)
        text = log.read_text(encoding="utf-8")
        if ret.returncode or re.search(r"declaration uses .?sorry", text):
            raise RuntimeError(f"Failed to build {name} (see {log})\n{text[:1800]}")
        return text.count("warning:")

    done, running, warnings = set(), {}, 0
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while deps or running:
            ready = [m for m in deps if deps[m] <= done]
            threads = max(1, jobs // max(1, len(ready) + len(running)))
            for name in ready:
                if len(running) == jobs:
                    break
                running[pool.submit(run, name, threads)] = name
                del deps[name]
            if not running:
                raise ValueError(f"Unresolved dependencies: {sorted(deps)}")
            for job in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                name = running.pop(job)
                warnings += job.result()
                done.add(name)
                elapsed = time.monotonic() - start
                print(f"{elapsed:.0f}s {len(done)}/{total} {name}", flush=True)
    print(f"{warnings} upstream warnings (details in {logs})")


def audit(env):
    names = ["Schoenflies." + thm for thm in CHECK]
    code = f"import {ROOT}\n" + "".join(f"#print axioms {name}\n" for name in names)
    report = subprocess.check_output(["lean", "-j1", "--stdin"], env=env, input=code, text=True)
    print(report, end="")
    for name in names:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", report)
        if not match or {ax.strip() for ax in match[1].split(",")} != {
                "propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected axiom report for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--sources-only", action="store_true")
    opts = parser.parse_args()
    out = opts.output.resolve()
    if opts.jobs < 1:
        parser.error("--jobs must be positive")
    if not opts.sources_only:
        if not subprocess.check_output(["lean", "--version"], text=True).startswith("Lean (version 4.36.0,"):
            parser.error("Need Lean 4.36.0")
        if not os.environ.get("LEAN_PATH"):
            parser.error("Set LEAN_PATH to Mathlib and its dependencies")
    deps = prepare(opts.checkout, out)
    if not opts.sources_only:
        path = str(out) + os.pathsep + os.environ["LEAN_PATH"]
        env = dict(os.environ, LEAN_PATH=path)
        build(out, deps, opts.jobs, env)
        audit(env)
        (out / "lean-path.sh").write_text("export LEAN_PATH=" + shlex.quote(path) + "\n",
                                          encoding="utf-8")


if __name__ == "__main__":
    main()
