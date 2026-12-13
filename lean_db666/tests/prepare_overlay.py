#!/usr/bin/env python3
"""Prepare missing Lean 4.36 Mathlib dependencies in a fresh, isolated tree.

Example:
  python3 prepare_overlay.py ../mathlib4 ./out ./src/Schoenflies
  source ./out/lean-path.sh

Only local files are read. The existing Mathlib tree is never a build target.
A full Mathlib installation needs no extra modules. Optionally include other
Mathlib dependencies by passing --extra Mathlib.Topology.TietzeExtension.
"""

import argparse
import concurrent.futures as futures
import os
from pathlib import Path
import re
import shlex
import subprocess
import time


def imports(path):
    # The pinned Lean sources use single-module import lines.
    body = re.sub(r"/-.*?-/", "", path.read_text(encoding="utf-8"), flags=re.S)
    return re.findall(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+"
                      r"(?:all\s+)?(Mathlib(?:\.\w+)+)", body)


def module_path(name):
    return Path(*name.split("."))


def dependencies(root, lib, targets):
    todo = {}
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        rel = module_path(name)
        if (lib / rel.with_suffix(".olean")).is_file():
            return
        deps = imports(root / rel.with_suffix(".lean"))
        for dep in deps:
            visit(dep)
        todo[name] = set(deps).intersection(todo)

    for name in targets:
        visit(name)
    return todo


def mirror(lib, out, todo):
    # Lean chooses a single directory for Mathlib. Use real directories
    # throughout and symlinks only at existing files of complete modules.
    generated = {module_path(module) for module in todo}
    for folder, _, files in os.walk(lib / "Mathlib"):
        rel = Path(folder).relative_to(lib)
        (out / rel).mkdir(parents=True, exist_ok=True)
        for name in files:
            stem, _, ext = name.partition(".")
            if ext in {"olean", "olean.private", "olean.server", "ir", "ir.sig"}:
                if (rel / stem) not in generated:
                    (out / rel / name).symlink_to(Path(folder) / name)


def lean_path(root, lib, out):
    packages = sorted((root / ".lake/packages").glob("*/.lake/build/lib/lean"))
    standard = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    paths = [out, *packages, lib, standard / "lib/lean"]
    return os.pathsep.join(map(str, paths))


def build(root, out, todo, env, workers):
    start = time.monotonic()
    total = len(todo)
    jobs, done = {}, set()

    def run(name):
        rel = module_path(name)
        source = root / rel.with_suffix(".lean")
        target = out / rel.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean", "-j1", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3",
               "-DwarningAsError=true", f"--root={root}",
               "-o", str(target), str(source)]
        subprocess.run(cmd, env=env, check=True)

    with futures.ThreadPoolExecutor(max_workers=workers) as pool:
        while todo or jobs:
            for name, deps in list(todo.items()):
                if len(jobs) >= workers:
                    break
                if deps <= done:
                    jobs[pool.submit(run, name)] = name
                    del todo[name]
            if not jobs:
                raise RuntimeError(f"Unresolved dependencies: {sorted(todo)}")
            for job in futures.wait(jobs, return_when=futures.FIRST_COMPLETED).done:
                job.result()
                name = jobs.pop(job)
                done.add(name)
                print(f"{time.monotonic()-start:.1f}s {len(done)}/{total} {name}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("sources", type=Path)
    parser.add_argument("--extra", action="append", default=[])
    parser.add_argument("--jobs", type=int, choices=[1, 2], default=2)
    parser.add_argument("--plan", action="store_true", help="Print missing modules without building.")
    args = parser.parse_args()
    root, out, src = (p.resolve() for p in (args.mathlib, args.output, args.sources))
    lib = root / ".lake/build/lib/lean"
    if not (lib / "Mathlib").is_dir():
        parser.error("An existing Mathlib build is required.")
    if not src.is_dir():
        parser.error("Expected a directory containing the external Lean sources.")
    if root == out or root in out.parents or src == out or src in out.parents:
        parser.error("Choose a build directory outside the source trees.")
    if any(not re.fullmatch(r"Mathlib(?:\.\w+)+", name) for name in args.extra):
        parser.error("--extra must specify a Mathlib module.")
    targets = {m for f in src.rglob("*.lean") for m in imports(f)}
    targets.update(args.extra)
    if not targets:
        parser.error("No Mathlib imports found.")
    todo = dependencies(root, lib, sorted(targets))
    print(f"{len(targets)} direct Mathlib imports, {len(todo)} missing modules", flush=True)
    if args.plan:
        print(*todo, sep="\n")
        return
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        parser.error("The output directory must be empty.")
    path = lean_path(root, lib, out)
    if todo:
        mirror(lib, out, todo)
        build(root, out, todo, dict(os.environ, LEAN_PATH=path), args.jobs)
    command = "export LEAN_PATH=" + shlex.quote(path)
    (out / "lean-path.sh").write_text(command + "\n", encoding="utf-8")
    print(command)


if __name__ == "__main__":
    main()
