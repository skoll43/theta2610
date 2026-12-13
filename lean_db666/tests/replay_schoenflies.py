#!/usr/bin/env python3
"""Replay the 128 Schoenflies modules, one exact module per kernel process.

After prepare_schoenflies.py and loading its lean-path.sh:
    python3 replay_schoenflies.py ./out [--jobs 2]

For a build still running in separate source and output directories:
    python3 replay_schoenflies.py ./build --source ./src --watch
"""

import argparse
import concurrent.futures as futures
import os
from pathlib import Path
import re
import resource
import subprocess
import time


ROOT = "Schoenflies.JordanSchoenflies"


def modules(source):
    deps = {}

    def visit(name):
        if name in deps:
            return
        filename = (source / Path(*name.split("."))).with_suffix(".lean")
        text = filename.read_text(encoding="utf-8")
        direct = set(re.findall(r"(?m)^import (Schoenflies(?:\.\w+)+)", text))
        for d in sorted(direct):
            visit(d)
        deps[name] = direct

    visit(ROOT)
    if len(deps) != 128:
        raise ValueError(f"Expected 128 Schoenflies modules, found {len(deps)}.")
    return deps


def current(deps, out, source):
    # Visit in dependency order. Stale modules, and all their consumers,
    # are withheld until the builder has regenerated the corresponding oleans.
    stamps = {}
    for name, direct in deps.items():
        if not direct <= stamps.keys():
            continue
        rel = Path(*name.split("."))
        obj = (out / rel).with_suffix(".olean")
        try:
            stamp = obj.stat()
            required = (source / rel).with_suffix(".lean").stat().st_mtime_ns
            if stamp.st_mtime_ns < required or any(stamp.st_mtime_ns < stamps[d][0] for d in direct):
                continue
            stamps[name] = (stamp.st_mtime_ns, stamp.st_size, stamp.st_ino)
        except FileNotFoundError:
            continue
    return stamps


def replay(name, env):
    expr = ("import LeanChecker\n#eval do\n"
            "  Lean.initSearchPath (← Lean.findSysroot)\n"
            f"  replayFromImports `{name}\n")
    cmd = ["lean", "-j1", "--stdin"]
    p = subprocess.run(cmd, env=env, input=expr, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"Replay failed for {name}:\n{p.stdout}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--jobs", type=int, default=1, choices=[1, 2])
    parser.add_argument("--watch", action="store_true")
    args = parser.parse_args()
    out = args.output.resolve()
    source = args.source.resolve() if args.source else out
    if not os.environ.get("LEAN_PATH"):
        parser.error("Load the generated lean-path.sh first.")
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=str(out) + os.pathsep + os.environ["LEAN_PATH"])
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 64 * 1024 * 1024:
        resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024 * 1024, hard))
    deps = modules(source)
    start = time.monotonic()
    done, running = {}, {}
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while True:
            stamps = current(deps, out, source)
            for name, direct in deps.items():
                if name in done and (done[name] != stamps.get(name) or not direct <= done.keys()):
                    del done[name]
                    print(f"Invalidated {name}", flush=True)
            if len(done) == len(deps):
                break
            if not args.watch and len(stamps) < len(deps):
                missing = sorted(deps.keys() - stamps.keys())
                raise RuntimeError(f"Missing or stale modules: {missing}")
            busy = {name for name, _ in running.values()}
            for name, direct in deps.items():
                if len(running) >= args.jobs:
                    break
                if name in done or name in busy or name not in stamps or not direct <= done.keys():
                    continue
                running[pool.submit(replay, name, env)] = (name, stamps[name])
            if not running:
                if not args.watch:
                    raise RuntimeError("Unresolved import graph.")
                time.sleep(3)
                continue
            for job in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                name, stamp = running.pop(job)
                job.result()
                done[name] = stamp
                print(f"{time.monotonic()-start:.1f}s {len(done)}/{len(deps)} OK {name}",
                      flush=True)
    print(f"Kernel replay complete: {len(done)} modules", flush=True)


if __name__ == "__main__":
    main()
