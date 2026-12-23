#!/usr/bin/env python3
"""Offline proof runner. With elan, install the pinned toolchain before running."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PAPERS = {
    "01": "papers/01-carry-symmetry", "02": "papers/02-great-boards",
    "03": "papers/03-frustrated-parking", "04": "papers/04-carry-inheritance",
    "05": "notes/05-tchuka-ruma", "06": "papers/06-frogs-ring",
    "07": "notes/07-five-crescents",
}
MAIN = ("01", "02", "03", "04", "06")
PARTS = ("profiles", "cutoff", "four-seeds", "tail")
PIN = "leanprover/lean4:v4.37.1"
STRONG = ("leanchecker", "leanexport", "leanchecker-paranoid", "lean4lean")


def fail(message):
    raise SystemExit(message)


def check_files():
    files = []
    for line in (ROOT / "SOURCE-SHA256.txt").read_text(encoding="utf-8").splitlines():
        digest, rel = line.split("  ", 1)
        path = ROOT / rel
        if Path(rel).is_absolute() or ".." in Path(rel).parts or not path.is_file():
            fail("Missing or invalid source path: " + rel)
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            fail("Source differs from the manifest: " + rel)
        files.append(rel)
    return files


def run(cmd, cwd, env):
    step = subprocess.run(cmd, cwd=cwd, env=env)
    if step.returncode:
        fail("Replay stopped (exit " + str(step.returncode) + "): " + " ".join(cmd))


def main():
    opts = ["integrity", *PAPERS, "main", "all", "05-external", "07-external"]
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("target", choices=opts, nargs="?", default="integrity")
    t = arg.parse_args().target
    files = check_files()
    print("Source manifest matched:", len(files), "files.", flush=True)
    if t == "integrity":
        return
    if not __debug__:
        fail("Use normal Python; do not use -O for the finite checks.")
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN", "PYTHONOPTIMIZE", "BASH_ENV", "ENV"):
        env.pop(key, None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if t.endswith("-external"):
        tag = t.split("-")[0]
        with tempfile.TemporaryDirectory(prefix="math-notes-") as work:
            base = Path(work) / "proof"
            shutil.copytree(ROOT / PAPERS[tag] / "proof", base,
                            ignore=shutil.ignore_patterns("*.olean", "*.ilean", "__pycache__"))
            if t == "05-external":
                node = shutil.which("node")
                if not node:
                    fail("Node.js is required for the four-seed external replay.")
                run([node, "--max-old-space-size=4096",
                     "native/verify-reverse-with-local-audit.js", "reverse", "4"],
                    base / "four-seeds", env)
            else:
                for name in ("verify_boxes.py", "paper_checks/check_runner_up.py",
                             "paper_checks/check_winner.py"):
                    run([sys.executable, name], base, env)
        print("Exact external replay passed (not a Lean proof).", flush=True)
        return

    if (ROOT / "lean-toolchain").read_text().strip() != PIN:
        fail("Unexpected lean-toolchain pin.")
    env["ELAN_TOOLCHAIN"] = PIN
    lean = shutil.which("lean")
    bash = shutil.which("bash")
    if not (lean and bash):
        fail("Use a shell with Bash and the pinned Lean toolchain on PATH. See REPRODUCE.md.")
    prefix = subprocess.check_output([lean, "--print-prefix"], cwd=ROOT, env=env, text=True).strip()
    bin_dir = Path(prefix) / "bin"
    env["PATH"] = str(bin_dir) + os.pathsep + env.get("PATH", "")
    reported = subprocess.check_output([lean, "--version"], cwd=ROOT, env=env, text=True).strip()
    if "version 4.37.1," not in reported:
        fail("Expected Lean 4.37.1; got: " + reported)
    print(reported, flush=True)
    targets = MAIN if t == "main" else tuple(PAPERS) if t == "all" else (t,)
    if {"01", "03", "04", "06"}.intersection(targets):
        missing = [c for c in STRONG if not shutil.which(c, path=env["PATH"])]
        if missing:
            fail("Checker binaries missing from the full Lean distribution: " + ", ".join(missing))
    for tag in targets:
        proof = PAPERS[tag] + "/proof/"
        print("\n" + ("MAIN HEADLINE" if tag in MAIN else "PARTIAL FORMALIZATION") +
              " · " + tag, flush=True)
        with tempfile.TemporaryDirectory(prefix="math-notes-") as work:
            base = Path(work)
            # Copy only checksummed sources, never a cached project module.
            for full in files:
                if full.startswith(proof):
                    dst = base / full[len(proof):]
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ROOT / full, dst)
            if tag == "05":
                for part in PARTS:
                    print("  " + part, flush=True)
                    run([bash, "replay.sh"], base / part, env)
            else:
                run([bash, "verify.sh"], base, env)
        print("Replay passed for " + tag + ".", flush=True)
    if {"05", "07"}.intersection(targets):
        print("Partial means partial: see the note's stated limits. "
              "05-external runs the separate four-seed coverage calculation.", flush=True)


if __name__ == "__main__":
    main()
