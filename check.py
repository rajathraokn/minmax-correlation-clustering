#!/usr/bin/env python3
"""Check all local imports from source, audit theorem dependencies and replay the kernel."""
import argparse
import fcntl
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("provider", nargs="?", type=Path, default=ROOT,
                    help="Lake project with the pinned Mathlib built (defaults to this package)")
build = parser.add_mutually_exclusive_group()
build.add_argument("--refresh", action="store_true", help="rebuild edits and replay all local declarations")
build.add_argument("--preview", action="store_true", help="reuse current .oleans and skip kernel replay")
args = parser.parse_args()
(ROOT / ".lake").mkdir(exist_ok=True)
build_lock = (ROOT / ".lake/audit.lock").open("a")
fcntl.flock(build_lock, fcntl.LOCK_EX)
provider = args.provider.resolve()
package = provider / ".lake/packages/mathlib"
rev = tomllib.loads(Path("lakefile.toml").read_text())["require"][0]["rev"]

def read(*cmd, cwd=ROOT):
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()

if read("git", "rev-parse", "HEAD", cwd=package) != rev:
    raise SystemExit("Incorrect Mathlib revision")
if read("lean", "--version", cwd=provider) != read("lean", "--version"):
    raise SystemExit("Provider has a different Lean version")
print(read("lean", "--version"), flush=True)
print("Mathlib", rev, flush=True)
leanpath = read("lake", "env", "printenv", "LEAN_PATH", cwd=provider)
mods = {}
deps = {}
def collect(name):
    if name in mods:
        return
    path = Path(name.replace(".", "/") + ".lean")
    src = path.read_text()
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", src):
        raise SystemExit(f"Review unsupported declaration or tactic in {path}")
    deps[name] = re.findall(r"^import (Polylog\.[\w.]+)$", src, re.M)
    for dep in deps[name]:
        collect(dep)
    mods[name] = path

collect("Polylog")
orphan = set(Path("Polylog").rglob("*.lean")) - set(mods.values())
if orphan:
    raise SystemExit(f"Missing from root imports: {orphan}")
files = [*mods.values(), Path("Audit.lean"), Path("Replay.lean"),
         Path("lean-toolchain"), Path("lakefile.toml"), Path("check.py")]

def fingerprint():
    return hashlib.sha256(b"".join(str(p).encode()+b"\0"+p.read_bytes()+b"\0" for p in files)).hexdigest()

def execute(out):
    env = dict(os.environ, LEAN_PATH=str(out)+os.pathsep+leanpath,
               POLYLOG_MODULES=" ".join(mods))
    (out / "Polylog").mkdir(exist_ok=True, parents=True)
    lean = ["lean", "-j2", "-DwarningAsError=true"]
    def run_lean(options, **kwargs):
        # Permit a waiting worker to check a proof between consecutive modules.
        with (ROOT / ".lake/lean.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            return subprocess.run(lean + options, env=env, **kwargs)
    before = fingerprint()
    print("Source SHA256", before, flush=True)
    for name, path in mods.items():
        dest = out / path.with_suffix(".olean")
        inputs = [path, *(out / mods[d].with_suffix(".olean") for d in deps[name])]
        if (args.preview or args.refresh) and dest.exists() and all(p.stat().st_mtime < dest.stat().st_mtime for p in inputs):
            continue
        print("checking", name, flush=True)
        run_lean(["-o", str(dest), str(path)], check=True)
    result = run_lean(["Audit.lean"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout.strip(), flush=True)
    result.check_returncode()
    expected = set(re.findall(r"^#print axioms ([\w.]+)", Path("Audit.lean").read_text(), re.M))
    actual = {}
    for theorem, axioms in re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", result.stdout):
        actual[theorem] = {a.strip() for a in axioms.split(",") if a.strip()}
    for theorem in re.findall(r"'([\w.]+)' does not depend on any axioms", result.stdout):
        actual[theorem] = set()
    if not expected or actual.keys() != expected:
        raise SystemExit(f"Check theorem audit output for {expected ^ actual.keys()}")
    for name, ax in actual.items():
        if ax - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axioms in {name}: {ax}")
    if not args.preview:
        run_lean(["Replay.lean"], check=True)
    if before != fingerprint():
        raise SystemExit("Sources changed during audit. Please rerun.")
    print("PREVIEW" if args.preview else ("REFRESH with kernel replay" if args.refresh else "PASS with kernel replay"),
          f"({len(mods)} modules, {len(expected)} audited theorems)", flush=True)

if args.preview or args.refresh:
    execute(ROOT / ".lake/build/lib/lean")
else:
    with tempfile.TemporaryDirectory(prefix="polylog-audit-") as directory:
        execute(Path(directory).resolve())
