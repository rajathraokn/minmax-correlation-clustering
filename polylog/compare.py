#!/usr/bin/env python3
"""Compare kernel replay results. By default require two clean builds."""
import argparse
from pathlib import Path
import re

def read(path, allow_refresh):
    log = Path(path).read_text()
    done = re.search(r"^(PASS|REFRESH) with kernel replay \((\d+) modules, (\d+) audited theorems\)\s*\Z", log, re.M)
    if not done:
        raise SystemExit(f"{path} lacks a successful kernel replay")
    if done[1] == "REFRESH" and not allow_refresh:
        raise SystemExit(f"{path} is an incremental build. Use --allow-refresh to include it.")
    mods = set(re.findall(r"^(?:loaded|replaying) ([\w.]+)(?: \(\d+ constants\))?$", log, re.M))
    checked = set(re.findall(r"^checking ([\w.]+)$", log, re.M))
    if not checked <= mods or (done[1] == "PASS" and mods != checked):
        raise SystemExit(f"{path} has inconsistent compilation and replay lists")
    thms = dict(re.findall(r"^'([\w.]+)' (depends on axioms: \[[^\]]+\]|does not depend on any axioms)$", log, re.M))
    if not mods or not thms or (len(mods), len(thms)) != (int(done[2]), int(done[3])):
        raise SystemExit(f"{path} has an incomplete module or theorem list")
    source = re.search(r"^Source SHA256 ([0-9a-f]{64})$", log, re.M)
    return mods, thms, source[1] if source else None

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("previous")
parser.add_argument("current")
parser.add_argument("--allow-refresh", action="store_true", help="accept incremental builds with full replay")
parser.add_argument("--same-source", action="store_true", help="require the same source digest and declarations")
args = parser.parse_args()
old, before, digest = read(args.previous, args.allow_refresh)
new, after, current = read(args.current, args.allow_refresh)
if args.same_source and (not digest or digest != current or old != new or before != after):
    raise SystemExit("The source digests, replayed modules or audited declarations differ")
for label, a, b in [("modules", old, new), ("theorems", set(before), set(after))]:
    print(f"{label} added", sorted(b-a))
    print(f"{label} removed", sorted(a-b))
changes = {k: (before[k],after[k]) for k in before.keys() & after.keys() if before[k] != after[k]}
print("axiom changes", changes)
if old-new or before.keys()-after.keys() or changes:
    raise SystemExit("Review missing items or changed dependencies")
print(f"Retained {len(before)} audited declarations with the same axiom lists.")
