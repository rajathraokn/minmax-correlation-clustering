#!/usr/bin/env python3
"""Check the upstream machine and ellipsoid sources without network access."""
from argparse import ArgumentParser
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
COMMIT = "231fff3d84657fd4e36282e32c099d048bbe6b68"
EARLIER_RELEASE = "15bf72c12d35413a3a0120a550469e27dc597cb9"
GROUPS = {
    "TapeSources.json": ("PBase", "PArith"),
    "BitSources.json": ("PWord", "PLumen", "PRay", "PGlow"),
    "FlightSources.json": ("PWing", "PFlight", "PCramer", "PLumen", "PWord", "PGlow", "PRay"),
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def earlier_file(directory, name):
    if directory is not None:
        return (directory / name).read_bytes()
    result = subprocess.run(
        ["git", "-C", str(ROOT), "cat-file", "blob", f"{EARLIER_RELEASE}:machine/{name}"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    require(result.returncode == 0,
            f"Missing {name} at {EARLIER_RELEASE}. Use a full clone or pass --machine.")
    return result.stdout


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("vendor", type=Path, help="the lean/ directory of the pinned openai/math checkout")
    parser.add_argument("--machine", type=Path,
                        help="read the earlier machine directory from disk instead of Git history")
    args = parser.parse_args()
    earlier = json.loads(earlier_file(args.machine, "PROVENANCE.json"))
    origin = earlier["origins"]["openai-math"]
    require(origin["commit"] == COMMIT and origin["repository"] == "https://github.com/openai/math",
            "Wrong release or OpenAI source commit")
    files, modules = set(), set()
    for name, sources in GROUPS.items():
        selected = json.loads((ROOT / name).read_text())
        require(selected, f"Empty source list in {name}")
        expected = {}
        for module in sources:
            ref = earlier["modules"][module]
            contents = earlier_file(args.machine, module + ".lean")
            require(hashlib.sha256(contents).hexdigest() == ref["sha256"],
                    f"Earlier module changed: {module}")
            modules.add(module)
            for record in ref["upstream_files"]:
                if record["origin"] != "openai-math":
                    continue
                key = record["path"].removeprefix("lean/")
                pair = (record["git_blob"], record["sha256"])
                require(expected.setdefault(key, pair) == pair, f"Ambiguous source: {key}")
        for key, blob in selected.items():
            require(key in expected, f"Unmatched source: {key}")
            raw = (args.vendor / key).read_bytes()
            git = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
            require(blob == git and expected[key] == (git, hashlib.sha256(raw).hexdigest()),
                    f"Source mismatch: {key}")
            files.add(key)
        print(f"{name}: verified {len(selected)} entries")
    print(f"Verified {len(files)} distinct upstream machine files and {len(modules)} earlier modules.")
    box = json.loads((ROOT / "BoxSources.json").read_text())
    require(box, "Empty ellipsoid source list")
    for key, blob in box.items():
        raw = (args.vendor / key).read_bytes()
        git = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
        require(blob == git, f"Ellipsoid source mismatch: {key}")
    print(f"BoxSources.json: verified {len(box)} entries")


if __name__ == "__main__":
    main()

