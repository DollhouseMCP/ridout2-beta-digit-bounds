#!/usr/bin/env python3
"""Materialize a SHA-256-checked subset of openai/math. Python 3.9+."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import tarfile
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
COMMIT = json.loads((ROOT / "anc/verification.json").read_text())["upstream"]["commit"]
URL = f"https://codeload.github.com/openai/math/tar.gz/{COMMIT}"
PREFIX = f"math-{COMMIT}/lean/"


def check(path, data):
    if hashlib.sha256(data).hexdigest() != expected[path]:
        raise SystemExit(f"SHA-256 mismatch for {path}")


def install(path, data):
    check(path, data)
    dest = ROOT / "periods" / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open("xb") as output:
        output.write(data)
    pending.remove(path)


def select(mode):
    scopes = {"direct": ["direct"], "main": ["direct", "main"],
              "optional": ["direct", "main", "optional"]}
    with (ROOT / "anc/openai.tsv").open() as source:
        return {row["path"]: row["sha256"] for row in csv.DictReader(source, delimiter="\t")
                if row["slice"] in scopes[mode]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=("direct", "main", "optional"))
    parser.add_argument("--lean-dir", type=Path, help="Use a local checkout's lean directory")
    args = parser.parse_args()
    expected = select(args.scope)
    pending = set(expected)
    for name in expected:
        dest = ROOT / "periods" / name
        if dest.exists():
            check(name, dest.read_bytes())
            pending.remove(name)
    if args.lean_dir:
        for name in sorted(pending):
            install(name, (args.lean_dir / name).read_bytes())
    elif pending:
        with urllib.request.urlopen(URL, timeout=180) as source, \
                tarfile.open(fileobj=source, mode="r|gz") as archive:
            for entry in archive:
                if not entry.isfile() or not entry.name.startswith(PREFIX):
                    continue
                name = entry.name[len(PREFIX):]
                if name in pending:
                    install(name, archive.extractfile(entry).read())
                    if not pending:
                        break
    if pending:
        raise SystemExit(f"Missing {len(pending)} files, first: {min(pending)}")
    print(f"Verified {len(expected)} openai/math modules at {COMMIT}.")
