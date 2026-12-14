#!/usr/bin/env python3
"""Verify the source hashes and the paper's declaration table. Python 3.9+."""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def check_files():
    lines = (ROOT / "anc/sources.sha256").read_text().splitlines()
    for line in lines:
        expected, path = line.split("  ", 1)
        if hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Wrong source hash for {path}")
    print(f"Verified {len(lines)} Lean source hashes.")


def from_paper(paper):
    rows = []
    for text in paper.read_text().splitlines():
        header = re.fullmatch(r"\\sourcefile\{([^}]+)\}\{([^}]+)\}", text)
        if header:
            path, namespace = header.groups()
        if text.startswith(r"\entry"):
            entry = re.fullmatch(r"\\entry\{(\d+)\}\{([^}]+)\}\{(.*)\}", text)
            if not entry:
                raise SystemExit(f"Unrecognized table row: {text}")
            line, name, conclusion = entry.groups()
            name = name.replace(r"\_", "_")
            rows.append([path, int(line), namespace + "." + name, conclusion])
    return rows


def check_rows(rows):
    # These indexed files use explicit namespace and end commands.
    # Require a declaration at the stated line, including its exact identifier.
    seen = set()
    for path, number, name, conclusion in rows:
        source = (ROOT / path).read_text().splitlines()
        namespaces = []
        for line in source[:number - 1]:
            if line.startswith("namespace "):
                namespaces.append(line.split()[1])
            elif line.startswith("end ") and namespaces:
                namespaces.pop()
        decl = re.match(r"^(?:@\[simp\] )?(?:def|theorem|abbrev) (\S+)", source[number - 1])
        if not decl or ".".join(namespaces + [decl[1]]) != name or name in seen:
            raise SystemExit(f"Invalid declaration: {path} line {number} {name}")
        seen.add(name)
    print(f"Verified {len(seen)} distinct declaration locations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", nargs="?", type=Path, help="Optional path to main.tex")
    args = parser.parse_args()
    check_files()
    rows = json.loads((ROOT / "anc/declarations.json").read_text())["rows"]
    check_rows(rows)
    if args.paper:
        if rows != from_paper(args.paper):
            raise SystemExit("The paper and companion declaration tables differ.")
        print("The paper table matches in full, including row order and conclusions.")
