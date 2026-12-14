#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
target=vendor/chudnovsky

verify_snapshot() {
  python3 - "$1" <<'PYTHON'
import hashlib
import json
from pathlib import Path
import sys

root = Path(sys.argv[1])
manifest = (root / "SOURCE-MANIFEST.json").read_bytes()
expected = "de28851d30741dd56cc1bcc39ff3b442d6d5fc06738ee5baa4267553d3816f03"
if hashlib.sha256(manifest).hexdigest() != expected:
    raise SystemExit("The Chudnovsky source manifest does not match its SHA-256 pin.")
verifier = "scripts/verify_snapshot.py"
entry = next(item for item in json.loads(manifest)["files"] if item["path"] == verifier)
if hashlib.sha256((root / verifier).read_bytes()).hexdigest() != entry["sha256"]:
    raise SystemExit("The upstream snapshot verifier does not match the frozen manifest.")
PYTHON
  python3 "$1/scripts/verify_snapshot.py"
}

if [[ -e "$target" ]]; then
  verify_snapshot "$target"
  exit
fi

mkdir -p vendor
temp=$(mktemp -d vendor/.chudnovsky.XXXXXXXX)
trap 'rm -rf "$temp"' EXIT
archive="$temp/source.tar.gz"
if [[ ${1:-} ]]; then
  cp "$1" "$archive"
else
  curl --fail --silent --show-error --location --retry 3 \
    https://arxiv.org/src/2610.26539v1 -o "$archive"
fi
python3 - "$archive" <<'PYTHON'
import hashlib
from pathlib import Path
import sys

archive = Path(sys.argv[1])
expected = "afdeb9e8aafa4476fac151a1efd1fd2472aa87b16ee33b837bc5462b369d1fce"
if hashlib.sha256(archive.read_bytes()).hexdigest() != expected:
    raise SystemExit("The Chudnovsky source archive does not match its SHA-256 pin.")
PYTHON
tar -xzf "$archive" -C "$temp" anc/lean
verify_snapshot "$temp/anc/lean"
mv "$temp/anc/lean" "$target"
