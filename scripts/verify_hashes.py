#!/usr/bin/env python3
"""Verify artifacts against artifacts/run-manifest.json and *.sha256 sidecars."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    man_path = ROOT / "artifacts/run-manifest.json"
    if not man_path.exists():
        print("verify_hashes: artifacts/run-manifest.json not found")
        return 1
    manifest = json.loads(man_path.read_text(encoding="utf-8"))["files"]

    problems = 0
    for rel, expected in manifest.items():
        path = ROOT / rel
        if not path.exists():
            print(f"MISSING  {rel}")
            problems += 1
            continue
        got = sha256(path)
        if got != expected:
            print(f"MISMATCH {rel} expected={expected} got={got}")
            problems += 1
            continue
        sidecar = path.with_suffix(path.suffix + ".sha256")
        if sidecar.exists():
            side = sidecar.read_text(encoding="utf-8").split()[0].strip()
            if side != expected:
                print(f"SIDECAR  {rel} sidecar={side} manifest={expected}")
                problems += 1
                continue
        print(f"OK       {rel}")

    print("verify_hashes:", "OK" if problems == 0 else f"{problems} problem(s)")
    return 0 if problems == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
