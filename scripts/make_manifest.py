#!/usr/bin/env python3
"""Write artifacts/run-manifest.json and artifacts/sha256-manifest.txt."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "artifacts"

TRACKED = [
    "01_naive_computational/reports/gns_finite_diagnostic.json",
    "02_scro/certificates/primary_certificate.json",
    "02_scro/reports/scro_audit.json",
    "artifacts/gns_project_report.json",
]


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    manifest = {}
    for rel in TRACKED:
        p = ROOT / rel
        if not p.exists():
            print(f"missing artifact: {rel}")
            return 1
        manifest[rel] = sha256(p)

    (ART / "run-manifest.json").write_text(
        json.dumps({"schema": "gns-run-manifest-v1", "files": manifest}, indent=2) + "\n",
        encoding="utf-8",
    )
    (ART / "sha256-manifest.txt").write_text(
        "".join(f"{digest}  {rel}\n" for rel, digest in manifest.items()),
        encoding="utf-8",
    )
    print("make_manifest: wrote", len(manifest), "entries")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
