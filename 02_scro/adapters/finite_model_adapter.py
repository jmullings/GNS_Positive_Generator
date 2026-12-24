"""Bind the Part I naive model to the Part II SCRO typed layer.

Single-engine adapter pattern: a single engine
facade exposes the finite-model primitives, while the ops below are pure
functions over that facade so the SCRO layer never imports project internals
directly.
"""
from __future__ import annotations

import hashlib
import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping

REPO_ROOT = Path(__file__).resolve().parents[2]
PART1_DIR = REPO_ROOT / "01_naive_computational"

if str(PART1_DIR) not in sys.path:
    sys.path.insert(0, str(PART1_DIR))

import gns_finite_model as model  # noqa: E402


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


@dataclass(frozen=True)
class Part1Artifacts:
    diag: Mapping[str, Any]
    instance: Any
    primary_report: Mapping[str, Any]
    script_sha256: str
    config_hash: str
    source_commit: str


def default_config(seed: int) -> dict[str, Any]:
    return {
        "dim_V": 10,
        "rank_q": 6,
        "scale": 1.0,
        "seed": int(seed),
        "lam_c_primary": [0.20, 0.34, 0.50, 0.68, 0.85, 1.0],
    }


def load_part1(seed: int = 20261224) -> Part1Artifacts:
    config = default_config(seed)
    script_sha256 = sha256_bytes(Path(model.__file__).read_bytes())
    source_commit = model._git_commit()
    diag, instance, primary = model.run_part_1_naive_computational(
        config, source_commit, "scro-lib"
    )
    return Part1Artifacts(
        diag=diag,
        instance=instance,
        primary_report=primary,
        script_sha256=script_sha256,
        config_hash=model._sha256_json(config),
        source_commit=source_commit,
    )


def build_primary_certificate(artifacts: Part1Artifacts) -> dict[str, Any]:
    return model.build_scro_certificate(
        artifacts.instance,
        artifacts.diag,
        artifacts.source_commit,
        artifacts.script_sha256,
        artifacts.config_hash,
    )


def validate_certificate(cert: Mapping[str, Any], artifacts: Part1Artifacts) -> tuple[bool, str]:
    return model.validate_scro_certificate(
        cert,
        expected_source_commit=artifacts.source_commit,
        expected_script_sha256=artifacts.script_sha256,
        expected_input_hashes=input_hashes(artifacts.instance),
        expected_dims=expected_dims(artifacts.instance),
    )


def expected_dims(instance: Any) -> dict[str, int]:
    dim_V = int(instance.dim_V)
    rank_q = int(instance.rank_q)
    return {"dim_V": dim_V, "rank_q": rank_q, "nullity": dim_V - rank_q}


def input_hashes(instance: Any) -> dict[str, str]:
    return {
        "K_sha256": model._sha256_array(instance.K),
        "B_sha256": model._sha256_array(instance.B),
        "C_sha256": model._sha256_array(instance.C),
    }


def summarize_instance(instance: Any) -> dict[str, Any]:
    import numpy as np

    return {
        "dim_V": int(instance.dim_V),
        "rank_q": int(instance.rank_q),
        "seed": int(instance.seed),
        "scale": float(instance.scale),
        "K_trace": float(np.trace(instance.K).real),
        "B_trace": float(np.trace(instance.B).real),
        "lam_c": [float(x) for x in instance.lam_c],
    }
