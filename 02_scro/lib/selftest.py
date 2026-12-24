"""Deterministic certificate fixture registry for the GNS SCRO stack.

Each fixture is a pure generator producing a certificate dict; the harness
reports which fixtures the validator must accept or reject. This replaces the
reference project's pytest-suite parsing with an in-process fixture table.
"""
from __future__ import annotations

import copy
from dataclasses import dataclass, field
from typing import Any, Callable, Mapping

from .typed import JsonObject, sha256_json

CERT_SCHEMA = "scro-gns-certificate-v1"
VALIDATOR_VERSION = "1.0.0"
SCOPE = "FINITE_DIMENSIONAL_ONLY"
STATUS = "SCRO_CERTIFIED"
REQUIRED_FIELDS = (
    "schema",
    "validator_version",
    "source_commit",
    "script_sha256",
    "config_hash",
    "seed",
    "dimensions",
    "input_hashes",
    "environment",
    "scope",
    "status",
    "theorem_proved",
    "metrics_digest",
    "thresholds",
    "certificate_sha256",
)


def _base_certificate(
    *,
    dim_V: int,
    rank_q: int,
    seed: int,
    source_commit: str,
    script_sha256: str,
    config_hash: str,
    metrics_digest: Mapping[str, Any] | None = None,
) -> JsonObject:
    body: JsonObject = {
        "schema": CERT_SCHEMA,
        "validator_version": VALIDATOR_VERSION,
        "source_commit": source_commit,
        "script_sha256": script_sha256,
        "config_hash": config_hash,
        "seed": int(seed),
        "dimensions": {
            "dim_V": int(dim_V),
            "rank_q": int(rank_q),
            "nullity": int(dim_V) - int(rank_q),
        },
        "input_hashes": {
            "K_sha256": "0" * 64,
            "B_sha256": "1" * 64,
            "C_sha256": "2" * 64,
        },
        "environment": {"python_version": "fixture", "numpy_version": "fixture"},
        "scope": SCOPE,
        "status": STATUS,
        "theorem_proved": False,
        "metrics_digest": dict(
            metrics_digest
            or {
                "herm_residual_K": 0.0,
                "herm_residual_B": 0.0,
                "min_eig_A_raw": 1.0e-3,
                "max_eig_A_raw": 1.0,
                "H_min_eig_raw": 0.0,
                "matrix_semigroup_err": 3.0e-15,
            }
        ),
        "thresholds": {"herm_rtol": 1.0e-12},
    }
    body["certificate_sha256"] = sha256_json(body)
    return body


def _resign(cert: JsonObject) -> JsonObject:
    body = {k: v for k, v in cert.items() if k != "certificate_sha256"}
    cert["certificate_sha256"] = sha256_json(body)
    return cert


def _mut(fn: Callable[[JsonObject], Any]) -> Callable[[JsonObject], JsonObject]:
    def apply(cert: JsonObject) -> JsonObject:
        fn(cert)
        return cert

    return apply


@dataclass(frozen=True)
class Fixture:
    label: str
    expect_accept: bool
    reason_prefix: str
    build: Callable[[JsonObject], JsonObject]
    tags: tuple[str, ...] = field(default_factory=tuple)


def _valid_fixtures() -> tuple[Fixture, ...]:
    def same(cert: JsonObject) -> JsonObject:
        return _resign(cert)

    def reseeded(cert: JsonObject) -> JsonObject:
        cert["seed"] = 7
        return _resign(cert)

    def fresh_digest(cert: JsonObject) -> JsonObject:
        cert["metrics_digest"] = dict(cert["metrics_digest"])
        cert["metrics_digest"]["matrix_semigroup_err"] = 1.0e-14
        return _resign(cert)

    return (
        Fixture("valid_primary", True, "ok", same),
        Fixture("valid_reseeded", True, "ok", reseeded),
        Fixture("valid_fresh_digest", True, "ok", fresh_digest),
    )


def _invalid_fixtures() -> tuple[Fixture, ...]:
    return (
        Fixture("non_dict", False, "certificate_not_dict", lambda c: ["not-a-cert"]),
        Fixture(
            "missing_field",
            False,
            "missing_fields",
            lambda c: {k: v for k, v in c.items() if k != "thresholds"},
        ),
        Fixture("bad_schema", False, "bad_schema", _mut(lambda c: c.__setitem__("schema", "other"))),
        Fixture(
            "bad_validator_version",
            False,
            "validator_version_mismatch",
            _mut(lambda c: c.__setitem__("validator_version", "0.0.1")),
        ),
        Fixture(
            "stale_source_commit",
            False,
            "stale_source_commit",
            _mut(lambda c: c.__setitem__("source_commit", "deadbeef")),
        ),
        Fixture(
            "script_mismatch",
            False,
            "script_sha256_mismatch",
            _mut(lambda c: c.__setitem__("script_sha256", "f" * 64)),
        ),
        Fixture(
            "scope_upgrade",
            False,
            "illegal_scope_upgrade",
            _mut(lambda c: c.__setitem__("scope", "INFINITE_DIMENSIONAL")),
        ),
        Fixture("status_upgrade", False, "illegal_status", _mut(lambda c: c.__setitem__("status", "THEOREM_PROVED"))),
        Fixture(
            "theorem_proved_true",
            False,
            "theorem_proved_must_be_false",
            _mut(lambda c: c.__setitem__("theorem_proved", True)),
        ),
        Fixture("seed_bool", False, "invalid_seed", _mut(lambda c: c.__setitem__("seed", True))),
        Fixture(
            "dims_schema",
            False,
            "invalid_dimensions_schema",
            _mut(lambda c: c.__setitem__("dimensions", {"dim_V": 10, "rank_q": 6})),
        ),
        Fixture(
            "dims_values",
            False,
            "invalid_dimension_values",
            _mut(lambda c: c["dimensions"].__setitem__("rank_q", -1)),
        ),
        Fixture(
            "dims_sum",
            False,
            "dimension_sum_mismatch",
            _mut(lambda c: c["dimensions"].__setitem__("nullity", 99)),
        ),
        Fixture(
            "input_hashes_shape",
            False,
            "invalid_input_hashes",
            _mut(lambda c: c.__setitem__("input_hashes", {"K_sha256": "x"})),
        ),
        Fixture(
            "wrong_input_hash",
            False,
            "input_hash_mismatch",
            _mut(lambda c: c["input_hashes"].__setitem__("K_sha256", "b" * 64)),
        ),
        Fixture(
            "metrics_not_dict",
            False,
            "invalid_metrics_digest",
            _mut(lambda c: c.__setitem__("metrics_digest", [1, 2, 3])),
        ),
        Fixture(
            "nonfinite_metric",
            False,
            "nonfinite_or_bad_type:herm_residual_K",
            _mut(lambda c: c["metrics_digest"].__setitem__("herm_residual_K", float("nan"))),
        ),
        Fixture(
            "unserializable_body",
            False,
            "unserializable_or_nonfinite_body",
            _mut(lambda c: c.__setitem__("environment", object())),
        ),
        Fixture(
            "tampered_hash",
            False,
            "certificate_sha256_tampered",
            _mut(lambda c: c.__setitem__("certificate_sha256", "0" * 64)),
        ),
    )


def registry() -> tuple[Fixture, ...]:
    return _valid_fixtures() + _invalid_fixtures()


def run_fixture_suite(
    validate: Callable[[Any], tuple[bool, str]],
    base: Mapping[str, Any],
) -> JsonObject:
    """Run all fixtures against ``validate``; report acceptance/rejection leaks."""
    v_total = v_ok = v_bad = 0
    i_total = i_rejected = i_leaks = 0
    failures: list[str] = []
    leaks: list[str] = []
    for item in registry():
        cert = item.build(copy.deepcopy(dict(base)))
        ok, reason = validate(cert)
        if item.expect_accept:
            v_total += 1
            if ok:
                v_ok += 1
            else:
                v_bad += 1
                failures.append(f"{item.label}: expected accept, got {reason}")
        else:
            i_total += 1
            if ok:
                i_leaks += 1
                leaks.append(item.label)
            elif not str(reason).startswith(item.reason_prefix):
                v_bad += 1
                failures.append(f"{item.label}: expected {item.reason_prefix}, got {reason}")
            else:
                i_rejected += 1
    return {
        "valid_certificates": {
            "total": v_total,
            "accepted": v_ok,
            "rejected": v_total - v_ok,
            "failures": failures,
        },
        "invalid_certificates": {
            "total": i_total,
            "rejected": i_total - i_leaks,
            "incorrectly_accepted": i_leaks,
            "leaks": leaks,
        },
        "passed": not failures and not leaks,
    }


def fixture_names() -> list[str]:
    return [f.label for f in registry()]
