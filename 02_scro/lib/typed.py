"""Typed SCRO primitives for the GNS SCRO stack.

Kept transport-agnostic: no numpy, no Lean, no reference-project imports.
Provides JSON hardening, deterministic serialization, streaming statistics,
gate evaluation with fail-closed semantics, and the client/PLP error algebra.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import tempfile
import time
from dataclasses import dataclass, field
from typing import Any, Literal, Mapping, Protocol, Sequence

JsonValue = Any
JsonObject = dict[str, Any]

Verdict = Literal["PASS", "FAIL", "NOT_EVALUATED"]
_REQUIRED_GATE_KEYS = ("status", "detail", "metrics", "thresholds", "evidence")


class ScroTransportError(RuntimeError):
    """Raised when a flat SCRO request does not answer ``ok: true``."""


class ScroLicenceError(RuntimeError):
    """Raised when the certificate licence/scope guard rejects a request."""


# --------------------------------------------------------------------------- #
# JSON hardening
# --------------------------------------------------------------------------- #
def jsonable(value: Any) -> JsonValue:
    """Convert numpy-ish objects into strict JSON values (rejecting NaN/inf)."""
    if value is None or isinstance(value, (str, bool, int)):
        return value
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError("non-finite float cannot be serialized")
        return value
    if isinstance(value, Mapping):
        return {str(k): jsonable(v) for k, v in value.items()}
    if isinstance(value, (list, tuple, set)):
        return [jsonable(v) for v in value]
    if hasattr(value, "tolist"):
        return jsonable(value.tolist())
    if hasattr(value, "item"):
        return jsonable(value.item())
    raise TypeError(f"value of type {type(value).__name__} is not JSON-serializable")


def jsonable_object(mapping: Mapping[str, Any]) -> JsonObject:
    out = jsonable(mapping)
    if not isinstance(out, dict):
        raise TypeError("expected a mapping")
    return out


def dumps_line(payload: Any) -> str:
    return json.dumps(jsonable(payload), sort_keys=True, separators=(",", ":"), allow_nan=False)


def canonical_json(payload: Any) -> str:
    return json.dumps(jsonable(payload), sort_keys=True, separators=(",", ":"), allow_nan=False)


def sha256_json(payload: Any) -> str:
    return hashlib.sha256(canonical_json(payload).encode("utf-8")).hexdigest()


def write_json(path: Any, payload: Any) -> str:
    """Write strict JSON atomically (tmp + os.replace) and return its sha256."""
    text = json.dumps(jsonable(payload), sort_keys=True, indent=2, allow_nan=False) + "\n"
    path = str(path)
    directory = os.path.dirname(os.path.abspath(path))
    os.makedirs(directory, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".scro_json_", dir=directory)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(text)
        os.replace(tmp, path)
    except BaseException:
        if os.path.exists(tmp):
            os.unlink(tmp)
        raise
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    with open(path + ".sha256", "w", encoding="utf-8") as sidecar:
        sidecar.write(f"{digest}  {os.path.basename(path)}\n")
    return digest


def peak_rss_mb() -> float:
    """Resident set size in MiB on POSIX (0.0 when unavailable)."""
    try:
        import resource

        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    except Exception:  # pragma: no cover - platform dependent
        return 0.0
    # macOS reports bytes, Linux reports kilobytes.
    import sys

    return round(rss / (1024.0 * 1024.0 if sys.platform == "darwin" else 1024.0), 3)


def now_utc_iso() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def as_float(value: Any, default: float = 0.0) -> float:
    try:
        out = float(value)
    except (TypeError, ValueError):
        return default
    return out if math.isfinite(out) else default


def as_int(value: Any, default: int = 0) -> int:
    try:
        return int(value)
    except (TypeError, ValueError):
        return default


def as_str(value: Any, default: str = "") -> str:
    return value if isinstance(value, str) else default


def as_mapping(value: Any) -> Mapping[str, Any]:
    return value if isinstance(value, Mapping) else {}


# --------------------------------------------------------------------------- #
# Streaming statistics
# --------------------------------------------------------------------------- #
class StreamingStat:
    """Welford online mean/variance plus a bounded reservoir for percentiles."""

    def __init__(self, reservoir: int = 4096) -> None:
        self.count = 0
        self.total = 0.0
        self.mean = 0.0
        self._m2 = 0.0
        self.min_value = math.inf
        self.max_value = -math.inf
        self._samples: list[float] = []
        self._reservoir = max(1, int(reservoir))

    def add(self, value: float) -> None:
        x = float(value)
        if not math.isfinite(x):
            raise ValueError("StreamingStat rejects non-finite values")
        self.count += 1
        self.total += x
        delta = x - self.mean
        self.mean += delta / self.count
        self._m2 += delta * (x - self.mean)
        self.min_value = min(self.min_value, x)
        self.max_value = max(self.max_value, x)
        if len(self._samples) < self._reservoir:
            self._samples.append(x)
        else:  # deterministic thinning keeps the reservoir bounded
            self._samples[self.count % self._reservoir] = x

    def _percentile(self, q: float) -> float:
        if not self._samples:
            return 0.0
        ordered = sorted(self._samples)
        idx = min(len(ordered) - 1, max(0, int(round(q * (len(ordered) - 1)))))
        return ordered[idx]

    def to_dict(self, scale: float = 1.0) -> JsonObject:
        s = float(scale)
        std = math.sqrt(self._m2 / self.count) if self.count > 1 else 0.0
        return {
            "count": self.count,
            "total": self.total * s,
            "mean": self.mean * s,
            "std": std * s,
            "min": (self.min_value * s) if self.count else 0.0,
            "median": self._percentile(0.5) * s,
            "p95": self._percentile(0.95) * s,
            "max": (self.max_value * s) if self.count else 0.0,
            "percentiles_exact": len(self._samples) < self._reservoir,
        }


class TimingAccumulator:
    """Accumulates wall-clock timings (seconds in, milliseconds out)."""

    def __init__(self) -> None:
        self._stats: dict[str, StreamingStat] = {}

    def record(self, key: str, elapsed_s: float) -> None:
        self._stats.setdefault(key, StreamingStat()).add(elapsed_s)

    def summary(self) -> JsonObject:
        return {key: stat.to_dict(1000.0) for key, stat in sorted(self._stats.items())}


# --------------------------------------------------------------------------- #
# Gate evaluation (fail-closed)
# --------------------------------------------------------------------------- #
@dataclass(frozen=True)
class GateEvaluation:
    verdict: Verdict
    gates: JsonObject
    failed: tuple[str, ...]
    missing: tuple[str, ...]

    @property
    def ok(self) -> bool:
        return self.verdict == "PASS"


def evaluate_gates(metadata: Mapping[str, Any], expected: Sequence[str]) -> GateEvaluation:
    """Fail-closed gate evaluation: only a literal ``True`` passes."""
    gates = as_mapping(metadata.get("gates"))
    missing = tuple(name for name in expected if name not in gates)
    failed: list[str] = []
    for name in expected:
        if name in gates and gates[name] is not True:
            failed.append(name)
    if not expected:
        verdict: Verdict = "NOT_EVALUATED"
    elif missing or failed:
        verdict = "FAIL"
    else:
        verdict = "PASS"
    return GateEvaluation(verdict, jsonable_object(gates), tuple(failed), missing)


def validate_gate_record(name: str, gate: Mapping[str, Any]) -> list[str]:
    """Validate the SPEC 6.4 gate record shape; return a list of problems."""
    problems: list[str] = []
    missing = [k for k in _REQUIRED_GATE_KEYS if k not in gate]
    if missing:
        problems.append(f"{name}: missing keys {missing}")
    extra = [k for k in gate if k not in _REQUIRED_GATE_KEYS]
    if extra:
        problems.append(f"{name}: unexpected keys {extra}")
    if gate.get("status") == "PROVEN":
        problems.append(f"{name}: numerical gate may not report PROVEN")
    if gate.get("status") not in ("PASS", "FAIL", "NOT_RUN", "NOT_ESTABLISHED"):
        problems.append(f"{name}: illegal status {gate.get('status')!r}")
    if not isinstance(gate.get("evidence"), list) or not gate.get("evidence"):
        problems.append(f"{name}: evidence must be a non-empty list")
    return problems


# --------------------------------------------------------------------------- #
# Client (thin, transport-agnostic)
# --------------------------------------------------------------------------- #
@dataclass(frozen=True)
class EngineHandle:
    name: str
    version: str
    transport: str = "python"


@dataclass
class ScroClient:
    """Ledger-aware client around a flat request/response transport."""

    transport: Any
    engine: EngineHandle
    _ledger: dict[str, int] = field(default_factory=dict)

    @classmethod
    def open(cls, transport: Any, *, name: str, version: str) -> "ScroClient":
        return cls(transport=transport, engine=EngineHandle(name, version))

    def _flat(self, request: Mapping[str, Any]) -> JsonObject:
        res = self.transport(dict(request))
        if not isinstance(res, Mapping) or res.get("ok") is not True:
            raise ScroTransportError(f"SCRO transport failure for {request.get('op')!r}: {res!r}")
        return jsonable_object({k: v for k, v in res.items() if k != "ok"})

    def _call(self, op: str, payload: Mapping[str, Any]) -> JsonObject:
        self._ledger[op] = self._ledger.get(op, 0) + 1
        return self._flat({"op": op, "payload": dict(payload)})

    @property
    def ledger(self) -> JsonObject:
        return dict(sorted(self._ledger.items()))

    def call(self, op: str, payload: Mapping[str, Any] | None = None) -> JsonObject:
        return self._call(op, payload or {})

    def __enter__(self) -> "ScroClient":
        return self

    def __exit__(self, *exc: Any) -> None:
        self.close()

    def close(self) -> None:
        self._ledger.clear()


class LedgerLike(Protocol):  # pragma: no cover - typing aid
    def record(self, key: str, elapsed_s: float) -> None: ...


def utc_stamp() -> str:
    return now_utc_iso()
