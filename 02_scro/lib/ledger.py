"""Requirement ledger and op-spec registry."""
from __future__ import annotations

import time
from dataclasses import dataclass, field
from typing import Any, Callable, Mapping

from .typed import JsonObject, StreamingStat, TimingAccumulator, jsonable_object


@dataclass
class Requirement:
    code: str
    title: str
    satisfied: bool = False
    evidence: list[str] = field(default_factory=list)
    detail: str = ""


class RequirementLedger:
    """Ordered ledger of obligations with pass/fail/skip bookkeeping."""

    def __init__(self) -> None:
        self._items: dict[str, Requirement] = {}
        self._timings = TimingAccumulator()

    def declare(self, code: str, title: str) -> Requirement:
        req = self._items.setdefault(code, Requirement(code=code, title=title))
        return req

    def satisfy(self, code: str, *, evidence: str | None = None, detail: str = "") -> Requirement:
        req = self._items[code]
        req.satisfied = True
        if evidence:
            req.evidence.append(evidence)
        if detail:
            req.detail = detail
        return req

    def fail(self, code: str, detail: str) -> Requirement:
        req = self._items[code]
        req.satisfied = False
        req.detail = detail
        return req

    def time(self, key: str, elapsed_s: float) -> None:
        self._timings.record(key, elapsed_s)

    @property
    def all_satisfied(self) -> bool:
        return bool(self._items) and all(r.satisfied for r in self._items.values())

    def to_dict(self) -> JsonObject:
        return {
            "requirements": {
                code: {
                    "title": req.title,
                    "satisfied": req.satisfied,
                    "evidence": list(req.evidence),
                    "detail": req.detail,
                }
                for code, req in self._items.items()
            },
            "all_satisfied": self.all_satisfied,
            "timings_ms": self._timings.summary(),
        }


@dataclass(frozen=True)
class OpSpec:
    code: str
    description: str
    required_kwargs: tuple[str, ...]
    handler: Callable[..., Mapping[str, Any]]


class OpRegistry:
    """Registry of flat SCRO ops with alias resolution and kwargs validation."""

    def __init__(self) -> None:
        self._ops: dict[str, OpSpec] = {}
        self._aliases: dict[str, str] = {}

    def register(self, spec: OpSpec, aliases: tuple[str, ...] = ()) -> OpSpec:
        if spec.code in self._ops:
            raise ValueError(f"duplicate op code {spec.code!r}")
        self._ops[spec.code] = spec
        for alias in aliases:
            if alias in self._aliases or alias in self._ops:
                raise ValueError(f"duplicate op alias {alias!r}")
            self._aliases[alias] = spec.code
        return spec

    def canonical_code(self, name: str) -> str:
        return self._aliases.get(name, name)

    def lookup(self, name: str) -> OpSpec:
        code = self.canonical_code(name)
        if code not in self._ops:
            raise KeyError(f"unknown SCRO op {name!r}")
        return self._ops[code]

    def canonical_kwargs(self, name: str, kwargs: Mapping[str, Any]) -> JsonObject:
        spec = self.lookup(name)
        missing = [k for k in spec.required_kwargs if k not in kwargs]
        if missing:
            raise KeyError(f"op {spec.code!r} missing required kwargs {missing}")
        return jsonable_object(kwargs)

    def dispatch(self, name: str, kwargs: Mapping[str, Any]) -> JsonObject:
        spec = self.lookup(name)
        canon = self.canonical_kwargs(name, kwargs)
        t0 = time.perf_counter()
        out = dict(spec.handler(**canon))
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        out.setdefault("op", spec.code)
        out.setdefault("elapsed_ms", round(elapsed_ms, 6))
        return jsonable_object(out)

    def names(self) -> list[str]:
        return sorted(self._ops.keys())


def make_stat_report(values: list[float]) -> JsonObject:
    stat = StreamingStat()
    for v in values:
        stat.add(v)
    return stat.to_dict()
