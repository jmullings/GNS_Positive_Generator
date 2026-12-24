"""Tests for the Part II SCRO typed layer, adapter and audit CLI."""
from __future__ import annotations

import copy
import json
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRO_DIR = REPO_ROOT / "02_scro"
PART1_DIR = REPO_ROOT / "01_naive_computational"
for _p in (str(REPO_ROOT), str(SCRO_DIR), str(PART1_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

sys.path.insert(0, str(SCRO_DIR))
from lib import analysis, interface, latent, ledger, selftest, typed  # noqa: E402
from adapters import finite_model_adapter as adapter  # noqa: E402
from validators import validate_scro as audit_cli  # noqa: E402

ARTIFACTS = adapter.load_part1()
from gns_finite_model import run_part_2_scro as _run_part_2_scro  # noqa: E402

SCRO_REPORT = _run_part_2_scro(
    ARTIFACTS.instance,
    ARTIFACTS.diag,
    ARTIFACTS.source_commit,
    ARTIFACTS.script_sha256,
    ARTIFACTS.config_hash,
)
GATES = SCRO_REPORT["gates"]
PRIMARY = adapter.build_primary_certificate(ARTIFACTS)


class TypedTests(unittest.TestCase):
    def test_jsonable_nested_and_nonfinite(self) -> None:
        import numpy as np

        payload = {
            "a": [1, 2.5, {"b": (1, 2)}],
            "arr": np.array([1, 2]),
            "scalar": np.float64(3.5),
        }
        out = typed.jsonable(payload)
        self.assertEqual(out["a"], [1, 2.5, {"b": [1, 2]}])
        self.assertEqual(out["arr"], [1, 2])
        self.assertEqual(out["scalar"], 3.5)
        with self.assertRaises(ValueError):
            typed.jsonable({"nan": float("nan")})
        with self.assertRaises(ValueError):
            typed.jsonable({"inf": float("inf")})
        with self.assertRaises(TypeError):
            typed.jsonable(Path("/tmp/x"))

    def test_canonical_and_digest_helpers(self) -> None:
        a = {"b": 1, "a": 2}
        b = {"a": 2, "b": 1}
        self.assertEqual(typed.canonical_json(a), typed.canonical_json(b))
        self.assertEqual(typed.sha256_json(a), typed.sha256_json(b))
        self.assertEqual(len(typed.sha256_json(a)), 64)
        self.assertEqual(json.loads(typed.dumps_line(a)), b)

    def test_jsonable_object_and_scalars(self) -> None:
        obj = typed.jsonable_object({"x": 1, "y": 2.5})
        self.assertEqual(obj["x"], 1)
        with self.assertRaises(TypeError):
            typed.jsonable_object([1, 2])
        self.assertEqual(typed.as_float("1.5"), 1.5)
        self.assertEqual(typed.as_float("bad", 3.0), 3.0)
        self.assertEqual(typed.as_int("7"), 7)
        self.assertEqual(typed.as_str(None, "d"), "d")
        self.assertEqual(typed.as_mapping(None), {})
        self.assertEqual(typed.as_mapping({"k": 1})["k"], 1)
        self.assertIsInstance(typed.peak_rss_mb(), float)
        self.assertTrue(typed.now_utc_iso().endswith("Z"))

    def test_write_json_creates_parents(self) -> None:
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "a" / "b.json"
            digest = typed.write_json(path, {"z": 1})
            self.assertEqual(len(digest), 64)
            self.assertEqual(json.loads(path.read_text()), {"z": 1})


class LedgerTests(unittest.TestCase):
    def test_requirement_ledger_lifecycle(self) -> None:
        ledger_obj = ledger.RequirementLedger()
        ledger_obj.declare("R1", "first")
        ledger_obj.declare("R2", "second")
        self.assertFalse(ledger_obj.all_satisfied)
        ledger_obj.satisfy("R1", evidence="e", detail="ok")
        ledger_obj.fail("R2", "nope")
        self.assertFalse(ledger_obj.all_satisfied)
        out = ledger_obj.to_dict()
        self.assertTrue(out["requirements"]["R1"]["satisfied"])
        self.assertFalse(out["requirements"]["R2"]["satisfied"])
        self.assertIn("nope", out["requirements"]["R2"]["detail"])
        self.assertFalse(out["all_satisfied"])
        ledger_obj.declare("R3", "third")
        ledger_obj.satisfy("R3")
        self.assertTrue(ledger_obj.to_dict()["requirements"]["R3"]["satisfied"])
        self.assertFalse(ledger_obj.all_satisfied)
        ledger_obj.satisfy("R2", detail="fixed")
        self.assertTrue(ledger_obj.all_satisfied)
        ledger_obj.time("t", 0.5)
        self.assertIn("t", ledger_obj.to_dict()["timings_ms"])

    def test_ledger_unknown_requirement_raises(self) -> None:
        ledger_obj = ledger.RequirementLedger()
        with self.assertRaises(KeyError):
            ledger_obj.satisfy("MISSING")

    def test_op_registry_and_stats(self) -> None:
        reg = ledger.OpRegistry()

        def handler(x: int = 0) -> dict[str, int]:
            return {"x": x}

        spec = ledger.OpSpec(code="op.demo", description="demo", required_kwargs=(), handler=handler)
        reg.register(spec, aliases=("demo",))
        reg.register(ledger.OpSpec(code="op.req", description="req", required_kwargs=("x",), handler=handler))
        self.assertEqual(reg.lookup("demo").code, "op.demo")
        self.assertEqual(reg.canonical_code("demo"), "op.demo")
        self.assertEqual(reg.canonical_kwargs("demo", {"x": 5}), {"x": 5})
        self.assertEqual(reg.dispatch("demo", {"x": 5})["x"], 5)
        self.assertEqual(reg.dispatch("demo", {"x": 6})["op"], "op.demo")
        self.assertIn("op.demo", reg.names())
        with self.assertRaises(KeyError):
            reg.lookup("nope")
        with self.assertRaises(KeyError):
            reg.canonical_kwargs("op.req", {})
        with self.assertRaises(ValueError):
            reg.register(spec)

    def test_make_stat_report(self) -> None:
        report = ledger.make_stat_report([1.0, 2.0, 3.0])
        self.assertEqual(report["count"], 3)
        self.assertAlmostEqual(report["mean"], 2.0)
        self.assertAlmostEqual(report["median"], 2.0)
        empty = ledger.make_stat_report([])
        self.assertEqual(empty["count"], 0)
        self.assertEqual(empty["min"], 0.0)
        with self.assertRaises(ValueError):
            ledger.make_stat_report([float("nan")])


class AnalysisTests(unittest.TestCase):
    def test_verdict_from_gates(self) -> None:
        gates = {
            "a": {"status": "PASS"},
            "b": {"status": "FAIL"},
            "c": {"status": "NOT_RUN"},
        }
        self.assertEqual(analysis.verdict_from_gates(gates), analysis.ValidationStatus.FAILED)
        self.assertEqual(
            analysis.verdict_from_gates({"a": {"status": "PASS"}}),
            analysis.ValidationStatus.SCRO_CERTIFIED,
        )
        self.assertEqual(
            analysis.verdict_from_gates({}), analysis.ValidationStatus.NOT_ESTABLISHED
        )

    def test_summarize_and_claim_matrix_and_formatting(self) -> None:
        summary = analysis.summarize_gates({"g": {"status": "PASS", "detail": "d", "evidence": ["e"]}})
        self.assertEqual(summary["gate_count"], 1)
        self.assertEqual(summary["passed"], 1)
        self.assertEqual(summary["gates"]["g"]["status"], "PASS")
        matrix = analysis.claim_matrix({"rec": {"label": "FINITE", "evidence": {"x": 1}}})
        self.assertEqual(matrix["rec"]["label"], "FINITE")
        self.assertFalse(matrix["rec"]["theorem_proved"])
        self.assertEqual(len(matrix["rec"]["evidence_digest"]), 64)
        self.assertIsNone(analysis.finite_or_none(float("inf")))
        self.assertEqual(analysis.finite_or_none(2), 2.0)
        self.assertEqual(analysis.fmt_sci(1.5e-9), "1.500e-09")
        self.assertEqual(len(analysis.digest({"a": 1})), 64)
        regime = analysis.Regime(name="demo", description="d", claim="c")
        self.assertEqual(regime.name, "demo")


class LatentTests(unittest.TestCase):
    def test_certificate_record_profiles(self) -> None:
        record = latent.GnsCertificateRecord(PRIMARY)
        self.assertEqual(record.status, PRIMARY["status"])
        self.assertEqual(record.scope, PRIMARY["scope"])
        self.assertIs(record.theorem_proved, False)
        self.assertEqual(record.digest, PRIMARY["certificate_sha256"])
        self.assertEqual(record.dimensions["dim_V"], 10)
        summary = record.gate_summary(GATES)
        self.assertTrue(summary["all_pass"])
        self.assertEqual(summary["certificate"], record.digest)

    def test_aggregate_verdict_reports_missing_and_failed(self) -> None:
        ok = latent.aggregate_verdict({"a": {"status": "PASS"}}, expected=("a",))
        self.assertTrue(ok.ok)
        bad = latent.aggregate_verdict({"a": {"status": "FAIL"}}, expected=("a",))
        self.assertFalse(bad.ok)
        self.assertIn("a", bad.failed)
        missing = latent.aggregate_verdict({"a": {"status": "PASS"}}, expected=("a", "b"))
        self.assertIn("b", missing.missing)
        self.assertEqual(bad.verdict, "FAIL")
        self.assertTrue(latent.aggregate_verdict(GATES).ok)

    def test_lean_module_and_fingerprint(self) -> None:
        module = latent.certificate_to_lean_module(PRIMARY, GATES)
        self.assertIn("namespace GNSScro", module)
        self.assertIn("theoremProved := false", module)
        obligations = latent.gate_obligations(PRIMARY, GATES)
        self.assertEqual(obligations["certificate_sha256"], PRIMARY["certificate_sha256"])
        self.assertEqual(len(obligations["gate_statuses"]), 8)
        self.assertTrue(all(s == "PASS" for s in obligations["gate_statuses"]))
        fp = latent.certificate_fingerprint(PRIMARY)
        self.assertEqual(fp["certificate_sha256"], PRIMARY["certificate_sha256"])
        self.assertEqual(len(latent.hash_array([[1, 2], [3, 4]])), 64)


class FixtureSuiteTests(unittest.TestCase):
    def test_fixture_suite_passes_against_adapter(self) -> None:
        result = selftest.run_fixture_suite(
            lambda cert: adapter.validate_certificate(cert, ARTIFACTS), PRIMARY
        )
        self.assertTrue(result["passed"])
        self.assertEqual(result["valid_certificates"]["accepted"], 3)
        self.assertEqual(result["invalid_certificates"]["incorrectly_accepted"], 0)
        self.assertGreaterEqual(result["invalid_certificates"]["rejected"], 19)
        self.assertIn("valid_primary", selftest.fixture_names())

    def test_fixture_suite_detects_broken_validator(self) -> None:
        result = selftest.run_fixture_suite(lambda cert: (True, "accept-all"), PRIMARY)
        self.assertFalse(result["passed"])
        self.assertGreater(result["invalid_certificates"]["incorrectly_accepted"], 0)

    def test_resign_mutation_keeps_digest_consistent(self) -> None:
        mutated = copy.deepcopy(PRIMARY)
        mutated["seed"] = 123
        resealed = selftest._resign(mutated)
        self.assertEqual(resealed["seed"], 123)
        self.assertEqual(len(resealed["certificate_sha256"]), 64)


class AdapterTests(unittest.TestCase):
    def test_artifact_shape_and_hashes(self) -> None:
        self.assertEqual(ARTIFACTS.diag["status"], "FINITE_DIAGNOSTIC")
        self.assertEqual(set(adapter.input_hashes(ARTIFACTS.instance)), {"K_sha256", "B_sha256", "C_sha256"})
        summary = adapter.summarize_instance(ARTIFACTS.instance)
        self.assertEqual(summary["dim_V"], 10)
        self.assertEqual(summary["rank_q"], 6)
        self.assertEqual(len(summary["lam_c"]), 6)
        self.assertEqual(adapter.default_config(7)["seed"], 7)

    def test_primary_certificate_is_valid_and_tamper_rejected(self) -> None:
        self.assertEqual(adapter.validate_certificate(PRIMARY, ARTIFACTS), (True, "ok"))
        tampered = copy.deepcopy(PRIMARY)
        tampered["status"] = "PROVEN"
        ok, reason = adapter.validate_certificate(tampered, ARTIFACTS)
        self.assertFalse(ok)
        self.assertTrue(reason)

        bad_hash = copy.deepcopy(PRIMARY)
        bad_hash["certificate_sha256"] = "0" * 64
        ok, reason = adapter.validate_certificate(bad_hash, ARTIFACTS)
        self.assertFalse(ok)
        self.assertEqual(reason, "certificate_sha256_tampered")


class InterfaceTests(unittest.TestCase):
    def test_flat_call_and_client_roundtrip(self) -> None:
        out = interface.scro_flat_call({"op": "scro.version", "payload": {}})
        self.assertTrue(out["ok"])
        with interface.open_client() as client:
            version = client.call("scro.version", {})
            self.assertEqual(client.ledger, {"scro.version": 1})
        self.assertEqual(version["version"], "1.0.0")
        self.assertEqual(interface.scro_flat_call({"op": "scro.ledger", "payload": {}})["op"], "scro.ledger")
        self.assertTrue(interface.canonical_module_name().startswith("_scro_file_"))

    def test_invalid_request_rejected(self) -> None:
        with self.assertRaises(typed.ScroTransportError):
            interface.scro_flat_call({"op": "no.such.op", "payload": {}})
        with self.assertRaises(Exception):
            interface.scro_flat_call({"payload": {}})


class AuditCliTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = cls._build_report()

    @staticmethod
    def _build_report() -> dict:
        import io
        import tempfile
        from contextlib import redirect_stdout

        import gns_finite_model as gm

        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "report.json"
            argv = sys.argv
            sys.argv = ["gns_finite_model.py", "--out", str(out), "--with-scro"]
            try:
                with redirect_stdout(io.StringIO()):
                    gm.main()
            finally:
                sys.argv = argv
            return json.loads(out.read_text())

    def test_audit_reproduces_scro_certified(self) -> None:
        result = audit_cli.audit(self.report)
        self.assertEqual(result["status"], "SCRO_CERTIFIED")
        self.assertTrue(result["primary_certificate_accepted"])
        validation = result["certificate_validation"]
        self.assertEqual(validation["invalid_certificates"]["incorrectly_accepted"], 0)
        self.assertEqual(validation["valid_certificates"]["rejected"], 0)

    def test_gate_schema_checker_flags_violations(self) -> None:
        self.assertEqual(audit_cli.check_gate_schema(self.report["part_2_scro_audit"]["gates"]), [])
        self.assertTrue(audit_cli.check_gate_schema({}))
        broken = {"g": {"status": "PROVEN", "detail": "d", "metrics": {}, "thresholds": {}, "evidence": "no"}}
        problems = audit_cli.check_gate_schema(broken)
        self.assertTrue(any("PROVEN" in p for p in problems))
        self.assertTrue(any("evidence" in p for p in problems))
        self.assertTrue(audit_cli.check_gate_schema({"g": "not-an-object"}))

    def test_default_report_file_is_scro_certified(self) -> None:
        path = SCRO_DIR / "reports" / "scro_audit.json"
        if not path.exists():
            self.skipTest("audit report not generated")
        recorded = json.loads(path.read_text())
        self.assertEqual(recorded["status"], "SCRO_CERTIFIED")
        self.assertTrue(recorded["primary_certificate_accepted"])


if __name__ == "__main__":
    unittest.main()
