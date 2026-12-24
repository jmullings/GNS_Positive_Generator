#!/usr/bin/env python3
"""Coverage-oriented tests for the Part I / Part II model surface."""
from __future__ import annotations

import copy
import json
import sys
import unittest
from pathlib import Path

import numpy as np

MODEL_DIR = Path(__file__).resolve().parents[1]
if str(MODEL_DIR) not in sys.path:
    sys.path.insert(0, str(MODEL_DIR))

import gns_finite_model as gm  # noqa: E402


def _config(dim_V: int = 10, rank_q: int = 6, seed: int = 20261224, lam_c=None) -> dict:
    if lam_c is None:
        lam_c = [0.20, 0.34, 0.50, 0.68, 0.85, 1.0] if rank_q == 6 else list(np.linspace(0.2, 1.0, rank_q))
    return {"dim_V": dim_V, "rank_q": rank_q, "scale": 1.0, "seed": seed, "lam_c_primary": lam_c}


class HelperTests(unittest.TestCase):
    def test_sha_helpers_deterministic(self) -> None:
        self.assertEqual(len(gm._sha256_bytes(b"x")), 64)
        self.assertEqual(gm._sha256_json({"b": 1, "a": 2}), gm._sha256_json({"a": 2, "b": 1}))
        a = np.eye(3, dtype=complex)
        self.assertEqual(len(gm._sha256_array(a)), 64)
        self.assertNotEqual(gm._sha256_array(a), gm._sha256_array(a.real))

    def test_git_commit_falls_back_when_git_missing(self) -> None:
        original = gm.subprocess.check_output

        def boom(*args, **kwargs):
            raise OSError("no git")

        gm.subprocess.check_output = boom
        try:
            self.assertEqual(gm._git_commit(), "UNCOMMITTED_STANDALONE")
        finally:
            gm.subprocess.check_output = original

    def test_git_commit_uses_sha_when_present(self) -> None:
        original = gm.subprocess.check_output
        gm.subprocess.check_output = lambda *a, **k: (b"a" * 40) + b"\n"
        try:
            self.assertEqual(gm._git_commit(), "a" * 40)
        finally:
            gm.subprocess.check_output = original

    def test_git_commit_rejects_short_sha(self) -> None:
        original = gm.subprocess.check_output
        gm.subprocess.check_output = lambda *a, **k: b"abc\n"
        try:
            self.assertEqual(gm._git_commit(), "UNCOMMITTED_STANDALONE")
        finally:
            gm.subprocess.check_output = original

    def test_make_gate_rejects_illegal_status(self) -> None:
        with self.assertRaises(ValueError):
            gm._make_gate("BOGUS", "d", {}, {}, [])

    def test_make_gate_accepts_allowed(self) -> None:
        gate = gm._make_gate("PASS", "d", {"a": 1}, {"t": 1}, ["ev"])
        self.assertEqual(frozenset(gate), gm.SCRO_GATE_KEYS)

    def test_herm_residual_and_forms(self) -> None:
        M = np.array([[1.0, 1j], [-1j, 2.0]])
        self.assertAlmostEqual(gm._herm_raw_residual(M), 0.0)
        v = np.array([1.0, 0.0])
        w = np.array([0.0, 1.0])
        self.assertAlmostEqual(abs(gm._form_eval(M, v, w) - 1j), 0.0)
        self.assertAlmostEqual(abs(gm._form_quad(M, v) - 1.0), 0.0)
        self.assertGreaterEqual(gm._matrix_scale(M), 1.0)

    def test_raw_eigh_rejects_non_hermitian(self) -> None:
        with self.assertRaises(ValueError):
            gm._raw_eigh_if_hermitian(np.array([[0.0, 1.0], [0.0, 0.0]]), 1e-12)

    def test_raw_eigh_returns_sorted(self) -> None:
        evals, evecs, h = gm._raw_eigh_if_hermitian(np.diag([3.0, 1.0]), 1e-12)
        np.testing.assert_allclose(evals, [1.0, 3.0])
        self.assertEqual(evecs.shape, (2, 2))
        self.assertEqual(h, 0.0)


class InstanceTests(unittest.TestCase):
    def test_bad_dimensions_raise(self) -> None:
        with self.assertRaises(ValueError):
            gm.build_gns_instance(dim_V=4, rank_q=0)
        with self.assertRaises(ValueError):
            gm.build_gns_instance(dim_V=4, rank_q=5)

    def test_rank_one_instance_branch(self) -> None:
        inst = gm.build_gns_instance(dim_V=5, rank_q=1, seed=7)
        np.testing.assert_allclose(inst.lam_c, [0.5])
        self.assertEqual(inst.K.shape, (5, 5))
        self.assertEqual(inst.B.shape, (5, 5))

    def test_overrides_and_traces(self) -> None:
        inst = gm.build_gns_instance(
            dim_V=6, rank_q=3, seed=11,
            lam_q_override=np.array([1.0, 2.0, 3.0]),
            lam_c_override=np.array([0.2, 0.5, 1.0]),
        )
        np.testing.assert_allclose(inst.lam_c, [0.2, 0.5, 1.0])
        self.assertAlmostEqual(complex(np.trace(inst.K)).real, 6.0, places=9)


class AnalysisTests(unittest.TestCase):
    def test_analyze_pair_returns_expected_keys(self) -> None:
        inst = gm.build_gns_instance(dim_V=6, rank_q=3, seed=5)
        diag = gm.analyze_gns_pair(inst.K, inst.B, seed=5)
        self.assertEqual(diag["dimensions"]["dim_V"], 6)
        self.assertEqual(diag["status"], "FINITE_DIAGNOSTIC")

    def test_matrix_function_helpers(self) -> None:
        A = np.array([[0.25, 0.0], [0.0, 0.5]])
        H = gm.gregory_matrix_neg_log(A, 8)
        evals = np.linalg.eigvalsh(0.5 * (H + H.conj().T))
        self.assertTrue(np.all(evals >= -1e-10))
        E = gm.taylor_matrix_exp_neg(H, 2)
        np.testing.assert_allclose(E @ E, gm.taylor_matrix_exp_neg(2.0 * H, 4), rtol=1e-8, atol=1e-8)


class DiagnosticTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.diag, cls.inst, cls.primary = gm.run_part_1_naive_computational(
            _config(), "TEST_COMMIT", "cov-run"
        )

    def test_diagnostic_passes_validator(self) -> None:
        gm.validate_diagnostic_record(self.diag)
        self.assertEqual(self.diag["status"], "FINITE_DIAGNOSTIC")
        self.assertFalse(self.diag["theorem_proved"])

    def test_diagnostic_validator_rejects(self) -> None:
        bad = copy.deepcopy(self.diag)
        del bad["schema"]
        with self.assertRaises(ValueError):
            gm.validate_diagnostic_record(bad)
        bad = copy.deepcopy(self.diag)
        bad["schema"] = "other"
        with self.assertRaises(ValueError):
            gm.validate_diagnostic_record(bad)
        bad = copy.deepcopy(self.diag)
        bad["status"] = "BOGUS"
        with self.assertRaises(ValueError):
            gm.validate_diagnostic_record(bad)
        bad = copy.deepcopy(self.diag)
        bad["theorem_proved"] = True
        with self.assertRaises(ValueError):
            gm.validate_diagnostic_record(bad)

    def test_project_summary_validator_rejects(self) -> None:
        summary = {k: None for k in gm.REQUIRED_PROJECT_SUMMARY_KEYS}
        with self.assertRaises(ValueError):
            gm.validate_project_summary({})
        summary["clay_mass_gap_claimed"] = True
        with self.assertRaises(ValueError):
            gm.validate_project_summary(summary)
        summary["clay_mass_gap_claimed"] = False
        summary["computational_status"] = "BOGUS"
        with self.assertRaises(ValueError):
            gm.validate_project_summary(summary)

    def test_negative_controls_and_scale_and_unboundedness(self) -> None:
        neg = gm.run_negative_controls(seed=20261224)
        self.assertEqual(neg["detected"], neg["total"])
        eq = gm.run_scale_equivariance(seed=20261224)
        self.assertTrue(eq["all_passed"])
        ub = gm.run_small_eigenvalue_unboundedness()
        self.assertTrue(ub["all_passed"])
        self.assertTrue(ub["monotone_growth"])
        cex = gm.run_inf_dim_completion_counterexample()
        self.assertTrue(cex["passed"])
        self.assertTrue(cex["monotone_collapse_to_kernel"])


class CertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        config = _config()
        cls.config_hash = gm._sha256_json(config)
        cls.diag, cls.inst, _ = gm.run_part_1_naive_computational(config, "TEST_COMMIT", "cert-run")
        cls.script_sha = gm._sha256_bytes(Path(gm.__file__).read_bytes())
        cls.cert = gm.build_scro_certificate(
            cls.inst, cls.diag, "TEST_COMMIT", cls.script_sha, cls.config_hash
        )
        cls.hashes = {
            "K_sha256": cls.diag["artifacts"]["K_sha256"],
            "B_sha256": cls.diag["artifacts"]["B_sha256"],
            "C_sha256": cls.diag["artifacts"]["C_sha256"],
        }
        cls.dims = {"dim_V": 10, "rank_q": 6, "nullity": 4}

    def test_primary_certificate_validates(self) -> None:
        ok, reason = gm.validate_scro_certificate(
            self.cert, "TEST_COMMIT", self.script_sha, self.hashes, self.dims
        )
        self.assertEqual((ok, reason), (True, "ok"))

    def test_certificate_rejections(self) -> None:
        def check(mutate, expected):
            cert = copy.deepcopy(self.cert)
            mutate(cert)
            ok, reason = gm.validate_scro_certificate(cert, "TEST_COMMIT", self.script_sha)
            self.assertFalse(ok)
            self.assertTrue(reason.startswith(expected), (reason, expected))

        ok, reason = gm.validate_scro_certificate([], "TEST_COMMIT", self.script_sha)
        self.assertEqual((ok, reason), (False, "certificate_not_dict"))
        check(lambda c: c.pop("seed"), "missing_fields")
        check(lambda c: c.__setitem__("schema", "x"), "bad_schema")
        check(lambda c: c.__setitem__("validator_version", "0"), "validator_version_mismatch")
        check(lambda c: c.__setitem__("source_commit", "OTHER"), "stale_source_commit")
        check(lambda c: c.__setitem__("script_sha256", "0" * 64), "script_sha256_mismatch")
        check(lambda c: c.__setitem__("scope", "ALL"), "illegal_scope_upgrade")
        check(lambda c: c.__setitem__("status", "FAILED"), "illegal_status")
        check(lambda c: c.__setitem__("theorem_proved", True), "theorem_proved_must_be_false")
        check(lambda c: c.__setitem__("seed", True), "invalid_seed")
        check(lambda c: c.__setitem__("seed", "x"), "invalid_seed")
        check(lambda c: c.__setitem__("dimensions", {"dim_V": 1}), "invalid_dimensions_schema")
        check(lambda c: c.__setitem__("dimensions", "nope"), "invalid_dimensions_schema")
        check(lambda c: c["dimensions"].__setitem__("rank_q", -1), "invalid_dimension_values")
        check(lambda c: c["dimensions"].__setitem__("nullity", 9), "dimension_sum_mismatch")
        check(lambda c: c.__setitem__("input_hashes", {"K_sha256": "a"}), "invalid_input_hashes")
        check(lambda c: c.__setitem__("metrics_digest", []), "invalid_metrics_digest")
        check(lambda c: c["metrics_digest"].__setitem__("x", float("nan")), "nonfinite_or_bad_type:x")
        check(lambda c: c["metrics_digest"].__setitem__("x", True), "nonfinite_or_bad_type:x")
        check(lambda c: c.__setitem__("environment", object()), "unserializable_or_nonfinite_body")
        check(lambda c: c.__setitem__("certificate_sha256", "0" * 64), "certificate_sha256_tampered")

    def test_certificate_dimension_and_hash_mismatch(self) -> None:
        ok, reason = gm.validate_scro_certificate(
            self.cert, "TEST_COMMIT", self.script_sha, self.hashes,
            {"dim_V": 10, "rank_q": 5, "nullity": 5},
        )
        self.assertEqual((ok, reason), (False, "dimension_mismatch"))
        bad_hashes = dict(self.hashes, K_sha256="f" * 64)
        ok, reason = gm.validate_scro_certificate(
            self.cert, "TEST_COMMIT", self.script_sha, bad_hashes, self.dims
        )
        self.assertEqual((ok, reason), (False, "input_hash_mismatch"))

    def test_part2_scro_certifies_and_runs_fixture_suite(self) -> None:
        scro = gm.run_part_2_scro(self.inst, self.diag, "TEST_COMMIT", self.script_sha, self.config_hash)
        self.assertEqual(scro["status"], "SCRO_CERTIFIED")
        self.assertEqual(len(scro["gates"]), 8)
        self.assertTrue(scro["certificate_validation"]["passed"])
        self.assertEqual(scro["certificate_validation"]["valid_certificates"]["total"], 3)
        self.assertEqual(scro["certificate_validation"]["valid_certificates"]["accepted"], 3)
        self.assertGreaterEqual(scro["certificate_validation"]["invalid_certificates"]["total"], 19)
        self.assertEqual(scro["certificate_validation"]["invalid_certificates"]["incorrectly_accepted"], 0)
        self.assertTrue(all(g["status"] == "PASS" for g in scro["gates"].values()))


class CliTests(unittest.TestCase):
    def test_main_part1_stdout(self) -> None:
        original = sys.argv
        sys.argv = ["gns_finite_model.py"]
        try:
            self.assertEqual(gm.main(), 0)
        finally:
            sys.argv = original

    def test_main_part1_with_out_and_sidecar(self) -> None:
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "nested" / "diag.json"
            original = sys.argv
            sys.argv = ["gns_finite_model.py", "--out", str(out), "--seed", "20261224"]
            try:
                self.assertEqual(gm.main(), 0)
            finally:
                sys.argv = original
            self.assertTrue(out.exists())
            sidecar = out.with_suffix(".json.sha256")
            self.assertTrue(sidecar.exists())
            payload = json.loads(out.read_text())
            self.assertEqual(payload["status"], "FINITE_DIAGNOSTIC")
            self.assertIn(out.name, sidecar.read_text())

    def test_main_with_scro_report(self) -> None:
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "report.json"
            original = sys.argv
            sys.argv = ["gns_finite_model.py", "--out", str(out), "--with-scro"]
            try:
                rc = gm.main()
            finally:
                sys.argv = original
            self.assertEqual(rc, 0)
            report = json.loads(out.read_text())
            gm.validate_project_summary(report)
            self.assertEqual(report["schema"], gm.SCHEMA_PROJECT_REPORT)
            self.assertEqual(report["project_status"], "FINITE_DIAGNOSTIC")
            self.assertEqual(report["scro_status"], "SCRO_CERTIFIED")
            self.assertFalse(report["clay_mass_gap_claimed"])
            self.assertEqual(report["part_2_scro_audit"]["status"], "SCRO_CERTIFIED")

    def test_main_with_scro_stdout(self) -> None:
        original = sys.argv
        sys.argv = ["gns_finite_model.py", "--with-scro"]
        try:
            self.assertEqual(gm.main(), 0)
        finally:
            sys.argv = original


if __name__ == "__main__":
    unittest.main(verbosity=2)
