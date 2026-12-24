"""Tests for the GNS analytic test (`lib/gns_analytic.py`) and hardness layer.

These cover the GNS-specific propositions GNS-A1..A6 and the self-contained
fail-closed provenance layer (`lib/hardness.py`).
"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRO_DIR = REPO_ROOT / "02_scro"
PART1_DIR = REPO_ROOT / "01_naive_computational"
for _p in (str(REPO_ROOT), str(SCRO_DIR), str(PART1_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from lib import gns_analytic, gns_ops, hardness  # noqa: E402
from adapters import finite_model_adapter as adapter  # noqa: E402

ARTIFACTS = adapter.load_part1()
INSTANCE = ARTIFACTS.instance


class AnalyticTestSuite(unittest.TestCase):
    def test_primary_instance_passes_all_six(self) -> None:
        report = gns_analytic.run_analytic_test(INSTANCE)
        self.assertEqual(report["status"], "PASS")
        self.assertEqual(report["gate_count"], 6)
        self.assertEqual(report["passed"], 6)
        self.assertEqual(report["failed"], 0)
        self.assertIs(report["theorem_proved"], False)
        self.assertEqual(report["scope"], "FINITE_DIMENSIONAL_ONLY")
        self.assertEqual(set(report["gates"]), set(gns_analytic.ANALYTIC_IDS))
        for gate in report["gates"].values():
            self.assertEqual(
                set(gate), {"status", "detail", "metrics", "thresholds", "evidence"}
            )
            self.assertEqual(gate["status"], "PASS")
            self.assertTrue(gate["evidence"])

    def test_report_is_json_serializable_and_deterministic(self) -> None:
        import json

        a = gns_analytic.run_analytic_test(INSTANCE)
        b = gns_analytic.run_analytic_test(INSTANCE)
        self.assertEqual(a["digest"], b["digest"])
        json.dumps(a)

    def test_hermitian_residual_is_exact_on_model_matrices(self) -> None:
        out = gns_ops.op_hermitian_residual(
            {"K": INSTANCE.K, "B": INSTANCE.B, "C": INSTANCE.C, "A": INSTANCE.A_true}
        )
        self.assertLess(out["max_residual"], 1.0e-14)

    def test_non_hermitian_matrix_is_reported_not_repaired(self) -> None:
        broken = np.array([[1.0, 2.0], [0.0, 1.0]], dtype=np.complex128)
        out = gns_ops.op_hermitian_residual(
            {"K": np.eye(2), "B": np.eye(2), "C": np.eye(2), "A": broken}
        )
        self.assertGreater(out["residuals"]["A"], 1.0e-3)

    def test_positive_cone_detects_indefinite_B(self) -> None:
        k = np.eye(3, dtype=np.complex128)
        b = np.diag([1.0, -1.0, 0.5]).astype(np.complex128)
        out = gns_ops.op_positive_cone({"K": k, "B": b})
        self.assertFalse(out["B_nonnegative"])
        self.assertTrue(out["B_dominated_by_K"])

    def test_positive_cone_detects_domination_failure(self) -> None:
        k = np.eye(2, dtype=np.complex128)
        b = np.diag([2.0, 0.5]).astype(np.complex128)
        out = gns_ops.op_positive_cone({"K": k, "B": b})
        self.assertTrue(out["B_nonnegative"])
        self.assertFalse(out["B_dominated_by_K"])

    def test_quotient_descent_zero_on_row_space_and_positive_off(self) -> None:
        k = np.diag([1.0, 2.0, 0.0]).astype(np.complex128)
        b = np.diag([1.0, 0.0, 0.0]).astype(np.complex128)
        out = gns_ops.op_quotient_descent({"K": k, "B": b})
        self.assertEqual(out["dim_null"], 1)
        self.assertLess(out["max_descent"], 1.0e-12)

    def test_riesz_boundedness_requires_positive_definite_on_range(self) -> None:
        k = np.diag([2.0, 2.0, 0.0]).astype(np.complex128)
        out = gns_ops.op_riesz_boundedness({"K": k})
        self.assertTrue(out["bounded"])
        self.assertAlmostEqual(out["inverse_norm"], 0.5, places=6)

    def test_log_map_reports_undefined_for_non_positive_A(self) -> None:
        a = np.diag([1.0, -0.5]).astype(np.complex128)
        out = gns_ops.op_log_map_semigroup({"A": a})
        self.assertFalse(out["defined"])

    def test_log_map_round_trip_on_positive_A(self) -> None:
        a = np.diag([0.5, 1.5]).astype(np.complex128)
        out = gns_ops.op_log_map_semigroup({"A": a})
        self.assertTrue(out["defined"])
        self.assertLess(out["semigroup_error"], 1.0e-9)
        self.assertLess(out["log_error"], 1.0e-12)

    def test_missing_matrix_raises_transport_error(self) -> None:
        from lib.typed import ScroTransportError

        with self.assertRaises(ScroTransportError):
            gns_ops.op_hermitian_residual({"K": np.eye(2)})

    def test_non_square_matrix_raises(self) -> None:
        with self.assertRaises(Exception):
            gns_ops.op_spectrum_bounds({"A": [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]})

    def test_analytic_statement_declares_no_theorem(self) -> None:
        out = gns_ops.op_analytic_statement({})
        self.assertIs(out["theorem_proved"], False)
        self.assertEqual(out["scope"], "FINITE_DIMENSIONAL_ONLY")

    def test_strict_mode_rejects_broken_instance(self) -> None:
        class Broken:
            dim_V = 2
            rank_q = 1
            K = np.eye(2)
            B = np.diag([1.0, 0.0])
            C = np.eye(2)
            A_true = np.array([[1.0, 2.0], [0.0, 1.0]], dtype=np.complex128)

        with self.assertRaises(gns_analytic.AnalyticError):
            gns_analytic.run_analytic_test(Broken())

    def test_non_strict_mode_reports_failure_without_raising(self) -> None:
        class Broken:
            dim_V = 2
            rank_q = 1
            K = np.eye(2)
            B = np.diag([1.0, 0.0])
            C = np.eye(2)
            A_true = np.array([[1.0, 2.0], [0.0, 1.0]], dtype=np.complex128)

        report = gns_analytic.run_analytic_test(Broken(), strict=False)
        self.assertEqual(report["status"], "FAIL")
        self.assertGreater(report["failed"], 0)

    def test_ops_registered_in_interface(self) -> None:
        from lib import interface

        names = interface.registry().names()
        for code in gns_ops.GNS_OP_CODES:
            self.assertIn(code, names)

    def test_flat_call_dispatches_analytic_statement(self) -> None:
        from lib import interface

        out = interface.scro_flat_call(
            {"op": "gns.analytic_statement", "payload": {"dim_V": 10}}
        )
        self.assertIs(out["theorem_proved"], False)


class HardnessTests(unittest.TestCase):
    def test_upstream_directory_resolves_and_probes(self) -> None:
        modules, provenance = hardness.probe_upstream()
        self.assertIn("typed", modules)
        self.assertTrue(provenance.found)
        self.assertTrue(all(m.imported for m in provenance.modules))
        self.assertTrue(provenance.to_dict()["hardened"])
        self.assertIs(provenance.to_dict()["theorem_proved"], False)
        self.assertTrue(provenance.digest())

    def test_upstream_provenance_records_hashes(self) -> None:
        modules, provenance = hardness.probe_upstream()
        for item in provenance.modules:
            self.assertEqual(len(item.sha256), 64)

    def test_missing_directory_fails_closed(self) -> None:
        with self.assertRaises(hardness.HardeningError):
            hardness.harden(str(REPO_ROOT / "does-not-exist"))

    def test_native_backend_requirement_is_enforced(self) -> None:
        modules, provenance = hardness.probe_upstream()
        if provenance.libscro_available and provenance.harness_workspace_available:
            self.skipTest("native libscro present on this host")
        with self.assertRaises(hardness.BackendUnavailableError):
            hardness.require_native_backends(provenance)

    def test_guarded_call_converts_exception(self) -> None:
        from lib.typed import ScroTransportError

        def boom() -> None:
            raise ValueError("nope")

        with self.assertRaises(ScroTransportError):
            hardness.guarded_call("boom", boom)

    def test_harden_returns_modules_and_provenance(self) -> None:
        modules, provenance = hardness.harden()
        self.assertIn("ledger", modules)
        self.assertEqual(provenance.upstream_dir, str(SCRO_DIR / "lib"))
        self.assertTrue(provenance.extra.get("self_contained"))


if __name__ == "__main__":
    unittest.main()
