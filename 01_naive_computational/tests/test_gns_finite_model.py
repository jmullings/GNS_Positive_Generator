#!/usr/bin/env python3
"""Regression tests for the Part I finite-dimensional GNS model.

Covers the negative-control path that previously raised
``KeyError: 'cond_support_K'`` when the support basis was ill-conditioned.
"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

MODEL_DIR = Path(__file__).resolve().parents[1]
if str(MODEL_DIR) not in sys.path:
    sys.path.insert(0, str(MODEL_DIR))

import gns_finite_model as gm  # noqa: E402


class NegativeControlTests(unittest.TestCase):
    def test_ill_conditioned_support_basis_reports_condition_number(self) -> None:
        result = gm.run_negative_controls(seed=20261224)
        control = result["controls"]["ill_conditioned_support_basis"]
        self.assertIn("cond_support_K", control)
        self.assertGreaterEqual(control["cond_support_K"], 1e7)
        self.assertTrue(control["detected"])

    def test_all_negative_controls_detected(self) -> None:
        result = gm.run_negative_controls(seed=20261224)
        self.assertGreaterEqual(result["total"], 10)
        self.assertEqual(result["detected"], result["total"])

    def test_valid_pair_is_finite_diagnostic(self) -> None:
        config = {
            "dim_V": 10,
            "rank_q": 6,
            "scale": 1.0,
            "seed": 20261224,
            "lam_c_primary": [0.20, 0.34, 0.50, 0.68, 0.85, 1.0],
        }
        diag, _inst, _primary = gm.run_part_1_naive_computational(
            config, "TEST_COMMIT", "test-run"
        )
        gm.validate_diagnostic_record(diag)
        self.assertEqual(diag["status"], "FINITE_DIAGNOSTIC")
        self.assertFalse(diag["theorem_proved"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
