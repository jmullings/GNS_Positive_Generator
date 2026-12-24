"""Tests for the vendored native ``libscro`` ctypes harness (`lib/native.py`).

The harness is a *backend capability* wrapper: it must load the platform
library, perform an ABI + engine round trip, and fail closed (never claim
``theorem_proved``) when the library is missing or the ABI is unexpected.
"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path
from unittest import mock

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRO_DIR = REPO_ROOT / "02_scro"
PART1_DIR = REPO_ROOT / "01_naive_computational"
for _p in (str(REPO_ROOT), str(SCRO_DIR), str(PART1_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from lib import analysis, gns_analytic, interface, native  # noqa: E402
from adapters import finite_model_adapter as adapter  # noqa: E402

INSTANCE = adapter.load_part1().instance


class NativeHarnessTests(unittest.TestCase):
    def test_library_filename_matches_platform(self) -> None:
        name = native.library_filename()
        self.assertTrue(name.startswith("libscro."))
        self.assertIn(name.rsplit(".", 1)[-1], {"dylib", "so", "dll"})

    def test_available_reports_loadability(self) -> None:
        self.assertIsInstance(native.available(), bool)

    def test_probe_reports_abi_and_self_check(self) -> None:
        info = native.probe()
        payload = info.to_dict()
        if not native.available():
            self.assertFalse(payload["engine_ok"])
            self.assertIsNotNone(payload["error"])
            return
        self.assertEqual(payload["abi_version"], 1)
        self.assertFalse(payload["licence_expired"])
        self.assertTrue(payload["self_check_ok"])
        self.assertTrue(payload["engine_ok"])

    def test_engine_roundtrip(self) -> None:
        ok, message = native.engine_roundtrip()
        if native.available():
            self.assertTrue(ok, message)
        else:
            self.assertFalse(ok)

    def test_missing_library_fails_closed(self) -> None:
        with self.assertRaises(native.NativeLibraryNotFound):
            native.ScroLibrary(Path("/nonexistent/libscro.dylib"))

    def test_capabilities_record_libscro_flag(self) -> None:
        caps = analysis.native_capabilities()
        self.assertIn("libscro_available", caps)
        self.assertIsInstance(caps["libscro_available"], bool)
        self.assertTrue(caps["harness_workspace_available"] is False)

    def test_native_op_is_registered_and_claims_nothing(self) -> None:
        out = interface.scro_flat_call({"op": "gns.native_capabilities"})
        self.assertTrue(out["ok"])
        self.assertFalse(out["theorem_proved"])
        self.assertEqual(out["scope"], "FINITE_DIMENSIONAL_ONLY")
        self.assertTrue(out["libscro_available"])

    def test_analytic_records_native_backend_without_widening(self) -> None:
        report = gns_analytic.run_analytic_test(INSTANCE)
        self.assertFalse(report["theorem_proved"])
        self.assertEqual(report["scope"], "FINITE_DIMENSIONAL_ONLY")
        backend = report["native_backend"]
        self.assertFalse(backend["theorem_proved"])
        self.assertIn("available", backend)

    def test_require_native_raises_when_unavailable(self) -> None:
        fake = {"path": None, "available": False, "error": "simulated"}
        with mock.patch.object(gns_analytic, "_native_capability_record", return_value=fake):
            with self.assertRaises(gns_analytic.AnalyticError):
                gns_analytic.run_analytic_test(INSTANCE, require_native=True)

    def test_native_digest_is_deterministic(self) -> None:
        from lib import hardness

        a = hardness.native_backend()["digest"]
        b = hardness.native_backend()["digest"]
        self.assertEqual(a, b)
        self.assertEqual(len(a), 64)


if __name__ == "__main__":
    unittest.main()
