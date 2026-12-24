# Part II — SCRO certificate gate (`02_scro`)

Re-audits the SCRO gate block emitted by Part I.

- `schemas/scro_gns_certificate.schema.json` — certificate schema
  (`scro-gns-certificate-v1`), matching `REQUIRED_CERT_FIELDS`.
- `validators/validate_scro.py` — checks each gate uses exactly
  `{status, detail, metrics, thresholds, evidence}`, that statuses come from
  `{PASS, FAIL, NOT_RUN, NOT_ESTABLISHED}` (never `PROVEN`), and that valid
  certificates pass while invalid ones are rejected.
- `reports/scro_audit.json` — generated audit result.

Run: `python3 02_scro/validators/validate_scro.py --out 02_scro/reports/scro_audit.json`

## Modules (self-contained GNS SCRO)

- `lib/typed.py` — strict JSON encoder (no NaN/Inf), canonical JSON/digests,
  `ScroClient` flat-call transport, Welford `StreamingStat`, fail-closed
  `evaluate_gates`.
- `lib/ledger.py` — `RequirementLedger`, `OpRegistry`/`OpSpec` dispatch table.
- `lib/interface.py` — singleton pool (`canonical_module_name`, `open_client`,
  `scro_flat_call`) exposing `scro.version`, `scro.ledger` and the `gns.*`
  analytic ops (`gns.hermitian_residual`, `gns.spectrum_bounds`,
  `gns.positive_cone`, `gns.quotient_descent`, `gns.riesz_boundedness`,
  `gns.log_map_semigroup`, `gns.analytic_statement`).
- `lib/selftest.py` — 3 valid + 19 invalid certificate fixtures.
- `lib/latent.py` — certificate record, Lean 4 obligation module, fingerprints.
- `lib/analysis.py` — regime table, gate summary, claim matrix, verdicts.
- `adapters/finite_model_adapter.py` — binds Part I (`gns_finite_model.py`)
  outputs to the SCRO certificate schema.
- `lib/hardness.py` — fail-closed provenance layer over this project's own
  `lib.typed`, `lib.analysis`, `lib.latent`, `lib.interface`, `lib.ledger`
  modules. It imports them by dotted name, records each module file plus its
  sha256 as provenance, and refuses to run (`HardeningError` /
  `BackendUnavailableError`) when a module or (under `strict`) the native
  acceleration backend is missing. It resolves only `02_scro/lib` — nothing
  outside this repository.
- `lib/gns_ops.py` — GNS-specific numeric ops over `K`, `B`, `C`, `A = A_true`
  (no symmetrization, no clipping; raw residuals reported honestly).
- `lib/gns_analytic.py` — the GNS analytic test `GNS-A1..A6`:
  1. `GNS-A1` Hermitian residuals of `K, B, C, A` (rtol `1e-12`);
  2. `GNS-A2` Loewner cone `0 <= B <= K` (rtol `1e-12`);
  3. `GNS-A3` quotient descent on `ker K` (rtol `1e-10`);
  4. `GNS-A4` inverse boundedness on `range K` (Riesz, rtol `1e-10`);
  5. `GNS-A5` `A = exp(-H)`, `H = -log A` round-trip (`1e-10`);
  6. `GNS-A6` analytic statement, recorded as `theorem_proved: false`,
     scope `FINITE_DIMENSIONAL_ONLY`.

  `run_analytic_test(instance, strict=True)` emits a
  `gns-analytic-test-v1` JSON report with exact 5-key gates and raises
  `AnalyticError` under `strict` if any gate fails; `strict=False` reports
  `FAIL` instead. It never claims a theorem.
- `tests/test_scro_layer.py` — unit tests for the whole layer.
- `tests/test_gns_analytic.py` — tests for the analytic test and hardness.

Run: `python3 -m pytest 02_scro/tests 01_naive_computational/tests -q`
Run analytic test: `python3 -c "import sys; sys.path.insert(0,'02_scro'); ..."` (see
`lib/gns_analytic.py::run_analytic_test`; the tests drive it off
`finite_model_adapter.load_part1().instance`).
