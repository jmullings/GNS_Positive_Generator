# Part I — Naive computational model (`01_naive_computational`)

`gns_finite_model.py` builds a finite-dimensional realisation of the Section 3.5
chain (PSD form → null-space quotient → dominated form descent → Riesz
contraction → logarithmic generator → strong continuity) and records a
`FINITE_DIAGNOSTIC` result. It never claims a theorem.

Outputs:

- default: `gns-finite-diagnostic-v1` record (SPEC §5.5 keys).
- `--with-scro`: `gns-project-report-v1` unified report with the SCRO gate block.

```
python3 01_naive_computational/gns_finite_model.py --out 01_naive_computational/reports/gns_finite_diagnostic.json
python3 01_naive_computational/gns_finite_model.py --with-scro --out artifacts/gns_project_report.json
python3 01_naive_computational/tests/test_gns_finite_model.py
```

A run also emits a `.sha256` sidecar next to the JSON output.
