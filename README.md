# GNS Positive Generator — Section 3.5 proof artifacts

Proof-artifact repository for the abstract GNS reconstruction of Section 3.5
of the Yang–Mills program. Layout and evidence rules are defined in
[`SPEC.md`](SPEC.md).

## The four parts

| Part | Path | Content |
|---|---|---|
| I | `01_naive_computational/` | finite-dimensional model + `FINITE_DIAGNOSTIC` record |
| II | `02_scro/` | SCRO gate schema, validator, audit report |
| III | `03_lean4/` | Lean 4 / Mathlib formalization: umbrella `GNSGenerator.lean` + nine `GNSGenerator/*.lean` modules, `Audit.lean` |
| IV | `04_palomar/` | independently buildable Palomar package skeleton |

Supporting: `environment/`, `docs/`, `scripts/`, `artifacts/`.

## Status

| Field | Value |
|---|---|
| `project_status` | `FINITE_DIAGNOSTIC` |
| `computational_status` | `FINITE_DIAGNOSTIC` |
| `scro_status` | `SCRO_CERTIFIED` |
| `lean_status` | `THEOREM_PROVED` for 3.5-A/B/C; `FINITE_DIMENSIONAL_PROVEN` for 3.5-D1; `NOT_ESTABLISHED` for 3.5-D2 |
| `palomar_status` | `THEOREM_PROVED_FOR_3_5_ABC` (package) |
| `ym_bridge_status` | `NOT_ESTABLISHED` |
| `clay_mass_gap_claimed` | **false** |

The Lean formalization kernel-verifies 3.5-A/B/C (`THEOREM_PROVED`) and
finite-dimensional 3.5-D1 (`FINITE_DIMENSIONAL_PROVEN`): `lake build` in
`03_lean4` completed with 5589 jobs and `Audit.lean` prints axioms for all 57
declarations (no `sorryAx`, no custom `axiom`; see `03_lean4/audit/axioms.txt`).
3.5-D2 remains a `Prop` specification (`NOT_ESTABLISHED`). The continuum Yang–Mills mass gap, reflection positivity, and identification with
Yang–Mills translations are **not** established here.

## Reproduce

```
python3 scripts/run_all.py
python3 scripts/make_manifest.py
python3 scripts/verify_hashes.py
python3 scripts/check_claim_matrix.py
```

or `make all`.
