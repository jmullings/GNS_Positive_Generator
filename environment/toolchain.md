# Toolchain

Recorded in `environment/versions.json`.

- Python 3.14.10, NumPy 2.5.4 (BSD-3-Clause). `jsonschema` is not required;
  validation is implemented in `gns_finite_model.py` and `validate_scro.py`.
- Lean 4 via `leanprover/lean4:v4.38.0-rc2` (`03_lean4/lean-toolchain`) with
  Mathlib (`03_lean4/lakefile.toml`, `lake-manifest.json`). The Lean
  development `03_lean4/GNSGenerator.lean` (umbrella over nine
  `GNSGenerator/*.lean` modules) builds with `lake build` → 5589 jobs;
  `Audit.lean` runs 57 `#print axioms` queries. `03_lean4/audit/axioms.txt`
  records `gate: PASS`, permitted axioms `propext`, `Classical.choice`,
  `Quot.sound` plus two Mathlib-internal constants, `sorry_count: 0`, and no
  project-defined axiom.
- Part IV is intentionally toolchain-independent: only Lean sources and a
  POSIX shell check, no Python, no network, no unpinned dependencies.
