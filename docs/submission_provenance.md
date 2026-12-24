# Submission provenance

- `SPEC.md` is the authority for repository layout, evidence vocabulary,
  required schemas, and the claim matrix.
- Part I (`01_naive_computational/gns_finite_model.py`) computes the finite
  diagnostic record and, with `--with-scro`, the unified project report.
- Part II (`02_scro/validators/validate_scro.py`) re-audits the SCRO gate block
  against the five-key gate schema.
- Part III (`03_lean4/`) is the Mathlib formalization: umbrella module
  `GNSGenerator.lean` re-exporting the nine modules in `GNSGenerator/`.
  3.5-A/B/C and 3.5-D1 (finite-dimensional) are kernel-verified
  (`lake build` → 5589 jobs; `Audit.lean` → 57 `#print axioms` lines);
  3.5-D2 remains a `Prop` specification (`NOT_ESTABLISHED`).
  `audit/axioms.txt` records `gate: PASS` with no `sorryAx` and no custom
  `axiom`.
- Part IV (`04_palomar/`) is an independent submission package pointing at
  `../03_lean4/GNSGenerator.lean`.

Reproduce with:

```
python3 scripts/run_all.py
python3 scripts/make_manifest.py
python3 scripts/verify_hashes.py
python3 scripts/check_claim_matrix.py
```
