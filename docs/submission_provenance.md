# Submission provenance

- `SPEC.md` is the authority for repository layout, evidence vocabulary,
  required schemas, and the claim matrix.
- Part I (`01_naive_computational/gns_finite_model.py`) computes the finite
  diagnostic record and, with `--with-scro`, the unified project report.
- Part II (`02_scro/validators/validate_scro.py`) re-audits the SCRO gate block
  against the five-key gate schema.
- Part III (`03_lean4/`) is the Mathlib formalization: umbrella module
  `GNSGenerator.lean` re-exporting the eleven modules in `GNSGenerator/`.
  3.5-A/B/C and 3.5-D1 (finite-dimensional) are kernel-verified, and 3.5-D2
  (infinite-dimensional) is `THEOREM_PROVED` by `GNS.inf_dim_log_generator` (same-term alias `GNS.inf_dim_log_generator_draft`)
  (`lake build` → 6451 jobs; `Audit.lean` → 94 `#print axioms` lines).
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

## Palomar submission

- Attempt 1 — Settlement: `changes-required` (not ratified, not peer reviewed).
  - Submission ID: `fchw8zufi6i8`
  - Repository / commit: `jmullings/GNS_Positive_Generator` @
    `d7c1e03b13cdb7640386078cd27038ae3fb795b7`
  - Requested paths: `project_path = 03_lean4`,
    `comparator_config_path = comparator.json`,
    `formalization_metadata_path = 04_palomar/formalization.yaml`
  - Verification run `51642926144` aborted at the preflight stage (lean
    execution skipped). Diagnostic `submission.invalid`, stage
    `comparator-config`: "Comparator configuration path is not a regular
    file: comparator.json".
  - Cause: Palomar resolves `comparator_config_path` against the repository
    checkout root, not against `project_path`. The file is committed at
    `03_lean4/comparator.json`, so the option must be that
    repository-relative path.
- Attempt 2 — Settlement: `changes-required` (not ratified, not peer reviewed).
  - Submission ID: `9xr4i6wgtean`
  - Repository / commit: `jmullings/GNS_Positive_Generator` @
    `b95a0453d8c6b3ff94167c508b67b3a8452b85c0`
  - Requested paths: `project_path = 03_lean4`,
    `comparator_config_path = 03_lean4/comparator.json`,
    `formalization_metadata_path = 04_palomar/formalization.yaml`
  - Intake source preflight: `pass` (15/15 files). Verification run
    `51652233242` completed `execute` successfully (`lake build` and
    `Audit.lean` passed inside the sandbox) but failed at the Comparator:
    "lake comparator rejected the project".
  - Relationship value is the canonical `maintainer` (the prose label used by
    the reusable workflow `options` JSON is not accepted by `POST /api/submit`).
  - Cause: `Challenge.lean` imported all of `Mathlib`, so `ℂ` carried the
    `CommCStarAlgebra` instance (`instCommCStarAlgebraComplex`). Its
    `toNormedCommRing` projection took priority over `NormedField`'s, making
    the elaborated statement of `GNS.rieszContraction_inner` (and the other
    compared theorems) use a different typeclass instance path than
    `Solution`, which imports only the `GNSGenerator` module subset.
  - Fix: `03_lean4/Challenge.lean` now imports the same narrowed Mathlib module
    list as `GNSGenerator`, suppresses `instCommCStarAlgebraComplex`
    (`attribute [-instance]`), and splits the declarations and theorem
    statements into sections so both elaborate under the same instance path.
    `#check` with `pp.all` over all 17 Comparator theorems produces output
    identical to `Solution`.
- Attempt 3 — Settlement: `changes-required` (not ratified, not peer reviewed).
  - Submission ID: `k206xdxas05e`
  - Repository / commit: `jmullings/GNS_Positive_Generator` @
    `0f2a328a82ca9d47b5cc2c33dc1a9c71f3f14839`
  - Requested paths actually sent: `comparator_config_path =
    03_lean4/comparator.json` only. `project_path` and
    `formalization_metadata_path` were described above but were **not** in the
    `POST /api/submit` body, so Palomar resolved the project against the
    repository root (which has no Lakefile).
  - Verification run `51672882088` failed at preparation, stage `intake`:
    diagnostic `submission.invalid`, "project directory must contain exactly
    one of lakefile.toml or lakefile.lean". No Lean build or Comparator run
    occurred on Palomar for this attempt.
  - Fix: send `project_path = "03_lean4"` and `formalization_metadata_path =
    "04_palomar/formalization.yaml"` in the `/api/submit` JSON (all paths
    repository-relative).
- Attempt 4 — Verification requested.
  - Repository / commit: `jmullings/GNS_Positive_Generator` @ `2eb37eb`
  - Requested paths: `project_path = 03_lean4`,
    `comparator_config_path = 03_lean4/comparator.json`,
    `formalization_metadata_path = 04_palomar/formalization.yaml`
  - Submission ID: recorded after intake (see the commit that adds this
    attempt).
- In every attempt the verification tag `palomar-verify-…` and proof gist
  were deleted after intake (`proof_consumed: true`); no submission tokens
  are recorded here.
- Status is polled with the bearer token held out-of-tree, never committed.

## `source_commit`

Every artifact embeds `source_commit`, resolved at run time from `git rev-parse
HEAD`. Because an artifact can only record a commit that already exists, the
pipeline is reproducible but not self-consistent on the very first pass: commit
the code, run the pipeline, then commit the artifacts. `source_commit` is
therefore the commit whose *sources* produced the artifacts, which is one commit
behind the commit that adds them.

`02_scro/validators/validate_scro.py` and the negative controls in
`01_naive_computational/gns_finite_model.py` enforce that the diagnostic,
certificate, and audit layers all agree on the same `source_commit`; a mismatch
is reported as `stale_source_commit`. To check a checkout, compare the
embedded value against the parent of the commit that last touched the
artifacts:

```
git log -2 --format='%H %s' -- artifacts/gns_project_report.json
```

The recorded value is a real 40-character SHA; `UNCOMMITTED_STANDALONE` only
appears when the tree is not under version control.
