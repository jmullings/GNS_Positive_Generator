<p align="center">
  <img src="GNSPositiveGeneratorProof%20Banner.png" alt="GNS Positive Generator — GNS quotient, positive contraction, logarithmic generator; Lean 4 theorem proved (3.5-A–3.5-D2); Yang–Mills physical bridge and 4D OS reconstruction not established; abstract functional-analytic theorem, not a Clay mass gap claim." width="100%">
</p>

<p align="center">
  <a href="SPEC.md"><img src="https://img.shields.io/badge/scope-Section_3.5_Abstract_Theorem-0f9d76" alt="Scope: Section 3.5 Abstract Theorem"></a>
  <a href="03_lean4/README.md"><img src="https://img.shields.io/badge/Lean_4-THEOREM__PROVED-0f9d76" alt="Lean 4: THEOREM PROVED"></a>
  <a href="02_scro/README.md"><img src="https://img.shields.io/badge/Part_II-SCRO__CERTIFIED-0f9d76" alt="SCRO: SCRO CERTIFIED"></a>
  <a href="docs/assumptions_and_scope.md"><img src="https://img.shields.io/badge/3.5--F%2FG_YM_Bridge-NOT__ESTABLISHED-6a67ab" alt="Yang-Mills Bridge: NOT ESTABLISHED"></a>
  <a href="docs/assumptions_and_scope.md"><img src="https://img.shields.io/badge/clay__mass__gap__claimed-false-6a67ab" alt="Clay Mass Gap: false"></a>
</p>

> **Epistemic Boundary & Non-Goal:**  
> This repository formally proves and computationally audits the **abstract functional-analytic theorem underlying Section 3.5 (GNS reconstruction and positive-generator construction)** of the Yang–Mills proof-path checklist.  
> **It does not construct a 4D continuum Yang–Mills theory, establish reflection positivity for Yang–Mills measures, identify $A$ with physical Yang–Mills time translations, or solve the Clay Millennium Yang–Mills existence and mass-gap problem (`clay_mass_gap_claimed = false`).**

---

## 1. Theorem Statement (GNS Quotient–Positive Contraction–Generator Theorem)

Let $V$ be a complex vector space and let $q, b : V \times V \to \mathbb{C}$ be sesquilinear forms (**conjugate-linear in the first argument, linear in the second argument**) that are Hermitian:
$$q(v, w) = \overline{q(w, v)}, \qquad b(v, w) = \overline{b(w, v)},$$
positive semidefinite, and dominated:
$$0 \le b(v, v) \le q(v, v) \qquad \forall v \in V.$$
Define the null space $\mathcal{N}_q := \{v \in V : q(v, v) = 0\}$. Then:

1. **3.5-A — GNS Quotient & Hilbert Completion:**  
   Cauchy–Schwarz ($|q(v, w)|^2 \le q(v, v)q(w, w)$) yields the equivalence
   $$v \in \mathcal{N}_q \iff \forall w \in V,\; q(v, w) = 0.$$
   Hence $\mathcal{N}_q$ is a $\mathbb{C}$-linear subspace, $\langle [v], [w] \rangle_{\mathcal{H}_0} := q(v, w)$ is a well-defined positive-definite inner product on $\mathcal{H}_0 := V / \mathcal{N}_q$, and its completion $\mathcal{H} := \overline{V / \mathcal{N}_q}$ is a complex Hilbert space.

2. **3.5-B — Dominated-Form Descent:**  
   For every $n \in \mathcal{N}_q$ and $v, w \in V$, $0 \le b(n, n) \le q(n, n) = 0$ and Cauchy–Schwarz for $b$ imply $b(v, n) = b(n, w) = 0$. Thus $\widetilde{b}([v], [w]) := b(v, w)$ is a well-defined Hermitian PSD sesquilinear form on $\mathcal{H}_0$ satisfying $0 \le \widetilde{b}(x, x) \le \|x\|^2$.

3. **3.5-C — Bounded Extension & Riesz Contraction:**  
   Since $|\widetilde{b}(x, y)| \le \sqrt{\widetilde{b}(x, x)\widetilde{b}(y, y)} \le \|x\|\|y\|$, $\widetilde{b}$ extends uniquely to a bounded Hermitian sesquilinear form $\widehat{b}$ on $\mathcal{H}$. By the Riesz representation theorem ($\langle Ax, y \rangle_{\mathcal{H}} = \widehat{b}(x, y)$), there exists a unique bounded linear operator $A \in \mathcal{B}(\mathcal{H})$ satisfying
   $$A = A^*, \qquad 0 \le A \le I, \qquad \|A\| \le 1.$$

4. **3.5-D — Logarithmic Generator & Contraction Semigroup:**  
   Assume explicitly that $A$ is **injective on the completed Hilbert space $\mathcal{H}$** ($\ker A = \{0\}$; strict positivity on $V/\mathcal{N}_q$ alone is insufficient in infinite dimensions). Then the functional calculus defines a densely defined, nonnegative, symmetric/self-adjoint generator $H = -\log A \ge 0$ on a dense core $\mathcal{D} \subseteq \mathcal{H}$, and
   $$S(t) = e^{-tH} = A^t \qquad (t \ge 0)$$
   is a strongly continuous semigroup of self-adjoint contractions with $S(0) = I$, $S(s+t) = S(s)S(t)$, $S(1) = A$, and infinitesimal generator $-H$ on $\mathcal{D}$.  
   *(Remark: Without $\ker A = \{0\}$, the construction restricts to $\mathcal{H}_+ = (\ker A)^\perp = \overline{\operatorname{ran} A}$. Moreover, $(A^t)_{t \ge 0}$ is a contraction semigroup for $t \ge 0$, not generally a group of unitary time translations.)*

---

## 2. Project Status & Layer Discipline

Every claim in this repository is governed by [`SPEC.md`](SPEC.md). Computation, certificate auditing, formal Lean proofs, and publication packaging are strictly separated and **not interchangeable**.

| Layer / Claim | Status | Scope & Artifact |
|---|---|---|
| **3.5-A** Quotient & Hilbert completion | `THEOREM_PROVED` | Infinite-dimensional Lean 4 proof (`03_lean4/GNSGenerator/Definitions.lean`, `CauchySchwarz.lean`, `NullSpace.lean`, `Quotient.lean`) |
| **3.5-B** Dominated-form descent | `THEOREM_PROVED` | Infinite-dimensional Lean 4 proof (`03_lean4/GNSGenerator/DominatedForm.lean`) |
| **3.5-C** Extension & Riesz contraction | `THEOREM_PROVED` | Infinite-dimensional Lean 4 proof (`03_lean4/GNSGenerator/Completion.lean`, `RieszOperator.lean`) |
| **3.5-D1** Finite-dim log generator | `FINITE_DIMENSIONAL_PROVEN` | Matrix spectral theorem & semigroup (`03_lean4/GNSGenerator/FiniteDimensionalGenerator.lean`) |
| **3.5-D2** Infinite-dim log generator | `THEOREM_PROVED` | Statement `InfDimLogGeneratorStatement` (`03_lean4/GNSGenerator/InfiniteDimensionalGenerator.lean`); proof `inf_dim_log_generator` (alias `inf_dim_log_generator_draft`) plus `cfc` semigroup/generator lemmas (`InfDimLogGeneratorDraft.lean`, `LogGeneratorEstimates.lean`) |
| **3.5-E** Computational & SCRO audit | `SCRO_CERTIFIED` | Finite-dimensional matrix diagnostics & 8-gate SCRO audit (`01_naive_computational/`, `02_scro/`) |
| **3.5-F** YM Euclidean time ID | `NOT_ESTABLISHED` | Physical Yang–Mills translation identification (out of scope) |
| **3.5-G** 4D OS reconstruction | `NOT_ESTABLISHED` | Continuum Yang–Mills Osterwalder–Schrader reconstruction (out of scope) |
| **Clay Millennium Mass Gap** | `NOT_ESTABLISHED` | `clay_mass_gap_claimed = false` |

---

## 3. Repository Architecture

```text
GNS_Positive_Generator/
├── SPEC.md                              # Normative specification, status vocabulary, acceptance rules
├── Makefile                             # Top-level orchestration (`make all`)
├── 01_naive_computational/              # Part I — Finite-dimensional examples, controls & counterexamples
│   ├── gns_finite_model.py              #   Rank-deficient complex Hermitian model + 10 negative controls
│   ├── configs/default_config.json
│   ├── fixtures/primary_dim10.json
│   ├── reports/gns_finite_diagnostic.json
│   └── tests/
├── 02_scro/                             # Part II — Independent SCRO certificate & 8-gate audit
│   ├── adapters/finite_model_adapter.py
│   ├── certificates/primary_certificate.json
│   ├── lib/                             #   Typed transport, ledger, selftest fixtures, native C/Python ops
│   ├── schemas/scro_gns_certificate.schema.json
│   ├── validators/validate_scro.py      #   Validates SCRO-GNS-01..08 & 3 valid / 19 invalid certs
│   ├── reports/scro_audit.json
│   └── tests/
├── 03_lean4/                            # Part III — Kernel-checked Lean 4 / Mathlib formalization
│   ├── lean-toolchain
│   ├── lakefile.toml & lake-manifest.json
│   ├── GNSGenerator.lean                #   Umbrella export module
│   ├── GNSGenerator/                    #   11 formalization modules (3.5-A..3.5-D2)
│   ├── Audit.lean                       #   `#print axioms` across all promoted declarations
│   ├── Challenge.lean                   #   Palomar statement surface (standalone, Mathlib-only, 17 `sorry`)
│   ├── Solution.lean                    #   Thin wrapper: `public import GNSGenerator`
│   ├── comparator.json                  #   Palomar comparator config (17 theorem names)
│   └── audit/{axioms.txt,theorem_inventory.txt}
├── 04_palomar/                          # Part IV — Palomar metadata and preflight scripts
│   ├── formalization.yaml               #   Registry metadata (schema v0.4)
│   └── scripts/check.sh
├── docs/                                # Formal theorem statement, notation, claim-evidence matrix
├── scripts/                             # Pipeline runners, manifest/hash checks, dashboard generator
├── artifacts/                           # `gns_project_report.json`, `run-manifest.json`, `sha256-manifest.txt`
└── reports/charts/                      # Rendered verification charts (dashboard + 4 per-element charts)
```

---

## 3.1 Verification Dashboard & Charts

All charts below are rendered directly from the machine-readable JSON reports (`artifacts/gns_project_report.json`, `01_naive_computational/reports/gns_finite_diagnostic.json`, `02_scro/reports/scro_audit.json`) by `python3 scripts/make_dashboard.py` and `python3 scripts/make_charts.py`. They visualize status only — they do **not** enlarge any claim beyond the [§2 status table](#2-project-status--layer-discipline).

### 3.1.1 Four-panel verification & mechanics dashboard

![GNS Positive Generator verification dashboard](reports/charts/dashboard.png)

- **Panel 1 — Claim × layer status matrix:** 8 claims (`3.5-A..G`) across Part I naive computational, Part II SCRO, Part III Lean 4, and Part IV Palomar. `3.5-D1` is `FINITE_DIMENSIONAL_PROVEN` in Lean 4 and Palomar; `3.5-D2` is `THEOREM_PROVED` in Lean 4 and Palomar; `3.5-E` is `N/A` in Lean 4 and Palomar (audit layer excluded); `3.5-F/3.5-G` remain `NOT_ESTABLISHED` everywhere.
- **Panel 2 — Residuals vs. thresholds:** the 10 reported finite-dimensional residuals (Hermiticity, PSD eigenvalues, quotient isometry, null-space closure, descent invariance, Riesz equation, $A$ Hermiticity, semigroup law, Taylor exponential, Gregory series) all sit far below their thresholds.
- **Panel 3 — Numerical mechanics:** Gregory matrix-log series, strong continuity at $t \to 0$, and 200-decade scale invariance.
- **Panel 4 — Defects & negative controls:** the infinite-dimensional completion counterexample sequence ($N = 10..10^4$), the 10/10 detected negative controls, and the SCRO certificate replay badge (`3/3` valid accepted, `19/19` invalid rejected).
- **Footer:** `project_status=FINITE_DIAGNOSTIC`, `scro_status=SCRO_CERTIFIED`, `lean_status=PROVEN`, `palomar_status=THEOREM_PROVED`, `ym_bridge_status=NOT_ESTABLISHED`, `clay_mass_gap_claimed=False`.

Status table sidecar: [`reports/charts/dashboard_status.txt`](reports/charts/dashboard_status.txt).

### 3.1.2 Per-element charts

| Chart | What it shows |
|---|---|
| ![Proof status](reports/charts/proof_status.png) | **Per-proof status** — every layer key in `gns_project_report.json` (`3.5-A..G`, Lean formalization A..C / D1 / D2, Palomar registration) colour-coded by status. |
| ![SCRO gates](reports/charts/scro_gates.png) | **SCRO gates** — all 8 gates `SCRO-GNS-01..08` `PASS` (`SCRO_CERTIFIED`, finite-dimensional scope). |
| ![Negative controls](reports/charts/negative_controls.png) | **Negative controls** — 10/10 defective inputs detected; each remains `NOT_ESTABLISHED` by design. |
| ![Certificate validation](reports/charts/certificate_validation.png) | **SCRO certificate fixture validation** — 3/3 valid certificates accepted, 19/19 tampered/malformed/stale certificates rejected. |

Regenerate all of them from the repository root:

```bash
python3 scripts/make_dashboard.py   # writes reports/charts/dashboard.png + dashboard_status.txt
python3 scripts/make_charts.py      # writes proof_status.png, scro_gates.png, negative_controls.png, certificate_validation.png
```

---

## 4. Part III — Lean 4 Formalization Details

The formal proof in `03_lean4/` compiles cleanly from a pinned `lean-toolchain` and `lake-manifest.json` with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide` / `Lean.ofReduceBool`**. Last full build: **`Build completed successfully (6451 jobs).`** (`lake build` in `03_lean4`, default targets `GNSGenerator` and `Audit`).

| Module | Gate | Key Declarations |
|---|---|---|
| `Definitions.lean` | `3.5-A` | `PSDHermitianForm` (conj-linear slot 1), `quad_expansion_nonneg`, algebraic lemmas |
| `CauchySchwarz.lean` | `3.5-A` | `gns_cauchy_schwarz`, `gns_null_iff_orthogonal`, `gns_null_right` |
| `NullSpace.lean` | `3.5-A` | `nullSubspace` (`N_q` as a `Submodule ℂ V`) |
| `Quotient.lean` | `3.5-A` | `GNSQuotient`, `gnsQuotientCore`, `gnsQuotient_norm_sq_mk`, `GNSHilbert` |
| `DominatedForm.lean` | `3.5-B` | `gns_dominated_diag_null`, `gns_dominated_form_vanishes_right/left`, `descendedForm` |
| `Completion.lean` | `3.5-C` | `gns_dominated_form_bounded`, `extendedDualMap`, `extendedForm`, `extendedForm_bounded` |
| `RieszOperator.lean` | `3.5-C` | `rieszContraction`, `rieszContraction_inner`, `_isSelfAdjoint`, `_norm_le_one`, `_bounds` |
| `FiniteDimensionalGenerator.lean` | `3.5-D1` | `FiniteDim.logGenerator`, `expSemigroup`, `spectralPow`, `_strongly_continuous_zero` |
| `LogGeneratorEstimates.lean` | `3.5-D2` | Scalar bounds (`exp_neg_le_quadratic`, `mul_log_sq_le`, `rpow_log_uniform_remainder`), `isPositive_of`, `spectrum_subset_Icc_of_positive` (`0 ≤ A ≤ I ⇒ σ(A) ⊆ [0,1]`) |
| `InfiniteDimensionalGenerator.lean` | `3.5-D2` | `InfDimLogGeneratorStatement` (`Prop` specification) |
| `InfDimLogGeneratorDraft.lean` | `3.5-D2` | `cfc_rpow_*` semigroup identities, `cfc_rpow_strongly_continuous_zero`, `rangeLogGenerator` (nonneg + symmetric), `cfc_rpow_generator_right_derivative`, and the proof `inf_dim_log_generator : InfDimLogGeneratorStatement` (with `inf_dim_log_generator_draft` as alias) |

*Axiom audit note:* `Audit.lean` runs `#print axioms` over 94 declarations (68-declaration base inventory at lines 12–79 plus 25 Gate 3.5-D2 queries and the canonical alias at lines 85–112). Under Lean 4's `module` olean serialization, `#print axioms` lists `[propext, Classical.choice, Quot.sound]` together with Mathlib's own module-private `Prop` proof references (`dist_nonneg'✝` from `gnsQuotientCore` onward; `ContinuousLinearMap.uniformity_eq_seminorm✝` from `extendedDualMap` onward). The final theorem `GNS.inf_dim_log_generator` depends only on `[propext, dist_nonneg'✝, Classical.choice, Quot.sound, ContinuousLinearMap.uniformity_eq_seminorm✝]` and has no `sorryAx`. These are internal Mathlib theorems, not unproved axioms or custom axioms (see `03_lean4/audit/axioms.txt`, `gate: PASS`).

---

## 5. Parts I & II — Computational Diagnostics & SCRO Audit

Parts I and II explore finite-dimensional witnesses ($\dim V = 10$, $\operatorname{rank} q = 6$, $\operatorname{nullity} = 4$) and enforce fail-closed numerical auditing without silent symmetrization or eigenvalue clipping:

- **Positive checks (`11/11`):** Hermitian symmetry ($0.0$), PSD & order $0 \le B \le K$, quotient isometry (`1.90e-15`), null-space closure (`1.20e-15`), descent invariance (`2.89e-15`), Riesz identity (`1.79e-15`), `0 ≤ A ≤ I`, $e^{-tH} = A^t$ (`1.54e-16`), independent Gregory matrix-log series (`M=128`: `3.43e-15`), Taylor scaling-and-squaring exponential (`2.39e-14`), strong continuity (`0.117 → 1.26e-9`), and 200-decade scale equivariance (`10^-100..10^+100`).
- **Negative controls (`10/10` detected):** non-Hermitian input, indefinite Gram matrix, $B > K$, null-space leakage, non-injective $A$ ($\ker A \neq \{0\}$), near-zero eigenvalue, $\lambda_{\max}(A) > 1$, ill-conditioned support ($\kappa \approx 10^8$), perturbed symmetry, and singular $K$ where naive `inv(K)` fails ($\kappa \approx 1.26 \times 10^{18}$).
- **Infinite-dimensional completion counterexample (`N = 10..10^4`):** Explicitly exhibits a sequence $v^{(N)} \in V_N$ with strict positivity on every $V_N$ yet $\|v^{(N)} - e_0\|^2 \to 0$ and $b(v^{(N)}, v^{(N)}) \to 0$, illustrating why $\ker A = \{0\}$ on the **completion** $\mathcal{H}$ is essential in `3.5-D`.
- **SCRO Gates (`SCRO-GNS-01..08`):** All 8 gates `PASS` (`SCRO_CERTIFIED`, `scope: FINITE_DIMENSIONAL_ONLY`, `theorem_proved: false`), with `3/3` valid certificates accepted and `19/19` tampered/malformed/stale certificates rejected.

---

## 6. Part IV — Palomar Package (`04_palomar/`)

The Palomar package lives inside the selected Lean project `03_lean4/`: `Challenge.lean` is a standalone, Mathlib-only statement surface (17 `sorry` theorems), `Solution.lean` is a thin wrapper that `public import`s `GNSGenerator`, and `comparator.json` names the 17 compared theorems. `04_palomar/formalization.yaml` holds the registry metadata (schema v0.4):

```bash
./04_palomar/scripts/check.sh
```

Submission goes through the official Palomar submission interface (`https://submit.palomar-registry.org/`) at an immutable 40-character commit SHA. Automated registry verification checks formal equivalence of `Challenge.lean` and `Solution.lean` under Comparator; it does not constitute human peer review or establish claims beyond the formalized statement.

---

## 7. Reproduce Everything

```bash
# 1. Run full computational + SCRO + manifest + consistency pipeline
make all
# or individually:
python3 scripts/run_all.py
python3 scripts/make_manifest.py
python3 scripts/verify_hashes.py
python3 scripts/check_claim_matrix.py

# 2. Run test suites
python3 -m pytest 01_naive_computational/tests 02_scro/tests -q

# 3. Build Lean 4 proof & run axiom audit
cd 03_lean4 && lake build
cd .. && ./scripts/verify_lean.sh   # rebuilds 03_lean4 and runs `lean Audit.lean`

# 4. Run Palomar package check (build + Challenge/Solution + axiom audit)
./04_palomar/scripts/check.sh
```

---

## 8. Explicit Exclusions (`SPEC.md` §13)

This repository does **not** claim to have:
- proved reflection positivity for 4D Yang–Mills theory;
- constructed the physical Yang–Mills Hilbert space or continuum Schwinger functions;
- identified the abstract contraction $A$ with physical Yang–Mills Euclidean time translations;
- proved nontriviality or a uniform continuum spectral gap for 4D Yang–Mills;
- solved the Clay Millennium Yang–Mills existence and mass-gap problem;
- obtained human peer review merely through automated kernel or registry checks.

---

## License & Citation

- **License:** See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
- **Citation:** See [`CITATION.cff`](CITATION.cff) and [`docs/submission_provenance.md`](docs/submission_provenance.md).