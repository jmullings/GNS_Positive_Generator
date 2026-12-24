# Part I — Naive Computational Model (`01_naive_computational`)

[![Status](https://img.shields.io/badge/status-FINITE__DIAGNOSTIC-0f9d76)]()
[![Scope](https://img.shields.io/badge/scope-FINITE__DIMENSIONAL__ONLY-blue)]()
[![Theorem Proved](https://img.shields.io/badge/theorem__proved-false-informational)]()

Finite-dimensional complex matrix realisation of the Section 3.5 operator chain:
$$\text{PSD form } q \;\longrightarrow\; \text{null quotient } V/\mathcal{N}_q \;\longrightarrow\; \text{form descent } \widetilde{b} \;\longrightarrow\; \text{Riesz contraction } 0 \le A \le I \;\longrightarrow\; H = -\log A \ge 0 \;\longrightarrow\; e^{-tH} = A^t$$

This layer implements the algebraic mechanisms in finite dimension, validates exact numerical invariants, tests scale equivariance across 200 logarithmic decades, and executes a battery of 10 fail-closed negative controls. **It records a `FINITE_DIAGNOSTIC` result and never claims a universal mathematical theorem.**

---

## 1. Mathematical Construction (`gns_finite_model.py`)

### 1.1 Form Conventions
Following the ratified project convention (matching Mathlib's `inner ℂ x y`):
- All sesquilinear forms are **conjugate-linear in the first slot and linear in the second slot**:
  $$q(v, w) = v^\dagger K w = \sum_{j,k} \overline{v_j} K_{jk} w_k, \qquad b(v, w) = v^\dagger B w = \sum_{j,k} \overline{v_j} B_{jk} w_k$$
- Riesz operator convention: $\langle Ax, y \rangle_{\mathcal{H}} = \widehat{b}(x, y) \implies x^\dagger A^\dagger y = x^\dagger W^\dagger B W y$.

### 1.2 Matrix Construction Without Naive Inversion
To guarantee rank deficiency and exact domination without silently assuming $K$ is invertible:
1. **Gram Matrix $K$:** Constructed from an orthogonal Stiefel frame $U = [U_+ \mid U_{\mathrm{null}}] \in \mathrm{U}(d)$ with $r = \operatorname{rank}(q) < d$:
   $$K = U_+ \operatorname{diag}(\lambda_1^q, \dots, \lambda_r^q) U_+^\dagger, \qquad \lambda_k^q > 0$$
   Here $\dim V = 10$, $r = 6$, nullity $\dim \mathcal{N}_q = 4$.
2. **Order-Preserving Dominated Form $B$:** Generated via a positive contraction $C$ on the support of $K$ ($0 \le C \le I$):
   $$B = K^{1/2} C K^{1/2} = U_+ \operatorname{diag}(\sqrt{\lambda^q}) A_{\mathrm{true}} \operatorname{diag}(\sqrt{\lambda^q}) U_+^\dagger$$
   This guarantees $0 \le B \le K$ algebraically, ensures $B$ annihilates $\mathcal{N}_q = \operatorname{span}(U_{\mathrm{null}})$, and avoids any singular matrix inversion.
3. **Quotient Whitening Map $W$:** Isometric embedding $W : \mathbb{C}^r \to V/\mathcal{N}_q$:
   $$W = U_+ \operatorname{diag}(1/\sqrt{\lambda^q}) \implies W^\dagger K W = I_r$$
4. **Induced Riesz Contraction $A$:**
   $$A = W^\dagger B W \in \mathcal{B}(\mathbb{C}^r), \qquad A = A^*, \quad 0 \le A \le I$$

---

## 2. Primary Verification Checks (SPEC §5.3)

Every execution tests 11 core mathematical invariants against scale-aware floating-point tolerances:

| Check | Target / Invariant | Threshold | Observed Residual | Verdict |
|---|---|---|---|---|
| **Hermitian $K$** | $\|K - K^\dagger\|_F \le \varepsilon_{\mathrm{herm}} \|K\|_F$ | `1.0e-12` | `0.0` | `PASS` |
| **Hermitian $B$** | $\|B - B^\dagger\|_F \le \varepsilon_{\mathrm{herm}} \|B\|_F$ | `1.0e-12` | `0.0` | `PASS` |
| **PSD $K$** | $\lambda_{\min}(K) \ge -\varepsilon_{\mathrm{psd}} \lambda_{\max}(K)$ | `1.0e-11` | `-4.41e-16` | `PASS` |
| **PSD $B$** | $\lambda_{\min}(B) \ge -\varepsilon_{\mathrm{psd}} \lambda_{\max}(B)$ | `1.0e-11` | `-4.10e-16` | `PASS` |
| **Domination** | $\lambda_{\min}(K - B) \ge -\varepsilon_{\mathrm{psd}} \lambda_{\max}(K)$ | `1.0e-11` | `-8.15e-17` | `PASS` |
| **Quotient Isometry** | $\|W^\dagger K W - I_r\|_F \le \varepsilon_{\mathrm{iso}}$ | `2.83e-10` | `1.90e-15` | `PASS` |
| **Null Equivalence** | $q(n, n) = 0 \iff \forall w, q(n, w) = 0$ | `1.0e-10` | `1.44e-15` | `PASS` |
| **Descent Invariance** | $|b(v+n_1, w+n_2) - b(v, w)| \le \varepsilon_{\mathrm{op}}$ | `1.0e-10` | `2.89e-15` | `PASS` |
| **Riesz Equation** | $|\langle Ax, y \rangle - \widehat{b}(x, y)| \le \varepsilon_{\mathrm{op}}$ | `2.83e-10` | `1.79e-15` | `PASS` |
| **Operator Bounds** | $\lambda(A) \in [0, 1]$, $\|A\|_2 \le 1$ | `2.83e-10` | $\lambda \in [0.20, 1.00]$ | `PASS` |
| **Semigroup Law** | $\|e^{-(s+t)H} - e^{-sH} e^{-tH}\|_F \le \varepsilon_{\mathrm{op}}$ | `2.83e-10` | `1.36e-16` | `PASS` |

### Non-Spectral Series Oracles
To eliminate circular reliance on NumPy's `eigh`:
- **Gregory Matrix Logarithm Series:**
  $$- \log A = 2 \sum_{k=0}^{M-1} \frac{1}{2k+1} \left[(I - A)(I + A)^{-1}\right]^{2k+1}$$
  Step-doubling from $M=4$ to $M=128$ converges monotonically:
  $$\|H_{128} - H_{\mathrm{spectral}}\|_F = 3.43 \times 10^{-15}$$
- **Scaling-and-Squaring Taylor Exponential:** Order-16 Taylor series with 8 squarings confirms $e^{-tH} = A^t$ with Frobenius error $2.39 \times 10^{-14}$.
- **Strong Continuity:** Evaluates $\|A^t x - x\|_2$ along $t \in \{10^{-1}, 10^{-3}, 10^{-6}, 10^{-9}\}$, demonstrating monotone convergence:
  $$0.117 \;\longrightarrow\; 1.26 \times 10^{-3} \;\longrightarrow\; 1.26 \times 10^{-6} \;\longrightarrow\; 1.26 \times 10^{-9}$$

---

## 3. Negative Controls & Fault Injections (SPEC §5.4)

The model tests 10 deliberate mathematical faults. **Every fault is detected without silent repair** (no automatic symmetrisation, clipping, or masking):

| # | Control Fixture | Fault Injected | Expected Detection | Observed Status |
|---|---|---|---|---|
| 1 | `non_hermitian_input` | $B \leftarrow B + 0.15(E - E^\dagger)$ | $\|B - B^\dagger\|_F > \mathrm{tol}$ | `FAILED` (`5.75e+00`) |
| 2 | `indefinite_gram_matrix` | Negative eigenvalue $\lambda_1^q = -0.35$ | $\lambda_{\min}(K) < -\mathrm{tol}$ | `FAILED` (`-3.50e-01`) |
| 3 | `domination_violation_B_gt_K` | Eigenvalue $\lambda_{\max}(C) = 1.40 > 1$ | $\lambda_{\min}(K - B) < 0$ | `NOT_ESTABLISHED` (`-4.58e-01`) |
| 4 | `nonzero_null_space_leakage` | Off-diagonal coupling $U_+ \leftrightarrow U_{\mathrm{null}}$ | $\|U_{\mathrm{null}}^\dagger B U_+\|_F > 0$ | `NOT_ESTABLISHED` (`2.50e-01`) |
| 5 | `non_injective_A` | Exact zero eigenvalue $\lambda_1(A) = 0.0$ | $\ker A \ne \{0\}$, $\ln(0)$ blocked | `NOT_ESTABLISHED` ($\dim \ker = 1$) |
| 6 | `near_zero_eigenvalue_A` | Near-zero eigenvalue $\lambda_1(A) = 10^{-13}$ | $\lambda_1 < \varepsilon_{\mathrm{inj}}$ | `NOT_ESTABLISHED` (`1.00e-13`) |
| 7 | `eigenvalue_gt_one` | Contraction violation $\lambda(A) = 1.25$ | $H$ has negative energy | `NOT_ESTABLISHED` ($E = -0.223$) |
| 8 | `ill_conditioned_support_basis` | Condition number $\kappa(K_+) \approx 10^8$ | Quotient condition flagged | `FAILED` (`A_herm = 1.09e-09`) |
| 9 | `deliberately_perturbed_symmetry` | Skew-Hermitian noise $10^{-4}(E - E^\dagger)$ | $\|K - K^\dagger\|_F > \mathrm{tol}$ | `FAILED` (`3.83e-03`) |
| 10 | `singular_K_naive_inversion_fails` | Rank deficiency $\operatorname{nullity}(K) = 4$ | `inv(K)` residual $> 1$, quotient OK | `FINITE_DIAGNOSTIC` ($\kappa \approx 10^{18}$) |

---

## 4. Scale Equivariance & Asymptotic Regimes

The full analysis is re-run across 9 decades of form rescaling $(q, b) \mapsto (\lambda q, \lambda b)$ from $\lambda = 10^{-100}$ to $10^{+100}$:
- **Eigenvalue Drift:** $\max |\lambda(A_\lambda) - \lambda(A_1)| \le 2.11 \times 10^{-15}$
- **Generator Drift:** $\max |H_\lambda - H_1| \le 3.11 \times 10^{-15}$
- **Descent Invariance:** Normalized leakage $|b(v, n)|/\lambda \le 9.18 \times 10^{-16}$

### Small-Eigenvalue Unboundedness Diagnostic
As $\lambda_{\min}(A) \to 0^+$, the generator becomes unbounded while remaining strictly positive:
- $\lambda_{\min} = 10^{-1} \implies H_{\max} = 2.3026$, relative error on $A^{1/2} = 1.76 \times 10^{-16}$
- $\lambda_{\min} = 10^{-12} \implies H_{\max} = 27.6310$, relative error on $A^{1/2} = 4.24 \times 10^{-16}$
- $\lambda_{\min} = 10^{-100} \implies H_{\max} = 230.2585$, relative error on $A^{1/2} = 5.58 \times 10^{-15}$

---

## 5. Infinite-Dimensional Completion Counterexample

To demonstrate why strict positivity of $b$ on $V/\mathcal{N}_q$ does **not** suffice to define $H = -\log A$ on the Hilbert completion without assuming $\ker A = \{0\}$ on $\mathcal{H}$:
$$\mathcal{H}_N = \mathbb{C}^N, \quad A_N = \operatorname{diag}\left(0, 1, \frac{1}{2}, \dots, \frac{1}{N-1}\right) \implies e_0 \in \ker A_N$$
$$V_N = \left\{ v \in \mathbb{C}^N : v_0 = \sum_{k=1}^{N-1} v_k \right\} \implies e_0 \notin V_N$$
- For every non-zero $v \in V_N$, $b(v, v) = \sum_{k=1}^{N-1} \frac{|v_k|^2}{k} > 0$ strictly.
- The witness sequence $v^{(N)} = e_0 + \frac{1}{N-1} \sum_{k=1}^{N-1} e_k \in V_N$ satisfies:
  $$\|v^{(N)} - e_0\|_2^2 = \frac{1}{N-1} \;\longrightarrow\; 0, \qquad b(v^{(N)}, v^{(N)}) = \frac{1}{(N-1)^2} \sum_{k=1}^{N-1} \frac{1}{k} \;\longrightarrow\; 0$$

| $N$ | $\|v^{(N)} - e_0\|_2^2$ | $b(v^{(N)}, v^{(N)})$ | Completion Kernel Entry |
|---|---|---|---|
| $10$ | $0.1111$ | $3.49 \times 10^{-2}$ | Monotone convergence |
| $100$ | $0.0101$ | $5.28 \times 10^{-4}$ | Monotone convergence |
| $1000$ | $0.0010$ | $7.50 \times 10^{-6}$ | Monotone convergence |
| $10000$ | $0.0001$ | $9.79 \times 10^{-8}$ | Monotone convergence |

This confirms that $e_0$ enters the completion $\mathcal{H}$ with $A e_0 = 0$, proving that injectivity on $\mathcal{H}$ must be stated as an explicit hypothesis in Theorem 3.5-D.

---

## 6. Execution & Verification

### Run the standalone diagnostic
```bash
python3 01_naive_computational/gns_finite_model.py \
  --out 01_naive_computational/reports/gns_finite_diagnostic.json
```

### Run unified execution with SCRO certificate generation
```bash
python3 01_naive_computational/gns_finite_model.py \
  --with-scro \
  --out artifacts/gns_project_report.json
```

### Run the test suite
```bash
python3 -m pytest 01_naive_computational/tests -v
```

### Artifacts Emitted
- `reports/gns_finite_diagnostic.json` (SPEC §5.5 schema)
- `reports/gns_finite_diagnostic.json.sha256` (canonical sidecar)
- `artifacts/gns_project_report.json` (when run with `--with-scro`)

---

## 7. Status & Non-Claims

- **Current Status:** `FINITE_DIAGNOSTIC` (governed by `SPEC.md` §2.1).
- **Theorem Claim:** `theorem_proved = false`.
- **Exclusions:** This computation tests finite-dimensional linear algebra. It does not prove the existence of an infinite-dimensional operator, establish reflection positivity for Yang–Mills theory, identify $A$ with physical Euclidean time translations, or prove a positive mass gap.
