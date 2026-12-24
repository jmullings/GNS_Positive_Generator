# SPEC.md --- GNS Reconstruction and Positive-Generator Proof Project

## 1. Project purpose

Create a dedicated, reproducible repository that develops and audits the
abstract theorem underlying **Section 3.5 (GNS reconstruction and
positive-generator construction)**, with four coordinated deliverables:

1.  **Naive Computational Proof** --- finite-dimensional numerical
    examples, diagnostics, and counterexamples.
2.  **SCRO Project Proof** --- independent, auditable
    residual/certificate architecture for computational claims.
3.  **Lean 4 Proof** --- kernel-checked formalization of the abstract
    mathematical theorem.
4.  **Palomar Publication Package** --- a pinned, minimal, independently
    reproducible submission containing the formal statement, proof,
    comparator configuration, metadata, and required policy materials.

The project must distinguish mathematical proof from computational
evidence and from the Yang--Mills application. The four parts are
complementary but are **not interchangeable**.

The primary mathematical target is the abstract chain:

\[ (q,b)`\longrightarrow `{=tex}`\mathcal `{=tex}H
`\longrightarrow `{=tex}A `\longrightarrow `{=tex}H=-`\log `{=tex}A
`\longrightarrow `{=tex}(e\^{-tH})\_{t`\geq 0`{=tex}}. \]

Here (q) and (b) are Hermitian positive semidefinite sesquilinear forms
on a complex vector space (V), with
(0`\leq `{=tex}b(v,v)`\leq `{=tex}q(v,v)). The Hilbert space
(`\mathcal `{=tex}H) is the completion of the quotient by the null space
of (q). The form (b) descends, extends continuously, and is represented
by a bounded positive self-adjoint contraction (A). If (A) is injective
on (`\mathcal `{=tex}H), the spectral calculus defines the nonnegative
self-adjoint operator (H=-`\log `{=tex}A), and (e^{-tH}=A^t) is a
strongly continuous contraction semigroup for (t`\geq0`{=tex}).

**Non-goal:** this project does not, merely by proving the abstract
theorem, establish reflection positivity for Yang--Mills, identify (A)
with physical Yang--Mills time translations, construct a continuum
Yang--Mills theory, or prove a Yang--Mills mass gap.

## 2. Normative principles

The words **MUST**, **MUST NOT**, **SHOULD**, and **MAY** are to be
interpreted as requirements for project implementation.

### 2.1 Evidence discipline

Every claim MUST be labelled as one of:

-   `THEOREM_PROVED` --- supported by a mathematical proof or
    kernel-checked Lean theorem.
-   `FINITE_DIAGNOSTIC` --- supported by finite-dimensional computation
    only.
-   `SCRO_CERTIFIED` --- a computational certificate has passed the
    specified SCRO validation protocol; scope remains computational
    unless separately proved.
-   `CONJECTURE` --- mathematically plausible but not established.
-   `NOT_ESTABLISHED` --- required hypotheses or proof obligations
    remain open.
-   `NOT_RUN` --- required execution or dependency was unavailable.
-   `FAILED` --- a specified test or proof obligation failed.

A successful numerical test MUST NOT be promoted to a theorem. A Lean
theorem MUST NOT be described as proving a stronger informal statement
than its formal type expresses. A Palomar mechanical verification MUST
NOT be described as human peer review, novelty certification, or
validation of claims outside the pinned formal statement.

### 2.2 Reproducibility

Every executable result MUST record:

-   source commit SHA;
-   input/configuration hash;
-   toolchain and dependency versions;
-   command line;
-   random seed, where applicable;
-   platform/runtime information;
-   exit status;
-   output artifact paths and SHA-256 hashes.

No report may claim a run was independently reproduced unless the second
execution and its provenance are recorded.

### 2.3 Separation of layers

The repository MUST keep the four proof parts in separate directories
and MUST provide a claim-to-evidence map. Shared definitions may be
reused, but a result from one layer cannot silently certify another
layer.

## 3. Mathematical specification

### 3.1 Base data and conventions

Let (V) be a complex vector space. Let
(q,b:V`\times `{=tex}V`\to`{=tex}`\mathbb `{=tex}C) be sesquilinear,
conjugate-linear in the first slot and linear in the second, and
Hermitian:

\[ q(v,w)=`\overline{q(w,v)}`{=tex},`\qquad`{=tex}
b(v,w)=`\overline{b(w,v)}`{=tex}. \]

Assume positive semidefiniteness and domination:

\[ q(v,v)`\geq0`{=tex},`\qquad `{=tex}b(v,v)`\geq0`{=tex},`\qquad`{=tex}
b(v,v)`\leq `{=tex}q(v,v)`\quad`{=tex}(v`\in `{=tex}V). \]

Define

\[ `\mathcal `{=tex}N_q={v`\in `{=tex}V:q(v,v)=0}. \]

The project MUST prove the equivalence

\[ v`\in`{=tex}`\mathcal `{=tex}N_q `\iff`{=tex}
`\forall `{=tex}w`\in `{=tex}V, q(v,w)=0, \]

using Cauchy--Schwarz for positive semidefinite Hermitian forms. It MUST
establish that (`\mathcal `{=tex}N_q) is a complex subspace and that (q)
induces a well-defined positive-definite inner product on
(V/`\mathcal `{=tex}N_q).

Let

\[ `\mathcal `{=tex}H=`\overline{V/\mathcal N_q}`{=tex} \]

be the Hilbert completion.

### 3.2 Theorem 3.5-A --- quotient construction

Prove:

1.  Cauchy--Schwarz: \[ \|q(v,w)\|\^2`\leq `{=tex}q(v,v)q(w,w). \]
2.  The null-space characterization above.
3.  (`\mathcal `{=tex}N_q) is a subspace.
4.  The quotient form \[
    `\langle[v]`{=tex},\[w\]`\rangle`{=tex}\_{`\mathcal `{=tex}H_0}=q(v,w)
    \] is well-defined and positive definite on
    (`\mathcal `{=tex}H_0=V/`\mathcal `{=tex}N_q).
5.  Its completion (`\mathcal `{=tex}H) is a Hilbert space.

The formalization MUST make the inner-product convention explicit and
consistent throughout.

### 3.3 Theorem 3.5-B --- descent of the dominated form

Prove that (b) vanishes whenever either argument belongs to
(`\mathcal `{=tex}N_q). In particular, for
(n`\in`{=tex}`\mathcal `{=tex}N_q),

\[ 0`\leq `{=tex}b(n,n)`\leq `{=tex}q(n,n)=0. \]

Cauchy--Schwarz for (b) then gives (b(v,n)=b(n,v)=0) for every
(v`\in `{=tex}V). Therefore

\[ `\widetilde `{=tex}b(\[v\],\[w\])=b(v,w) \]

is well-defined on (V/`\mathcal `{=tex}N_q), Hermitian, positive
semidefinite, and satisfies

\[ 0`\leq`{=tex}`\widetilde `{=tex}b(x,x)`\leq`{=tex}\|x\|\^2. \]

### 3.4 Theorem 3.5-C --- extension and Riesz representation

Use Cauchy--Schwarz for (b) and domination to prove

\[ \|`\widetilde `{=tex}b(x,y)\| `\leq`{=tex}
`\sqrt{\widetilde b(x,x)\widetilde b(y,y)}`{=tex}
`\leq `{=tex}\|x\|,\|y\|. \]

Prove that (`\widetilde `{=tex}b) has a unique continuous extension
(`\widehat `{=tex}b) to (`\mathcal `{=tex}H). Apply the Riesz
representation theorem, with the declared inner-product convention, to
obtain a unique bounded linear operator
(A:`\mathcal `{=tex}H`\to`{=tex}`\mathcal `{=tex}H) satisfying

\[
`\langle `{=tex}Ax,y`\rangle`{=tex}\_{`\mathcal `{=tex}H}=`\widehat `{=tex}b(x,y).
\]

Prove:

\[
A=A\^\*,`\qquad 0`{=tex}`\leq `{=tex}A`\leq `{=tex}I,`\qquad `{=tex}\|A\|`\leq1`{=tex}.
\]

The proof MUST establish continuity and boundedness before invoking
Riesz representation. It MUST NOT hide asymmetry by silently replacing
an operator with its symmetrization.

### 3.5 Theorem 3.5-D --- logarithmic generator

For the full-space theorem, assume explicitly:

\[
`\ker `{=tex}A={0}`\quad`{=tex}`\text{on the completed Hilbert space }`{=tex}`\mathcal `{=tex}H.
\]

Let (E) be the spectral resolution of the bounded positive self-adjoint
operator (A), so

\[ A=`\int`{=tex}\_{\[0,1\]}`\lambda`{=tex},dE(`\lambda`{=tex}). \]

Injectivity gives (E({0})=0). Define

\[ H=-`\log `{=tex}A
=`\int`{=tex}\_{(0,1\]}-`\log`{=tex}(`\lambda`{=tex}),dE(`\lambda`{=tex})
\]

on the domain

\[ `\mathcal `{=tex}D(H)= `\left`{=tex}{x`\in`{=tex}`\mathcal `{=tex}H:
`\int`{=tex}\_{(0,1\]}\|`\log`{=tex}`\lambda`{=tex}\|\^2
,d`\langle `{=tex}x,E(`\lambda`{=tex})x`\rangle`{=tex}\<`\infty`{=tex}
`\right`{=tex}}. \]

Prove that:

1.  (`\mathcal `{=tex}D(H)) is dense; for example, use the spectral
    subspaces (E(\[`\varepsilon`{=tex},1\])`\mathcal `{=tex}H).
2.  \(H\) is self-adjoint and nonnegative.
3.  For (t`\geq0`{=tex}), \[ e^{-tH}=A^t
    =`\int`{=tex}\_{(0,1\]}`\lambda`{=tex}\^t,dE(`\lambda`{=tex}). \]
4.  ((A\^t)\_{t`\geq0`{=tex}}) is a semigroup of self-adjoint
    contractions.
5.  It is strongly continuous at (t=0), and hence strongly continuous on
    (\[0,`\infty`{=tex})), using dominated convergence.

If (`\ker `{=tex}A`\neq`{=tex}{0}), the project MAY state the
corresponding theorem on \[
`\mathcal `{=tex}H\_+=(`\ker `{=tex}A)\^`\perp`{=tex}
=`\overline{\operatorname{ran}A}`{=tex}, \] but MUST label this as the
restricted-space version. The theorem MUST NOT claim that
(-`\log `{=tex}A) is a densely defined self-adjoint operator on all of
(`\mathcal `{=tex}H) without the necessary treatment of the zero
spectral subspace.

### 3.6 Scope boundary: semigroup versus physical translations

The construction above yields a strongly continuous self-adjoint
contraction semigroup from (A). It does not by itself identify this
semigroup with a physical Euclidean time-translation semigroup.

That identification is a separate application theorem requiring an
appropriate observable algebra, reflection map, reflection-positive
functional/state, translation action, continuity assumptions, and a
proof that the induced operator is the physical translation operator.
Any such Yang--Mills bridge MUST be tracked separately as
`NOT_ESTABLISHED` until its own hypotheses are verified.

## 4. Repository architecture

The repository SHOULD use the following layout. Names may be adjusted
before implementation, but the four top-level parts and their separation
MUST remain.

``` text
gns-positive-generator/
├── SPEC.md
├── README.md
├── LICENSE
├── NOTICE
├── CITATION.cff
├── .gitignore
├── Makefile
├── environment/
│   ├── versions.json
│   └── toolchain.md
├── docs/
│   ├── theorem_statement.md
│   ├── assumptions_and_scope.md
│   ├── claim_evidence_matrix.md
│   ├── notation.md
│   └── submission_provenance.md
├── 01_naive_computational/
│   ├── README.md
│   ├── gns_finite_model.py
│   ├── fixtures/
│   ├── tests/
│   ├── configs/
│   └── reports/
├── 02_scro/
│   ├── README.md
│   ├── certificates/
│   ├── validators/
│   ├── schemas/
│   ├── tests/
│   └── reports/
├── 03_lean4/
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── GNSGenerator/
│   │   ├── Definitions.lean
│   │   ├── CauchySchwarz.lean
│   │   ├── NullSpace.lean
│   │   ├── Quotient.lean
│   │   ├── DominatedForm.lean
│   │   ├── Completion.lean
│   │   ├── RieszOperator.lean
│   │   ├── FiniteDimensionalGenerator.lean
│   │   └── InfiniteDimensionalGenerator.lean
│   ├── GNSGenerator.lean
│   ├── Audit.lean
│   ├── README.md
│   └── audit/
│       ├── axioms.txt
│       └── theorem_inventory.txt
├── 04_palomar/
│   ├── README.md
│   ├── Challenge.lean
│   ├── Solution.lean
│   ├── comparator.json
│   ├── formalization.yaml
│   ├── LICENSE
│   ├── NOTICE
│   └── scripts/
├── scripts/
│   ├── run_all.py
│   ├── make_manifest.py
│   ├── verify_hashes.py
│   └── check_claim_matrix.py
└── artifacts/
    ├── run-manifest.json
    ├── sha256-manifest.txt
    └── release/
```

The Palomar directory MUST be independently buildable from a clean
checkout and MUST NOT depend on Python, SCRO binaries, local absolute
paths, unpinned files, or network-fetched proof artifacts during the
proof check.

## 5. Part I --- Naive Computational Proof

### 5.1 Purpose

This part provides intuition, finite-dimensional examples, numerical
diagnostics, and negative controls. It is not a proof of the
infinite-dimensional theorem.

### 5.2 Required implementation

Implement finite-dimensional complex matrices:

-   (K), representing the Gram matrix of (q);
-   (B), representing the dominated form (b);
-   a quotient basis for the range/support of (K);
-   the induced finite-dimensional contraction (A);
-   eigenvalues and the finite-dimensional logarithmic generator.

Use a construction that enforces the intended order relation, such as

\[ T=K^{1/2}CK^{1/2},`\qquad 0`{=tex}`\leq `{=tex}C`\leq `{=tex}I, \]

with the induced operator defined on the support of (K), not by assuming
(K) is invertible.

### 5.3 Required checks

The implementation MUST test:

1.  Hermitian symmetry of (K) and (B).
2.  Positive semidefiniteness of (K) and (B).
3.  The order condition (0`\leq `{=tex}B`\leq `{=tex}K).
4.  Rank deficiency and null-space handling.
5.  Well-defined quotient descent.
6.  Symmetry and positivity of the induced operator.
7.  Contraction bound (0`\leq`{=tex}`\lambda`{=tex}(A)`\leq1`{=tex}).
8.  Injectivity separately from positive semidefiniteness.
9.  Finite-dimensional computation of (-`\log`{=tex}`\lambda`{=tex})
    only for strictly positive eigenvalues.
10. Semigroup identities (A^{s+t}=A^sA\^t) and numerical continuity
    checks.

Numerical tolerances MUST be scale-aware and reported. The
implementation MUST report raw eigenvalues and residuals, not only
Boolean pass/fail values.

### 5.4 Required negative controls

Include fixtures for:

-   non-Hermitian input;
-   indefinite Gram matrix;
-   violation of (B`\leq `{=tex}K);
-   nonzero null-space leakage;
-   non-injective (A);
-   an eigenvalue at or numerically near zero;
-   an eigenvalue greater than one;
-   ill-conditioned support basis;
-   deliberately perturbed symmetry;
-   a case where naive inversion of (K) fails because (K) is singular.

A negative control MUST fail or return a clearly scoped
`NOT_ESTABLISHED` result. It MUST NOT be silently repaired by
symmetrization or eigenvalue clipping without recording the repair and
preserving the original failure evidence.

### 5.5 Output schema

Each run MUST produce JSON with at least:

``` json
{
  "schema": "gns-finite-diagnostic-v1",
  "run_id": "...",
  "source_commit": "...",
  "seed": 0,
  "dimensions": {},
  "assumptions": {},
  "metrics": {},
  "thresholds": {},
  "negative_controls": {},
  "status": "FINITE_DIAGNOSTIC",
  "theorem_proved": false,
  "artifacts": {}
}
```

## 6. Part II --- SCRO Project Proof

### 6.1 Purpose

The SCRO layer supplies an independent computational audit and
certificate-validation architecture for the finite-dimensional
diagnostics. It is not a substitute for the Lean proof or for analytic
spectral theory.

### 6.2 Required responsibilities

The SCRO integration MUST:

-   consume explicit input matrices and finite-diagnostic records;
-   validate dimensions, Hermitian residuals, positivity bounds, order
    bounds, quotient/support construction, and operator residuals;
-   preserve both the physical/numerical record and the
    certificate/audit record;
-   bind certificates to source hashes, input hashes, validator version,
    and numerical environment;
-   reject stale, malformed, mismatched, or tampered certificates;
-   expose only documented certificate records across any ABI boundary;
-   avoid treating opaque latent comparisons as mathematical proof;
-   distinguish `PASS`, `FAIL`, `NOT_RUN`, and `NOT_ESTABLISHED`.

SCRO MUST NOT silently modify input matrices, replace an asymmetric
matrix by its Hermitian part, clip negative eigenvalues, or discard
failed residuals. If a diagnostic normalization is useful, preserve both
pre-normalization and post-normalization values and label the
transformation.

### 6.3 Gate schema

Every SCRO gate MUST use exactly these five top-level keys:

``` json
{
  "status": "PASS | FAIL | NOT_RUN | NOT_ESTABLISHED",
  "detail": "...",
  "metrics": {},
  "thresholds": {},
  "evidence": []
}
```

Suggested gates:

-   `SCRO-GNS-01`: input integrity and provenance;
-   `SCRO-GNS-02`: Hermitian-form checks;
-   `SCRO-GNS-03`: PSD and domination checks;
-   `SCRO-GNS-04`: null-space and quotient checks;
-   `SCRO-GNS-05`: induced contraction checks;
-   `SCRO-GNS-06`: injectivity and zero-spectrum checks;
-   `SCRO-GNS-07`: finite-dimensional generator and semigroup checks;
-   `SCRO-GNS-08`: certificate integrity and replay.

A gate may be `PASS` only within its declared finite-dimensional scope.
It MUST NOT use `PROVEN` as a status for a numerical computation.

### 6.4 Certificate validation

The validator MUST include valid and invalid certificate fixtures. It
MUST report accepted-valid and rejected-invalid counts separately. A
report in which every certificate is rejected MUST NOT be described as a
successful certificate-validation suite.

The certificate MUST include enough information for deterministic replay
or independent recomputation. Any stochastic component MUST record its
seed and distribution.

### 6.5 SCRO conclusion

The SCRO report may certify that a specified finite-dimensional instance
satisfies specified numerical conditions within declared tolerances. It
cannot establish the universal quantifiers over arbitrary (V), prove
existence of the Hilbert completion, or replace the spectral theorem.

## 7. Part III --- Lean 4 proof

### 7.1 Purpose

Lean 4 with Mathlib is the authoritative formal proof layer for the
abstract theorem. The objective is a complete, auditable formalization
with no `sorry`, no project-defined axioms, and no unapproved axiomatic
shortcuts.

### 7.2 Toolchain

-   Pin an exact Lean toolchain in `lean-toolchain`.
-   Pin Mathlib to an exact revision in the Lake manifest.
-   Record the toolchain and Mathlib revisions in the release manifest.
-   Do not assume a Palomar baseline from a different registry entry.
    Before preparing a submission, inspect the current Palomar template,
    policy, comparator, and supported Lean image, then pin the required
    version.
-   The project MUST compile offline after dependencies are cached.

### 7.3 Formalization stages

**Stage A --- quotient theorem**

Formalize the positive semidefinite Hermitian form, Cauchy--Schwarz
inequality, null-space equivalence, quotient submodule, induced inner
product, and completion.

**Stage B --- descent theorem**

Formalize (0`\leq `{=tex}b`\leq `{=tex}q), prove that (b) vanishes on
the null space of (q), and define the descended form on the quotient.

**Stage C --- bounded extension and Riesz operator**

Formalize the bound on the descended form, its continuous extension to
the completion, and Riesz representation. Prove the represented operator
is linear, bounded, self-adjoint, positive, and contractive.

**Stage D1 --- finite-dimensional logarithmic generator**

Formalize the finite-dimensional spectral decomposition and logarithm
under strict positivity/injectivity. Label this result
`FINITE_DIMENSIONAL_PROVEN`; it is not the full infinite-dimensional
theorem.

**Stage D2 --- infinite-dimensional logarithmic generator**

Formalize the spectral measure/functional calculus for the bounded
positive self-adjoint operator. Prove dense domain, self-adjointness,
nonnegativity, the identity (e^{-tH}=A^t), semigroup properties, and
strong continuity.

If the required Mathlib API is unavailable or incomplete, record the
precise missing theorem/API and keep Stage D2 `NOT_ESTABLISHED`. Do not
introduce an axiom to bypass the gap.

### 7.4 Theorem naming and status

Use stable theorem names, for example:

-   `gns_cauchy_schwarz`
-   `gns_null_iff_orthogonal`
-   `gns_quotient_inner_product`
-   `gns_dominated_form_descends`
-   `gns_dominated_form_bounded`
-   `gns_riesz_positive_contraction`
-   `gns_finite_dimensional_log_generator`
-   `gns_infinite_dimensional_log_generator`
-   `gns_strongly_continuous_semigroup`

Names are illustrative; final names MUST be listed in
`audit/theorem_inventory.txt`.

### 7.5 Axiom and trust audit

The release MUST run:

``` lean
#print axioms GNSGenerator.gns_cauchy_schwarz
#print axioms GNSGenerator.gns_dominated_form_descends
#print axioms GNSGenerator.gns_riesz_positive_contraction
```

and the corresponding commands for every promoted theorem.

Permitted foundational axioms MUST be documented. The project MUST
identify any use of classical choice, propositional extensionality,
quotient soundness, or noncomputable definitions. It MUST reject
`sorryAx`, project-defined axioms, unapproved oracle use, and unreviewed
external axioms.

A zero-`sorry` claim MUST be supported by source scanning and successful
compilation of the exact pinned commit.

### 7.6 Lean status rules

-   `PROVEN`: general theorem is kernel-checked with intended hypotheses
    and audited dependencies.
-   `FINITE_DIMENSIONAL_PROVEN`: only the finite-dimensional version is
    formalized.
-   `DEFERRED_TO_FORMAL_PROOF`: statement is specified but not yet
    kernel-checked.
-   `NOT_ESTABLISHED`: theorem or required bridge is incomplete.
-   `NOT_RUN`: compilation was not performed.

## 8. Part IV --- Palomar publication package

### 8.1 Purpose

Prepare a self-contained formal comparison entry for the abstract
GNS/contraction/generator theorem. Palomar submission is a
publication/verification packaging step, not an additional proof method.

The package MUST be based on the actual current Palomar submission
instructions and template. URLs, toolchain versions, size limits,
file-header requirements, comparator schema, scripts, and policy rules
MUST be checked at preparation time rather than copied from an old note.

### 8.2 Submission boundary

The Palomar `Challenge.lean` MUST contain the precise formal
statement(s) being compared. `Solution.lean` MUST prove those statements
using the permitted dependencies. The comparator MUST check the intended
theorem declarations and their type dependencies.

The Challenge surface SHOULD be minimal and focused. It MUST NOT include
Python numerical outputs, SCRO certificates, speculative Yang--Mills
claims, or unrelated project infrastructure as if these were proof
dependencies.

The formal publication claim SHOULD be:

> A dominated positive Hermitian sesquilinear form on a pre-Hilbert
> quotient extends to a bounded positive self-adjoint contraction on its
> Hilbert completion; under injectivity, the associated spectral
> logarithm defines a nonnegative self-adjoint generator whose
> exponential yields a strongly continuous self-adjoint contraction
> semigroup.

If the full infinite-dimensional logarithmic-generator theorem is not
formalized, the Challenge MUST state only the completed theorem actually
proved (for example, the quotient/descent/Riesz theorem or a separately
labelled finite-dimensional generator theorem). The publication package
MUST NOT imply that a planned theorem has already been proved.

### 8.3 Required files

The Palomar package SHOULD contain:

-   `Challenge.lean` --- statement-only comparison surface;
-   `Solution.lean` --- proof of the compared declarations;
-   `comparator.json` --- exact declaration and comparison
    configuration;
-   `formalization.yaml` --- theorem metadata and provenance;
-   `LICENSE` --- compatible repository license;
-   `NOTICE` --- required notices for reused material;
-   Palomar-required scripts and metadata, copied/adapted from the
    official template;
-   `README.md` --- build and reproduction instructions.

The exact required file set MUST be reconciled with the current official
template and policy.

### 8.4 Provenance and licensing

All copied or adapted code MUST be identified with source repository,
immutable commit, file path, license, and modification status. Do not
copy the unrelated Lorentz-algebra entry's statement or proof. Its
Palomar workflow may be used only as an example of packaging if current
policy confirms it.

Do not imply endorsement by Palomar, Mathlib, SCRO, physlib, or any
external project. The entry must identify the responsible
author/maintainer and accurately describe whether the result is new, a
formalization of known mathematics, or a computational method.

### 8.5 Submission sequence

1.  Confirm the current official Palomar policy, template, toolchain,
    comparator, and preflight instructions.
2.  Create an ordinary public repository if required by the current
    policy; do not assume template-derived repository metadata is
    acceptable.
3.  Copy/adapt the official template in accordance with its license and
    instructions.
4.  Place the minimal Challenge and Solution files in the required
    layout.
5.  Run source checks, metadata validation, Lake build, and comparator
    locally in the supported environment.
6.  Review every automated finding and correct scope or metadata
    mismatches.
7.  Commit the final immutable snapshot.
8.  Record the exact 40-character commit SHA.
9.  Submit through the official submission interface if that remains the
    required on-ramp.
10. Preserve the registry record, mechanical report, automated review,
    source archive receipt, and all hashes.

No submission may be described as registered or verified until the
registry reports that outcome for the exact submitted commit.

## 9. Cross-layer claim/evidence matrix

Maintain `docs/claim_evidence_matrix.md` with at least the following
rows:

  ---------------------------------------------------------------------------------------
  Claim             Computational   SCRO                   Lean 4         Palomar
  ----------------- --------------- ---------------------- -------------- ---------------
  PSD-form          Illustrative    Numerical audit only   General        Only if
  Cauchy--Schwarz   tests                                  theorem        included in
                                                                          Challenge

  Null-space        Finite examples Residual/certificate   General        Only if
  quotient                          checks                 theorem        included in
                                                                          Challenge

  Dominated-form    Finite examples Numerical audit only   General        Only if
  descent                                                  theorem        included in
                                                                          Challenge

  Riesz contraction Matrix examples Numerical audit only   General        Only if
                                                           theorem        included in
                                                                          Challenge

  Logarithmic       Finite spectrum Numerical audit only   Finite or      Exact compared
  generator                                                infinite       theorem only
                                                           theorem,       
                                                           explicitly     
                                                           labelled       

  Strong continuity Finite          No continuum           General        Exact compared
                    numerical       certification          theorem if     theorem only
                    checks                                 completed      

  YM reflection     Not established Not established by     Separate       Excluded unless
  positivity                        this project           formal theorem independently
                                                           if available   proved

  Identification    Not established Not established        Separate       Excluded unless
  with YM                                                  bridge theorem independently
  translations                                             required       proved

  YM continuum mass Not established Not established        Not            Must not be
  gap                                                      established by claimed
                                                           this abstract  
                                                           project        
  ---------------------------------------------------------------------------------------

## 10. Unified reporting schema

The project-level report MUST use the five-key gate structure for each
gate:

``` json
{
  "status": "PROVEN | FINITE_DIMENSIONAL_PROVEN | FINITE_DIAGNOSTIC | SCRO_CERTIFIED | NOT_ESTABLISHED | NOT_RUN | FAILED",
  "detail": "...",
  "metrics": {},
  "thresholds": {},
  "evidence": []
}
```

A project summary MUST include:

-   `project_status`;
-   `theorem_scope`;
-   `computational_status`;
-   `scro_status`;
-   `lean_status`;
-   `palomar_status`;
-   `ym_bridge_status`;
-   `clay_mass_gap_claimed` (must remain `false` for this project);
-   `source_commit`;
-   `toolchain`;
-   `sha256_manifest`.

Do not use one aggregate `PASS` to hide a failed or unrun subgate.

## 11. Testing and acceptance criteria

### 11.1 Part I acceptance

-   All required positive fixtures pass within declared tolerances.
-   All negative controls are detected.
-   Raw residuals, eigenvalues, and thresholds are present.
-   Reports are deterministic for fixed inputs/seeds.
-   No output claims a universal theorem.

### 11.2 Part II acceptance

-   SCRO gates use exactly the five-key schema.
-   Valid certificates are accepted and invalid certificates rejected.
-   Tampering, stale hashes, wrong dimensions, and mismatched source
    commits are detected.
-   All numerical claims retain finite-dimensional scope.

### 11.3 Part III acceptance

-   Pinned Lean project builds from a clean checkout.
-   Promoted theorem declarations compile with no `sorry`.
-   Axiom reports are generated and reviewed.
-   Theorem statements match the mathematical specification.
-   Finite-dimensional and infinite-dimensional results are not
    conflated.
-   Stage D2 remains unpromoted until all spectral-calculus and
    strong-continuity obligations are proved.

### 11.4 Part IV acceptance

-   Palomar package matches the current official template and policy.
-   Challenge declarations are minimal and precise.
-   Comparator checks the intended declarations.
-   Exact source commit, dependency revisions, toolchain, license, and
    provenance are recorded.
-   Submission/registration status is reported only from the registry's
    actual response.

### 11.5 Overall project acceptance

The project is complete when all four parts have reproducible
deliverables and an honest claim/evidence matrix. Completion of the
repository does not imply completion of the Yang--Mills bridge.

## 12. Development milestones

1.  **M0 --- Specification freeze:** approve this SPEC and freeze
    notation, theorem assumptions, status vocabulary, and repository
    layout.
2.  **M1 --- Finite model:** implement the matrix model and negative
    controls.
3.  **M2 --- SCRO audit:** validate finite-model records and certificate
    replay.
4.  **M3 --- Lean quotient/descent:** complete 3.5-A and 3.5-B.
5.  **M4 --- Lean Riesz contraction:** complete 3.5-C.
6.  **M5 --- Finite-dimensional generator:** complete and label 3.5-D
    finite-dimensional theorem.
7.  **M6 --- Infinite-dimensional generator:** complete spectral
    calculus, domain, self-adjointness, and strong continuity.
8.  **M7 --- Cross-layer audit:** reconcile all claims, reports, hashes,
    and theorem names.
9.  **M8 --- Palomar packaging:** build the minimal submission package
    and run official preflight/comparator.
10. **M9 --- Publication snapshot:** submit the exact immutable commit
    and archive the returned evidence.

Milestones MUST be marked complete only when their acceptance criteria
are met.

## 13. Explicit exclusions

This repository MUST NOT claim to have:

-   proved Yang--Mills reflection positivity;
-   constructed the physical Yang--Mills Hilbert space;
-   identified the abstract contraction (A) with Yang--Mills time
    translation;
-   established the continuum limit or nontriviality of four-dimensional
    Yang--Mills;
-   proved a uniform spectral gap across regulators or infinite volume;
-   solved the Yang--Mills existence and mass-gap problem;
-   obtained human peer review or novelty certification merely by
    passing automated checks.

Any future Yang--Mills application MUST be a separately specified
project or a separately gated extension with its own assumptions,
theorem statements, and evidence.

## 14. Definition of done

The project is ready for publication when:

-   the four parts are implemented and independently reproducible;
-   all mathematical claims are mapped to exact evidence;
-   the Lean theorem inventory and axiom audit are clean;
-   the Palomar package checks the exact intended theorem at a pinned
    commit;
-   the repository contains no misleading theorem labels or unsupported
    proof claims;
-   the README explains the difference between numerical diagnostics,
    SCRO certificates, Lean proof, and registry verification;
-   the Yang--Mills bridge and Clay mass-gap status remain explicitly
    separate and `NOT_ESTABLISHED`.

**Governing rule:** computation explores and tests examples; SCRO audits
computational evidence; Lean proves the stated abstract theorem; Palomar
preserves and mechanically verifies the exact formal submission. None of
these layers may claim more than its evidence establishes.
Yes. There is a clear on-ramp, provided we keep the submission target narrow: **the abstract Section 3.5 GNS reconstruction and positive-generator theorem**, not a claim that Yang–Mills existence or the mass gap has been proved.

The key is to treat this as one mathematical result with four complementary evidence layers—not four competing proofs. The Lean theorem is the authoritative formal proof; the other three parts explain, audit, and package it.

## **1. Where the proof belongs**

I would make the **Lean 4 project the mathematical centre of the repository**:

```plaintext
GNS_Positive_Generator/
│
├── README.md
├── SPEC.md
├── THEOREM.md                 # Human-readable theorem and hypotheses
│
├── computational/             # Part 1: Naive computational proof
│   ├── experiments/
│   ├── negative_controls/
│   └── reports/
│
├── scro/                      # Part 2: SCRO project proof
│   ├── audit/
│   ├── certificates/
│   └── reports/
│
├── 03_lean4/                  # Part 3: Authoritative formal proof
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── GNSGenerator.lean
│   ├── Audit.lean
│   └── GNSGenerator/
│       ├── Definitions.lean
│       ├── CauchySchwarz.lean
│       ├── NullSpace.lean
│       ├── Quotient.lean
│       ├── DominatedForm.lean
│       ├── Completion.lean
│       ├── RieszOperator.lean
│       ├── FiniteDimensionalGenerator.lean
│       └── InfiniteDimensionalGenerator.lean
│
├── palomar/                   # Part 4: Submission package
│   ├── Challenge.lean
│   ├── Solution.lean
│   ├── comparator.json
│   └── formalization.yaml
│
└── docs/
    ├── proof_correspondence.md
    ├── assumptions_and_limitations.md
    └── submission_checklist.md
```

The exact filenames can change, but the separation should remain.

## **2. The actual mathematical result**

The theorem to formalize is the abstract GNS/operator result, divided into four obligations:

| Section | Mathematical result                                                                                         | Placement                |
| ------- | ----------------------------------------------------------------------------------------------------------- | ------------------------ |
| 3.5-A   | PSD sesquilinear form, null space, quotient inner product and completion                                    | `Definitions.lean`, `CauchySchwarz.lean`, `NullSpace.lean`, `Quotient.lean`, `Completion.lean` |
| 3.5-B   | The dominated positive form descends to the quotient                                                        | `DominatedForm.lean`     |
| 3.5-C   | Riesz representation gives a bounded, self-adjoint positive contraction                                     | `RieszOperator.lean`     |
| 3.5-D   | Under the appropriate injectivity condition, construct \\(H=-\log A\\) and establish the semigroup relation | `FiniteDimensionalGenerator.lean` (3.5-D1), `InfiniteDimensionalGenerator.lean` (3.5-D2 statement `InfDimLogGeneratorStatement`), `InfDimLogGeneratorDraft.lean` (3.5-D2 proof, `THEOREM_PROVED`) |

There is one important mathematical distinction to preserve in the theorem statement:

- If \\(\ker A=\\{0\\}\\), the logarithmic generator is defined on the full completed Hilbert space, with its appropriate dense domain.
- If \\(\ker A\ne\\{0\\}\\), restrict to \\((\ker A)^\perp=\overline{\operatorname{ran}A}\\) for the strictly positive sector.

The finite-dimensional version of 3.5-D should be a separate result, not presented as the infinite-dimensional spectral theorem.

## **3. How the four parts relate**

**Part 1 — Computational**

Diagnostic evidence

Tests finite-dimensional examples, numerical stability, quotient construction, nullspaces and counterexamples.

**Part 2 — SCRO**

Audit and verification evidence

Provides reproducible residuals, invariant checks, certificate records and explicit gate statuses.

**Part 3 — Lean 4**

Authoritative proof

Establishes the mathematical statements in the trusted Lean kernel, with dependencies and axioms audited.

**Part 4 — Palomar**

Publication/submission package

Presents the precise theorem, formal solution, comparator and metadata against a pinned repository commit.

The computational and SCRO sections support the formal work; they do not substitute for it. Palomar should package the Lean theorem, not turn numerical evidence into a proof claim.

## **4. The practical submission on-ramp**

I would follow this sequence:

1. **Freeze the theorem statement.** Write `THEOREM.md` with the exact hypotheses, conclusions, conventions and kernel qualification. Keep the Yang–Mills bridge out of this statement.
2. **Build the Lean proof in stages.** Start with 3.5-A, then B, then C. Prove finite-dimensional D separately before attempting infinite-dimensional spectral calculus.
3. **Run the formal verification gates.** Require successful builds, no `sorry` or unproved placeholders, and inspect `#print axioms` for the final theorem and its dependencies.
4. **Cross-check the evidence.** Computational tests and SCRO audits should correspond to the same mathematical definitions and assumptions as the Lean development.
5. **Prepare the Palomar package.** `Challenge.lean` should contain the exact theorem statement; `Solution.lean` should provide the proof. Pin the exact Git commit and run the current registry preflight checks.
6. **Submit only after the package is reproducible.** The submitted source snapshot must match the verified commit.

## **5. What I would submit first**

I would submit **one theorem: the abstract GNS quotient–contraction–positive-generator result**.

I would not submit 3.5-F/G as part of the same claimed result. Those are the Yang–Mills application bridge and remain dependent on unresolved upstream obligations. The abstract theorem can stand independently.



Clear on-ramp

&#x20;The project has a defensible mathematical target, a natural Lean proof decomposition, an evidence architecture, and a publication package boundary. The remaining work is implementation and verification—not a need to invent a new submission strategy.



My recommended immediate next step is to create the repository skeleton and write the exact formal theorem signature first. That signature becomes the common reference for all four parts.&#x20;