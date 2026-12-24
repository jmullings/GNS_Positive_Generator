# Part IV — Palomar submission package

Independently buildable: contains only Lean sources, metadata, and shell-free
scripts. No Python, no SCRO binaries, no absolute paths, no network access, and
no unpinned dependencies.

Status: `THEOREM_PROVED` for 3.5-A/B/C (8 theorems). The proof lives in
`../03_lean4/GNSGenerator/*.lean` (umbrella `../03_lean4/GNSGenerator.lean`);
3.5-D1 is `FINITE_DIMENSIONAL_PROVEN` in `GNSGenerator/FiniteDimensionalGenerator.lean`;
3.5-D2 and rows 7–9 of `SPEC.md` §9 remain `NOT_ESTABLISHED`.

Files:
- `Challenge.lean` — the 8 theorem statements with `sorry` (statement check).
- `Solution.lean` — proof terms (`*_sol`) delegating to `GNS.*`.
- `formalization.yaml`, `comparator.json` — metadata and comparator config.
- `scripts/check.sh` — `lake build` in `../03_lean4` when `lake` is present.
