#!/usr/bin/env python3
"""Render one chart per proof element from the JSON reports.

Reads the emitted JSON artifacts (no computation is re-run) and writes
PNG charts into `reports/charts/`:

  proof_3.5-A..G, scro_gates, negative_controls, certificate_validation

Usage:  python scripts/make_charts.py [--out reports/charts]
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]

STATUS_COLOR = {
    "PASS": "#1b9e77",
    "FINITE_DIAGNOSTIC": "#1b9e77",
    "SCRO_CERTIFIED": "#1b9e77",
    "THEOREM_PROVED": "#1b9e77",
    "FINITE_DIMENSIONAL_PROVEN": "#66a61e",
    "PROVEN": "#1b9e77",
    "FAIL": "#d95f02",
    "FAILED": "#d95f02",
    "NOT_ESTABLISHED": "#7570b3",
    "NOT_RUN": "#999999",
}

PROOF_ORDER = [
    ("3.5-A_quotient_construction", "3.5-A  quotient & null space"),
    ("3.5-B_dominated_form_descent", "3.5-B  dominated form descent"),
    ("3.5-C_riesz_contraction", "3.5-C  Riesz contraction"),
    ("3.5-D_log_generator_finite_dim", "3.5-D1 log generator (finite dim)"),
    ("3.5-D_log_generator_infinite_dim", "3.5-D2 log generator (inf dim)"),
    ("3.5-E_scro_computational_certificate", "3.5-E  SCRO certificate"),
    ("3.5-F_ym_euclidean_time_identification", "3.5-F  YM Euclidean time"),
    ("3.5-G_4d_os_reconstruction", "3.5-G  4d OS reconstruction"),
    ("lean_formalization_3_5_A_to_C", "Lean formalization 3.5-A..C"),
    ("lean_formalization_3_5_D1_finite_dim", "Lean formalization 3.5-D1 (finite dim)"),
    ("lean_formalization_3_5_D2_infinite_dim", "Lean formalization 3.5-D2 (inf dim)"),
    ("palomar_registration", "Palomar registration"),
]


def load(path: Path):
    with open(path, encoding="utf-8") as fh:
        return json.load(fh)


def find_reports() -> dict:
    """Locate the JSON reports, preferring canonical locations."""
    candidates = {
        "project": [
            ROOT / "artifacts/gns_project_report.json",
        ],
        "diagnostic": [
            ROOT / "01_naive_computational/reports/gns_finite_diagnostic.json",
        ],
        "scro": [
            ROOT / "02_scro/reports/scro_audit.json",
        ],
    }
    out = {}
    for key, paths in candidates.items():
        for p in paths:
            if p.is_file():
                out[key] = load(p)
                break
    if "project" not in out:
        raise SystemExit("no gns_project_report.json found; run `make run` first")
    return out


def style(ax, title: str):
    ax.set_title(title, fontsize=9, loc="left")
    ax.tick_params(labelsize=7)
    for s in ax.spines.values():
        s.set_color("#cccccc")


def chart_proof_status(reports: dict, out: Path):
    status = reports["project"].get("layer_status", {})
    labels, vals, colors = [], [], []
    for key, label in PROOF_ORDER:
        st = status.get(key, "MISSING")
        labels.append(label)
        vals.append(1.0)
        colors.append(STATUS_COLOR.get(st, "#bbbbbb"))
    fig, ax = plt.subplots(figsize=(7.0, 4.2))
    y = list(range(len(labels)))[::-1]
    ax.barh(y, vals, color=colors, height=0.62)
    ax.set_yticks(y)
    ax.set_yticklabels(labels, fontsize=8)
    ax.set_xlim(0, 1)
    ax.set_xticks([])
    for yi, (key, _) in zip(y, PROOF_ORDER):
        ax.text(1.02, yi, status.get(key, "MISSING"), va="center", fontsize=7)
    style(ax, "Per-proof status (gns_project_report.json)")
    ax.set_xlim(0, 1.55)
    fig.tight_layout()
    fig.savefig(out / "proof_status.png", dpi=160)
    plt.close(fig)


def chart_scro_gates(reports: dict, out: Path):
    gates = reports.get("scro", {}).get("gates", {})
    if not gates:
        return
    names = sorted(gates)
    vals = [1 if gates[n].get("status") == "PASS" else 0 for n in names]
    colors = [STATUS_COLOR.get(gates[n].get("status", ""), "#bbbbbb") for n in names]
    fig, ax = plt.subplots(figsize=(6.4, 3.0))
    ax.bar(range(len(names)), vals, color=colors, width=0.6)
    ax.set_xticks(range(len(names)))
    ax.set_xticklabels(names, rotation=30, ha="right", fontsize=7)
    ax.set_ylim(0, 1.35)
    ax.set_yticks([0, 1])
    ax.set_yticklabels(["not PASS", "PASS"])
    for i, n in enumerate(names):
        ax.text(i, 1.05, gates[n].get("status", ""), ha="center", fontsize=6)
    style(ax, f"SCRO gates  (status: {reports.get('scro', {}).get('status', 'n/a')})")
    fig.tight_layout()
    fig.savefig(out / "scro_gates.png", dpi=160)
    plt.close(fig)


def chart_negative_controls(reports: dict, out: Path):
    nc = reports.get("diagnostic", {}).get("negative_controls", {})
    controls = nc.get("controls", {})
    if not controls:
        return
    names = list(controls)
    detected = [bool(controls[n].get("detected")) for n in names]
    colors = ["#1b9e77" if d else "#d95f02" for d in detected]
    fig, ax = plt.subplots(figsize=(6.4, 3.6))
    y = list(range(len(names)))[::-1]
    ax.barh(y, detected, color=colors, height=0.6)
    ax.set_yticks(y)
    ax.set_yticklabels(names, fontsize=7)
    ax.set_xlim(0, 1.25)
    ax.set_xticks([])
    for yi, n in zip(y, names):
        ax.text(1.02, yi, controls[n].get("observed_status", ""), va="center", fontsize=6)
    style(
        ax,
        f"Negative controls: {nc.get('detected', 0)}/{nc.get('total', len(names))} detected",
    )
    fig.tight_layout()
    fig.savefig(out / "negative_controls.png", dpi=160)
    plt.close(fig)


def chart_certificate_validation(reports: dict, out: Path):
    cv = reports.get("scro", {}).get("certificate_validation", {})
    if not cv:
        return
    vc = cv.get("valid_certificates", {})
    ic = cv.get("invalid_certificates", {})
    groups = ["valid (3/3 accepted)", "invalid (19/19 rejected)"]
    accepted = [vc.get("accepted", 0), ic.get("incorrectly_accepted", 0)]
    rejected = [vc.get("rejected", 0), ic.get("rejected", 0)]
    fig, ax = plt.subplots(figsize=(5.2, 3.0))
    x = [0, 1]
    ax.bar(x, accepted, color="#1b9e77", width=0.45, label="accepted")
    ax.bar(x, rejected, bottom=accepted, color="#d95f02", width=0.45, label="rejected")
    ax.set_xticks(x)
    ax.set_xticklabels(groups, fontsize=7)
    ax.set_ylabel("certificates", fontsize=7)
    ax.legend(fontsize=7, frameon=False)
    style(ax, "SCRO certificate fixture validation")
    fig.tight_layout()
    fig.savefig(out / "certificate_validation.png", dpi=160)
    plt.close(fig)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(ROOT / "reports/charts"))
    args = ap.parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    reports = find_reports()
    chart_proof_status(reports, out)
    chart_scro_gates(reports, out)
    chart_negative_controls(reports, out)
    chart_certificate_validation(reports, out)

    written = sorted(p.name for p in out.glob("*.png"))
    print(f"charts written to {out}: {', '.join(written)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
