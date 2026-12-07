#!/usr/bin/env python3
"""Generate 3 publication-quality 300-DPI figures from certificates/*.json."""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
CERTS = REPO_ROOT / "certificates"
FIGS = REPO_ROOT / "figures"


def load_cert(name: str) -> dict:
    with open(CERTS / name, "r", encoding="utf-8") as fh:
        return json.load(fh)


def setup_style() -> None:
    plt.rcParams.update(
        {
            "font.size": 10,
            "axes.titlesize": 11,
            "axes.labelsize": 10,
            "xtick.labelsize": 9,
            "ytick.labelsize": 9,
            "legend.fontsize": 8.4,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "figure.dpi": 300,
        }
    )


def make_fig1() -> None:
    c01 = load_cert("C01_vdw_exact_bounds_table.json")
    c04 = load_cert("C04_palindrome_symmetry_phase_transition.json")
    c08 = load_cert("C08_ap3_density_spectrum.json")

    pal_set = set(c04["palindromic_k_values"])
    ks = [r["k"] for r in c01["records"]]
    ws = [r["W_3_k"] for r in c01["records"]]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.4))

    ax1.plot(ks, ws, color="#1f4e78", linewidth=1.8, zorder=2, label="Exact W(3, k)")
    pal_ks = [k for k in ks if k in pal_set]
    pal_ws = [w for k, w in zip(ks, ws) if k in pal_set]
    non_ks = [k for k in ks if k not in pal_set]
    non_ws = [w for k, w in zip(ks, ws) if k not in pal_set]
    ax1.scatter(pal_ks, pal_ws, color="#27ae60", s=58, zorder=4, label="Palindromic extremal W(3,k)-1 exists")
    ax1.scatter(non_ks, non_ws, color="#c0392b", s=46, marker="s", zorder=4, label="Strict palindrome impossible")
    ax1.annotate("W(3,19) = 349\n(Green14)", xy=(19, 349), xytext=(14.2, 330), fontsize=8.5, color="#7f1d1d",
                 arrowprops={"arrowstyle": "->", "color": "#7f1d1d", "lw": 0.9})
    ax1.set_xticks(ks)
    ax1.set_title("A. Exact W(3, k) Curve & Palindromic Symmetry Phase")
    ax1.set_xlabel("Blue progression length k")
    ax1.set_ylabel("W(3, k)")
    ax1.legend(loc="upper left", frameon=False)
    ax1.grid(alpha=0.25, linewidth=0.5)

    recs08 = c08["records"]
    ks8 = [r["k"] for r in recs08]
    dens8 = [r["red_density_num"] / r["red_density_den"] for r in recs08]
    ax2.plot(ks8, dens8, "o-", color="#2471a3", linewidth=1.6, markersize=5, label="Verified witness Red density |R|/n")
    for k_lbl, val in zip(ks8, dens8):
        if k_lbl in (3, 9, 12, 17, 18):
            ax2.annotate(f"k={k_lbl}", xy=(k_lbl, val), xytext=(k_lbl - 0.5, val + 0.018), fontsize=7.8, color="#154360")
    ax2.set_xticks(ks8)
    ax2.set_ylim(0.10, 0.56)
    ax2.set_title("B. 3-AP-Free Red Density Profile Across Witnesses")
    ax2.set_xlabel("Blue progression length k")
    ax2.set_ylabel("Red fraction |R| / n")
    ax2.legend(loc="upper right", frameon=False)
    ax2.grid(alpha=0.25, linewidth=0.5)

    fig.tight_layout(pad=1.6)
    fig.savefig(FIGS / "fig1_vdw_bounds_and_palindrome_transition.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    c05 = load_cert("C05_green14_period19_masks_unsat.json")
    recs = c05["records"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.5))

    grid = np.zeros((len(recs), 19))
    for i, rec in enumerate(recs):
        for r in range(19):
            if r in rec["allowed_residues_mod_19"]:
                grid[i, r] = 2.0 if r in (1, 2, 3, 4, 5) else 1.0
            elif r == 6:
                grid[i, r] = -1.0

    from matplotlib.colors import ListedColormap
    cmap = ListedColormap(["#f5b7b1", "#ecf0f1", "#2471a3", "#27ae60"])
    ax1.imshow(grid, cmap=cmap, aspect="auto", vmin=-1.5, vmax=2.5)
    ax1.set_xticks(list(range(19)))
    ax1.set_yticks(list(range(len(recs))))
    ax1.set_yticklabels([f"{r['mask']}\n({'R3.H4' if r['mask']==52286 else 'R3.H3'})" for r in recs], fontsize=8.5)
    ax1.set_xlabel("Residue r mod 19")
    ax1.set_title("A. Green14 Period-19 Masks (Green={1..5}, Blue=Extra, Pink=r=6)")
    for i, rec in enumerate(recs):
        for r in range(19):
            ch = "1" if r in rec["allowed_residues_mod_19"] else ("*" if r == 6 else "0")
            col = "white" if ch == "1" else "#555555"
            ax1.text(r, i, ch, ha="center", va="center", fontsize=7.8, color=col, fontweight="bold")

    labels = [str(r["mask"]) for r in recs]
    drats = [r["drat_proof_lines"] for r in recs]
    log_drats = [math.log10(x) for x in drats]
    colors = ["#c0392b" if r["mask"] == 52286 else "#1f4e78" for r in recs]
    bars = ax2.bar(range(len(recs)), log_drats, color=colors, width=0.58)
    ax2.set_xticks(range(len(recs)))
    ax2.set_xticklabels([f"{l}\n({r['popcount']}b)" for l, r in zip(labels, recs)], fontsize=8.5)
    ax2.set_ylim(0, max(log_drats) + 1.0)
    ax2.set_title("B. CaDiCaL DRAT Proof Size per Mask (UNSAT)")
    ax2.set_ylabel("log10(DRAT proof lines)")
    for bar, val in zip(bars, drats):
        ax2.text(bar.get_x() + bar.get_width() / 2.0, bar.get_height() + 0.12, f"{val:,}", ha="center", va="bottom", fontsize=7.8)
    ax2.grid(axis="y", alpha=0.25, linewidth=0.5)

    fig.tight_layout(pad=1.6)
    fig.savefig(FIGS / "fig2_period19_masks_and_mod19_orbits.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    c02 = load_cert("C02_verified_lower_witnesses.json")
    c10 = load_cert("C10_cnf_clause_spectrum.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.5))

    sel_ks = [6, 9, 12, 15, 17, 18]
    sel_recs = [r for r in c02["records"] if r["k"] in sel_ks]
    max_n = max(r["n"] for r in sel_recs)
    mat = np.full((len(sel_recs), max_n), np.nan)
    for row_idx, rec in enumerate(sel_recs):
        for col_idx, ch in enumerate(rec["bitstring"]):
            mat[row_idx, col_idx] = 1.0 if ch == "1" else 0.0

    from matplotlib.colors import ListedColormap
    cmap = ListedColormap(["#c0392b", "#d6eaf8"])
    cmap.set_bad(color="white")
    ax1.imshow(mat, cmap=cmap, aspect="auto", interpolation="nearest")
    ax1.set_yticks(range(len(sel_recs)))
    ax1.set_yticklabels([f"k={r['k']} (n={r['n']}{' P' if r['is_strict_palindrome'] else ''})" for r in sel_recs], fontsize=8.5)
    ax1.set_xlabel("Position i in [0, n-1] (Red=3-AP-free, LightBlue=k-AP-free)")
    ax1.set_title("A. Verified Extremal Witness Carpet Plot (P = Palindromic)")

    ks10 = [r["k"] for r in c10["records"]]
    c3 = [r["clauses_3ap"] for r in c10["records"]]
    ck = [r["clauses_kap"] for r in c10["records"]]
    ax2.plot(ks10, c3, "o-", color="#c0392b", linewidth=1.6, label="3-AP Red clauses")
    ax2.plot(ks10, ck, "s--", color="#2471a3", linewidth=1.6, label="k-AP Blue clauses")
    ax2.set_xticks(ks10)
    ax2.set_title("B. Exact Clause Spectrum at Extremal W(3, k)")
    ax2.set_xlabel("Progression length k")
    ax2.set_ylabel("Clause count")
    ax2.legend(loc="upper left", frameon=False)
    ax2.grid(alpha=0.25, linewidth=0.5)

    fig.tight_layout(pad=1.6)
    fig.savefig(FIGS / "fig3_witness_barcode_and_cnf_spectrum.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    FIGS.mkdir(parents=True, exist_ok=True)
    setup_style()
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures cleanly.")


if __name__ == "__main__":
    main()
