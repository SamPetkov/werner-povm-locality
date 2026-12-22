"""Generate 3 publication-ready vector figures directly from exact certificate files.

Sole author: Samuil Petkov.
Uses the Tol colorblind-safe categorical palette, minimalist spines, zero gridlines,
and serif/Computer-Modern typography matching the manuscript.
Runs standalone using only ../verification/data/qsqrt5_122vert_model.json
and ../verification/data/bob_122_632_final.bin.
"""
import json
import math
import os
import struct
from fractions import Fraction

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

# Tol colorblind-safe palette
BLUE    = "#0077BB"
CYAN    = "#33BBEE"
TEAL    = "#009988"
ORANGE  = "#EE7733"
RED     = "#CC3311"
MAGENTA = "#EE3377"
GREY    = "#666666"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman", "Computer Modern Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.3,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
    "legend.fontsize": 7.9,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.linewidth": 0.85,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.abspath(os.path.join(SCRIPT_DIR, "..", "verification", "data"))
FIG_DIR = os.path.join(SCRIPT_DIR, "figures")
os.makedirs(FIG_DIR, exist_ok=True)

SQRT5 = math.sqrt(5.0)


def q5_to_float(pair):
    return float(Fraction(pair[0])) + float(Fraction(pair[1])) * SQRT5


def enumerate_canonical_orbits_from_model(M):
    """Reproduce the exact canonical 7,971 I_h-orbit order from qsqrt5_122vert_model.json.

    Uses the exact Q(sqrt(5)) enumeration in verification/verify_werner_povm.py logic
    so figure data stays 100% faithful to the certificate ordering without extra JSON files.
    """
    import sys
    ver_dir = os.path.abspath(os.path.join(SCRIPT_DIR, "..", "verification"))
    if ver_dir not in sys.path:
        sys.path.insert(0, ver_dir)
    import verify_werner_povm as vp

    I60 = [[[vp.parse_q5(c, 1) for c in row] for row in mat] for mat in M["I60_q5"]]
    Q_verts = [[vp.parse_q5(c, 2) for c in v] for v in M["Q_verts_q5"]]
    Ih = I60 + [[[-g[r][c] for c in range(3)] for r in range(3)] for g in I60]
    vmap = {vp.q5_vkey(v): idx for idx, v in enumerate(Q_verts)}
    G122 = np.zeros((120, 122), dtype=np.int32)
    for gi, g in enumerate(Ih):
        for i, v in enumerate(Q_verts):
            G122[gi, i] = vmap[vp.q5_vkey(vp.q5_mat_vec(g, v))]

    def canon122(tup):
        arr = np.sort(G122[:, tup], axis=1)
        return tuple(int(x) for x in arr[np.lexsort(arr[:, ::-1].T)[0]])

    D_Q_all = 1
    for i in range(122):
        for d in range(3):
            D_Q_all = math.lcm(D_Q_all, Q_verts[i][d].a.denominator, Q_verts[i][d].b.denominator)
    Qa = np.zeros((122, 3), dtype=object)
    Qb = np.zeros((122, 3), dtype=object)
    for i in range(122):
        for d in range(3):
            Qa[i, d] = int((Q_verts[i][d].a * D_Q_all).numerator)
            Qb[i, d] = int((Q_verts[i][d].b * D_Q_all).numerator)

    def zmul(xa, xb, ya, yb):
        return (xa * ya + 5 * xb * yb, xa * yb + xb * ya)

    def z5_cross(ia, ib, ja, jb):
        c0a1, c0b1 = zmul(ia[1], ib[1], ja[2], jb[2])
        c0a2, c0b2 = zmul(ia[2], ib[2], ja[1], jb[1])
        c1a1, c1b1 = zmul(ia[2], ib[2], ja[0], jb[0])
        c1a2, c1b2 = zmul(ia[0], ib[0], ja[2], jb[2])
        c2a1, c2b1 = zmul(ia[0], ib[0], ja[1], jb[1])
        c2a2, c2b2 = zmul(ia[1], ib[1], ja[0], jb[0])
        return (
            np.array([c0a1 - c0a2, c1a1 - c1a2, c2a1 - c2a2], dtype=object),
            np.array([c0b1 - c0b2, c1b1 - c1b2, c2b1 - c2b2], dtype=object),
        )

    def exact_weights_float(tup):
        k = len(tup)
        vs = [Q_verts[i] for i in tup]
        if k == 2:
            cr = vp.q5_cross(vs[0], vs[1])
            if not (cr[0].is_zero() and cr[1].is_zero() and cr[2].is_zero()):
                return None
            comp = next((d for d in range(3) if not vs[0][d].is_zero()), -1)
            if comp < 0 or (vs[0][comp] * vs[1][comp]).is_nonneg():
                return None
            w0, w1 = vs[1][comp].abs_val(), vs[0][comp].abs_val()
            s = w0 + w1
            al = [w0 / s, w1 / s]
        elif k == 3:
            c0, c1, c2 = vp.q5_cross(vs[1], vs[2]), vp.q5_cross(vs[2], vs[0]), vp.q5_cross(vs[0], vs[1])
            comp = next((d for d in range(3) if not c0[d].is_zero()), -1)
            if comp < 0:
                return None
            w0, w1, w2 = c0[comp], c1[comp], c2[comp]
            if not w0.is_pos():
                w0, w1, w2 = -w0, -w1, -w2
            if not (w0.is_pos() and w1.is_pos() and w2.is_pos()):
                return None
            s = w0 + w1 + w2
            al = [w0 / s, w1 / s, w2 / s]
        else:
            d0 = vp.q5_dot(vs[1], vp.q5_cross(vs[2], vs[3]))
            d1 = -vp.q5_dot(vs[0], vp.q5_cross(vs[2], vs[3]))
            d2 = vp.q5_dot(vs[0], vp.q5_cross(vs[1], vs[3]))
            d3 = -vp.q5_dot(vs[0], vp.q5_cross(vs[1], vs[2]))
            if d0.is_zero():
                return None
            if not d0.is_pos():
                d0, d1, d2, d3 = -d0, -d1, -d2, -d3
            if not (d0.is_pos() and d1.is_pos() and d2.is_pos() and d3.is_pos()):
                return None
            s = d0 + d1 + d2 + d3
            al = [d0 / s, d1 / s, d2 / s, d3 / s]
        return [float(x.a) + float(x.b) * SQRT5 for x in al]

    vs_seen, v_reps = set(), []
    for i in range(122):
        c = canon122((i,))
        if c not in vs_seen:
            vs_seen.add(c)
            v_reps.append(i)

    cross_a, cross_b = {}, {}
    for u in range(122):
        for v in range(u + 1, 122):
            cross_a[(u, v)], cross_b[(u, v)] = z5_cross(Qa[u], Qb[u], Qa[v], Qb[v])

    def get_cross(u, v):
        if u < v:
            return cross_a[(u, v)], cross_b[(u, v)]
        return -cross_a[(v, u)], -cross_b[(v, u)]

    orbits = []
    seen = set()

    for i in v_reps:
        for j in range(122):
            if j == i:
                continue
            ca, cb = get_cross(i, j)
            if all(ca[d] == 0 and cb[d] == 0 for d in range(3)):
                c = canon122((i, j))
                if c not in seen:
                    al = exact_weights_float(c)
                    if al is not None:
                        seen.add(c)
                        orbits.append((c, al))

    for i in v_reps:
        for j in range(122):
            if j == i:
                continue
            ca, cb = get_cross(i, j)
            if all(ca[d] == 0 and cb[d] == 0 for d in range(3)):
                continue
            da = Qa @ ca + 5 * (Qb @ cb)
            db = Qa @ cb + Qb @ ca
            for k in np.where((da == 0) & (db == 0))[0]:
                ki = int(k)
                if ki <= j or ki == i:
                    continue
                c = canon122((i, j, ki))
                if c not in seen:
                    al = exact_weights_float(c)
                    if al is not None:
                        seen.add(c)
                        orbits.append((c, al))

    for i in v_reps:
        for j in range(122):
            if j == i:
                continue
            nija, nijb = get_cross(i, j)
            if all(nija[d] == 0 and nijb[d] == 0 for d in range(3)):
                continue
            dij_a = Qa @ nija + 5 * (Qb @ nijb)
            dij_b = Qa @ nijb + Qb @ nija
            for k in range(j + 1, 122):
                if k == i:
                    continue
                sgn_ijk = vp.z5_sign(int(dij_a[k]), int(dij_b[k]))
                if sgn_ijk == 0:
                    continue
                sgn = -sgn_ijk
                njka, njkb = get_cross(j, k)
                nkia, nkib = get_cross(k, i)
                Qra, Qrb = Qa[k + 1:], Qb[k + 1:]
                if len(Qra) == 0:
                    continue
                m2 = vp.q5_vec_gt_zero_obj(dij_a[k + 1:] * sgn, dij_b[k + 1:] * sgn)
                if not np.any(m2):
                    continue
                idx2 = np.where(m2)[0]
                m0 = vp.q5_vec_gt_zero_obj(
                    (Qra[idx2] @ njka + 5 * (Qrb[idx2] @ njkb)) * sgn,
                    (Qra[idx2] @ njkb + Qrb[idx2] @ njka) * sgn,
                )
                if not np.any(m0):
                    continue
                idx0 = idx2[m0]
                m1 = vp.q5_vec_gt_zero_obj(
                    (Qra[idx0] @ nkia + 5 * (Qrb[idx0] @ nkib)) * sgn,
                    (Qra[idx0] @ nkib + Qrb[idx0] @ nkia) * sgn,
                )
                for rel_idx in idx0[m1]:
                    li = int(rel_idx) + k + 1
                    if li == i:
                        continue
                    c = canon122((i, j, k, li))
                    if c not in seen:
                        al = exact_weights_float(c)
                        if al is not None:
                            seen.add(c)
                            orbits.append((c, al))

    assert len(orbits) == 7971, f"Expected 7971 orbits, got {len(orbits)}"
    return orbits


# ---------------------------------------------------------------------------
# Figure 1: Visibility Landscape (Two-Qubit Werner All-POVM Locality)
# ---------------------------------------------------------------------------
def make_fig1():
    fig, ax = plt.subplots(figsize=(7.2, 3.85))
    labels = [
        "Barrett (2002)",
        "Hirsch et al. (2017)",
        "Zhang & Chitambar; Renner (2024)",
        "Chen #780 (self-contained)",
        "Chen #780 (external PVM)",
        "Goel (2026, external PVM)",
        "Titov #2323 (external PVM)",
        "Review #2336 (external PVM)",
        "Huang #4156 (replayed external)",
        "Huang #4156 (cited $K_G(3)$)",
        "This work ($s=1$, self-contained)",
        "This work ($s=31251/31250$, self-contained)",
    ]
    vals = [
        5.0 / 12.0,
        0.455300,
        0.500000,
        0.500200,
        0.501000,
        0.560955,
        0.575192,
        0.575387,
        0.625000,
        0.627000,
        0.631924,
        0.631964,
    ]
    colors = [GREY, GREY, GREY, CYAN, CYAN, BLUE, BLUE, BLUE, ORANGE, ORANGE, TEAL, RED]
    y = np.arange(len(labels))
    bars = ax.barh(y, vals, height=0.64, color=colors, edgecolor="#222222", linewidth=0.55)
    for idx in [4, 5, 6, 7, 8, 9]:
        bars[idx].set_hatch("//")
        bars[idx].set_edgecolor("#333333")

    # Vertical reference lines (clean, non-overlapping annotations)
    ax.axvline(0.628623493, color=ORANGE, linestyle="--", linewidth=1.15, zorder=2)
    ax.text(0.6250, 2.3, "Fixed inputs (Eq. 5)\n$V_Q < 0.628624$", color="#A64B00",
            fontsize=7.2, ha="right", va="center", zorder=5,
            bbox=dict(boxstyle="round,pad=0.22", fc="white", ec=ORANGE, lw=0.75))

    ax.axvline(0.68745, color="#555555", linestyle=":", linewidth=1.1, zorder=2)
    ax.text(0.6852, 5.2, "Target\n$v_0 = 0.68745$", color="#333333",
            fontsize=7.0, ha="right", va="center", zorder=5,
            bbox=dict(boxstyle="round,pad=0.20", fc="white", ec="#888888", lw=0.7))

    ax.axvspan(0.691938, 0.692356, color=MAGENTA, alpha=0.22, zorder=1)
    ax.axvline(0.692356, color=MAGENTA, linestyle="-.", linewidth=1.05, zorder=2)
    ax.text(0.6960, 8.6, "$1/K_G(3)$\n$\\approx 0.692$", color="#991155",
            fontsize=7.4, ha="left", va="center", zorder=5)

    for yi, v in zip(y, vals):
        fw = "bold" if yi >= 10 else "normal"
        txt = f"{v:.6f}" if yi >= 10 else (f"{v:.4f}" if yi >= 1 else "5/12 (0.4167)")
        dx = 0.0028 if yi != 9 else 0.0040
        ax.text(v + dx, yi, txt, va="center", ha="left", fontsize=7.6, fontweight=fw, color="#111111", zorder=5)

    ax.set_yticks(y)
    ax.set_yticklabels(labels)
    ax.set_xlim(0.38, 0.742)
    ax.set_ylim(-0.7, len(labels) - 0.15)
    ax.set_xlabel(r"Certified two-sided all-POVM Bell-locality lower bound $v_{\mathrm{POVM}}$")
    ax.set_title("Two-Qubit Werner State All-POVM Locality Thresholds", pad=22)

    leg_handles = [
        Patch(facecolor=RED, edgecolor="#222222", label="Self-contained (no external certs)"),
        Patch(facecolor=ORANGE, edgecolor="#333333", hatch="//", label="Imports external PVM/moment certs"),
    ]
    ax.legend(handles=leg_handles, loc="lower center", bbox_to_anchor=(0.46, 1.005),
              ncol=2, frameon=False, fontsize=7.5, columnspacing=1.1)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig1_visibility_landscape.pdf"), bbox_inches="tight")
    plt.close(fig)
    print("Wrote fig1_visibility_landscape.pdf")


# ---------------------------------------------------------------------------
# Figure 2: Q_122 Polytope Geometry + Extreme-Point Orbit Distribution
# ---------------------------------------------------------------------------
def make_fig2(M, orbits):
    Q = np.array([[q5_to_float(c) for c in v] for v in M["Q_verts_q5"]])
    faces = M["faces"]

    cls = np.zeros(122, dtype=int)
    for i in range(122):
        idx = i if i < 61 else i - 61
        if idx < 6:
            cls[i] = 0
        elif idx < 16:
            cls[i] = 1
        elif idx < 31:
            cls[i] = 2
        else:
            cls[i] = 3

    az, el = math.radians(24), math.radians(18)
    Rz = np.array([[math.cos(az), -math.sin(az), 0], [math.sin(az), math.cos(az), 0], [0, 0, 1]])
    Rx = np.array([[1, 0, 0], [0, math.cos(el), -math.sin(el)], [0, math.sin(el), math.cos(el)]])
    Qr = Q @ (Rx @ Rz).T

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.4, 3.55), gridspec_kw={"width_ratios": [1.05, 1.15]})

    th = np.linspace(0, 2 * math.pi, 240)
    ax1.plot(np.cos(th), np.sin(th), color="#888888", linestyle="--", linewidth=0.8, zorder=1,
             label=r"$B^3$ boundary ($r=1$)")

    front_edges, back_edges = set(), set()
    for i0, i1, i2 in faces:
        p0, p1, p2 = Qr[i0], Qr[i1], Qr[i2]
        nrm = np.cross(p1 - p0, p2 - p0)
        es = [(min(i0, i1), max(i0, i1)), (min(i1, i2), max(i1, i2)), (min(i2, i0), max(i2, i0))]
        if nrm[2] >= 0:
            front_edges.update(es)
        else:
            back_edges.update(es)
    for u, v in back_edges - front_edges:
        ax1.plot([Qr[u, 0], Qr[v, 0]], [Qr[u, 1], Qr[v, 1]], color="#E0E0E0", linewidth=0.35, zorder=1)
    for u, v in front_edges:
        ax1.plot([Qr[u, 0], Qr[v, 0]], [Qr[u, 1], Qr[v, 1]], color="#444444", linewidth=0.55, alpha=0.85, zorder=2)

    cls_meta = [
        (0, RED,    "o", 34, "5-fold (12)"),
        (1, ORANGE, "s", 24, "3-fold (20)"),
        (2, BLUE,   "^", 24, "2-fold (30)"),
        (3, TEAL,   "D", 16, "Mirror (60)"),
    ]
    front_mask = Qr[:, 2] >= -0.05
    for cid, col, mk, sz, lab in cls_meta:
        m = (cls == cid) & front_mask
        ax1.scatter(Qr[m, 0], Qr[m, 1], c=col, marker=mk, s=sz, edgecolors="#111111",
                    linewidths=0.4, zorder=4, label=lab)

    ax1.set_aspect("equal")
    ax1.set_xlim(-1.20, 1.20)
    ax1.set_ylim(-1.22, 1.26)
    ax1.axis("off")
    ax1.set_title(r"(a) Exact $\mathbb{Q}(\sqrt{5})$ polytope $Q_{122}$ ($F=240=2V-4$)", pad=8)
    ax1.legend(loc="upper center", bbox_to_anchor=(0.5, 0.01), ncol=2, frameon=False,
               fontsize=7.6, handletextpad=0.3, columnspacing=0.8)
    ax1.text(0.0, 1.12, r"$s = 31251/31250 = 1.000032$ ($s B^3 \subset \mathrm{int}\,Q_{122}$)",
             ha="center", va="bottom", fontsize=7.6, color="#222222")

    min_als = np.array([min(al) for _, al in orbits])
    bins = np.linspace(0.0, 0.28, 36)
    ax2.hist(min_als, bins=bins, color=BLUE, alpha=0.84, edgecolor="#111111", linewidth=0.4)
    ax2.axvline(np.min(min_als), color=RED, linestyle="--", linewidth=1.1)
    ax2.set_ylim(0, 565)
    ax2.text(np.min(min_als) + 0.006, 530, f"min $\\alpha_i = {np.min(min_als):.4f}$",
             color=RED, fontsize=7.6, va="top")

    box_txt = (
        "Exact $\\mathbb{Z}[\\sqrt{5}]$ enumeration:\n"
        "$k=2$: 61 pts (4 orbits)\n"
        "$k=3$: 2,240 pts (41 orbits)\n"
        "$k=4$: 920,270 pts (7,926 orbits)\n"
        "Total: 922,571 pts (7,971 orbits)"
    )
    ax2.text(0.98, 0.97, box_txt, transform=ax2.transAxes, ha="right", va="top", fontsize=7.4,
             bbox=dict(boxstyle="round,pad=0.32", fc="white", ec="#BBBBBB", lw=0.75))

    ax2.set_xlabel(r"Smallest outcome weight $\min_i \alpha_i$ per representative")
    ax2.set_ylabel("Number of $I_h$-orbits")
    ax2.set_title(r"(b) All 7,971 extreme $I_h$-orbits of $\mathcal{P}_{Q_{122}}$", pad=6)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig2_q122_polytope_orbits.pdf"), bbox_inches="tight")
    plt.close(fig)
    print("Wrote fig2_q122_polytope_orbits.pdf")


# ---------------------------------------------------------------------------
# Figure 3: Bob Rotation-Invariant Norm Distributions + Absorption Budget
# ---------------------------------------------------------------------------
def make_fig3(M, orbits):
    Q = np.array([[q5_to_float(c) for c in v] for v in M["Q_verts_q5"]])
    X = Q[:61]

    vA, rEff, vTot = 0.6672, 0.47095, 0.632
    with open(os.path.join(DATA_DIR, "bob_122_632_final.bin"), "rb") as f:
        n_o, D_b, DB = struct.unpack("<3q", f.read(24))
        max_gam_list, max_c_list, max_hq_list = [], [], []
        for o in range(n_o):
            (k,) = struct.unpack("<q", f.read(8))
            vals = np.array(struct.unpack(f"<{(k-1)*D_b}q", f.read(8 * (k - 1) * D_b)), dtype=np.float64) / float(DB)
            X_mat = vals.reshape(k - 1, 66)
            X_all = np.vstack([X_mat, -np.sum(X_mat, axis=0, keepdims=True)])
            tup, als = orbits[o]
            og = oc = oh = 0.0
            for j in range(k):
                aj = als[j]
                qj, gj = X_all[j, :5], X_all[j, 5:]
                og = max(og, float(np.max(np.abs(gj))) / aj)
                cj = (vTot * aj * Q[tup[j]] - vA * (gj @ X)) / rEff
                oc = max(oc, float(np.linalg.norm(cj)) / aj)
                hq2 = qj[0] ** 2 + qj[1] ** 2 + (qj[0] + qj[1]) ** 2 + 0.5 * (qj[2] ** 2 + qj[3] ** 2 + qj[4] ** 2)
                oh = max(oh, math.sqrt(hq2) / aj)
            max_gam_list.append(og)
            max_c_list.append(oc)
            max_hq_list.append(oh)

    max_gam_arr = np.sort(max_gam_list)
    max_c_arr = np.sort(max_c_list)
    max_hq_arr = np.sort(max_hq_list)
    ecdf = np.linspace(0.0, 1.0, len(max_gam_arr))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.4, 3.4), gridspec_kw={"width_ratios": [1.15, 1.05]})

    ax1.plot(max_gam_arr, ecdf, color=BLUE, linewidth=1.65, label=r"$\max_m |\gamma_{jm}|/\beta_j$ (cap $1.0$)")
    ax1.axvline(1.0, color=BLUE, linestyle="--", linewidth=1.0, alpha=0.85)

    ax1.plot(max_c_arr, ecdf, color=TEAL, linewidth=1.65, label=r"$\|c_j\|_2/\beta_j$ (cap $1.7$)")
    ax1.axvline(1.7, color=TEAL, linestyle="--", linewidth=1.0, alpha=0.85)

    ax1.plot(max_hq_arr, ecdf, color=RED, linewidth=1.65, label=r"$\|H(Q_j)\|_F/\beta_j$ (cap $1.9$)")
    ax1.axvline(1.9, color=RED, linestyle="--", linewidth=1.0, alpha=0.85)

    ax1.annotate(f"max = {max_gam_arr[-1]:.4f}", xy=(max_gam_arr[-1], 1.0), xytext=(0.27, 0.99),
                 fontsize=7.2, color=BLUE, va="center",
                 arrowprops=dict(arrowstyle="->", color=BLUE, lw=0.75))
    ax1.annotate(f"max = {max_c_arr[-1]:.4f}", xy=(max_c_arr[-1], 1.0), xytext=(1.08, 0.72),
                 fontsize=7.2, color=TEAL,
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.75))
    ax1.annotate(f"max = {max_hq_arr[-1]:.4f}", xy=(max_hq_arr[-1], 1.0), xytext=(1.32, 0.48),
                 fontsize=7.2, color=RED,
                 arrowprops=dict(arrowstyle="->", color=RED, lw=0.75))

    ax1.set_xlim(0.25, 2.02)
    ax1.set_ylim(0.0, 1.06)
    ax1.set_xlabel("Per-orbit worst-case rotation-invariant Bob norm")
    ax1.set_ylabel("Empirical CDF across 7,971 orbits")
    ax1.set_title("(a) Certified Bob rotation-invariant norm headroom", pad=6)
    ax1.legend(loc="lower right", frameon=True, facecolor="white", edgecolor="none",
               framealpha=0.96, fontsize=7.4)

    e = 1.209e-6
    blocks = [
        ("Mean (1)",        1.0 * e * 1e5,            GREY),
        ("Quad. diag (2)",  2 * 4 * 1.6 * e * 1e5,    ORANGE),
        ("Quad. off (3)",   3 * 2 * 2.7 * e * 1e5,    RED),
        ("Sign axes (61)",  61 * 1.0 * e * 1e5,       BLUE),
        ("Dipole (3)",      3 * 1.75 * 1.7 * e * 1e5, TEAL),
    ]
    b_labels = [b[0] for b in blocks]
    b_vals = [b[1] for b in blocks]
    b_cols = [b[2] for b in blocks]
    yb = np.arange(len(blocks))
    ax2.barh(yb, b_vals, height=0.58, color=b_cols, edgecolor="#222222", linewidth=0.55)
    for yi, v in zip(yb, b_vals):
        pct = 100.0 * v / sum(b_vals)
        ax2.text(v + 0.18, yi, f"{v:.3f} ({pct:.1f}%)", va="center", ha="left", fontsize=7.5)

    ax2.set_yticks(yb)
    ax2.set_yticklabels(b_labels)
    ax2.set_xlim(0, 14.8)
    ax2.set_xlabel(r"Contribution to $\Sigma_{\mathrm{safe}}$ ($\times 10^{-5}$)")
    ax2.set_title(r"(b) $\Sigma_{\mathrm{safe}} = 12.0809 \times 10^{-5}$ budget", pad=6)
    ax2.text(0.98, 0.05,
             "Inradius boost $s^2 - 1 = +6.400 \\times 10^{-5}$\n"
             "Net $v_{\\mathrm{cert}} = 0.631964101\\ldots$\n"
             "$> 157991/250000 > 631/1000$",
             transform=ax2.transAxes, ha="right", va="bottom", fontsize=7.1,
             bbox=dict(boxstyle="round,pad=0.28", fc="white", ec="#BBBBBB", lw=0.75))

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig3_absorption_and_bob_norms.pdf"))
    plt.close(fig)
    print(f"Wrote fig3_absorption_and_bob_norms.pdf (max_gam={max_gam_arr[-1]:.6f}, max_c={max_c_arr[-1]:.6f}, max_hq={max_hq_arr[-1]:.6f})")


if __name__ == "__main__":
    make_fig1()
    with open(os.path.join(DATA_DIR, "qsqrt5_122vert_model.json"), "r", encoding="utf-8") as f:
        model = json.load(f)
    orbits = enumerate_canonical_orbits_from_model(model)
    make_fig2(model, orbits)
    make_fig3(model, orbits)
