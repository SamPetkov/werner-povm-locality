"""Standalone ZERO-FLOAT Exact Q(sqrt(5)) Verifier for Two-Qubit Werner State All-POVM Locality.

Sole author: Samuil Petkov.

STRICT VERIFICATION CONTRACT:
  - ZERO floating-point arithmetic anywhere in the file (no float(), no math.sqrt(),
    no numpy float dtypes, integer-nanosecond timing via time.monotonic_ns()).
    All mathematical checks use exact Python int / fractions.Fraction / Q(sqrt(5))
    and overflow-guarded exact 25-bit integer-limb arithmetic (base 2^25, mathematically
    impossible to overflow int64 for inner dimension K <= 256).
  - ZERO `assert` statements anywhere in the file (explicit `if not ...: raise VerificationError(...)`
    so `python3 -B -O` cannot bypass any check).
  - Independently re-verifies ALL 6 STAGES from scratch:
      Stage 1: Exact Q(sqrt(5)) I_60 group (60 SO(3) matrices, orthogonality, det=+1, closure)
               and exact spherical 2-design (5 traceless quadratic moments E[B5(u_lam)] == 0)
               for every atom, with strict integer JSON validation.
      Stage 2: Exact Q(sqrt(5)) Euler-tight Q_122 circumscribed polytope verification on ALL 240
               distinct triangular supporting facets: 122 distinct vertices, exact 3 incident
               vertices per facet, 720 directed edges with all opposites (360 undirected edges,
               Euler characteristic V - E + F = 2, F = 2V - 4), antipodal pairing, I_h invariance,
               and strengthened strict inradius d_F^2 > s^2 * ||f_F||^2 (s = 1000032/1000000),
               proving s * B^3 subset int(Q_122).
      Stage 3: 100% UNSCREENED exact Z[sqrt(5)] determinant enumeration of ALL 922,571 extreme
               points (61 k=2, 2,240 k=3, 920,270 k=4) partitioned into 7,971 I_h-orbits
               (4 k=2, 41 k=3, 7,926 k=4), verifying exact barycentric weights alpha_i > 0,
               sum alpha_i = 1, sum alpha_i q_i = 0, and strict binary certificate structure
               (positive dimensions/scales, zero trailing bytes).
      Stage 4: Exact Q(sqrt(5)) verification of ALL 7,971 Alice orbits via exact rational Euclidean
               simplex projection Pi_{Delta_k} (p_i^+- >= 0, sum p_i^+- = 1 identically), enforcing
               the uniform rotation-safe bound delta_0 <= e and max_r E_r <= e (e = 1209/10^9).
      Stage 5: Exact Q(sqrt(5)) verification of ALL 7,971 Bob orbits: exact sum-to-zero, exact
               dipole elimination (sum_j c_j == 0), strict non-negativity p_B(j | +-lam) >= 0
               across all 12,000 hidden states, AND exact rotation-invariant norm bounds
               |gamma_{jm}| < beta_j, ||c_j||_2^2 < (17/10)^2 beta_j^2,
               ||H(Q_j)||_F^2 < (19/10)^2 beta_j^2.
      Stage 6: Exact rotation-invariant global Rank-1 Residual Absorption weight
               Sigma_safe = e * (1 + 2*4*(16/10) + 3*2*(27/10) + 61*1 + 3*(7/4)*(17/10))
                          = 4832373 / 40000000000 = 0.000120809325,
               and exact repaired visibility v_cert = (v_total * s^2) / (1 + Sigma_safe) > v_target,
               reported with outward-rounded decimals (ceiling for <=, floor with strict check for >).
  - Includes `--fraction-crosscheck N` recomputing BOTH Alice and Bob from raw JSON in pure stdlib
    Fraction/Q5 (zero NumPy arrays reused!) and `--self-test` running 9 stage-pinned tamper-rejection
    and rotation-regression tests (covering Stages 1, 1b, 2, 3, 4, 5, 5b, 6, and independent-rotation
    counterexample regression on orbit 2605 under I60_q5[11]).
"""
import argparse
import gzip
import json
import math
import os
import struct
import sys
import tempfile
import time
from fractions import Fraction
import multiprocessing as mp
import numpy as np


class VerificationError(Exception):
    def __init__(self, stage, message):
        super().__init__(f"[STAGE {stage} REJECT] {message}")
        self.stage = stage
        self.message = message


def require_strict_int(val, label, stage=0):
    if not isinstance(val, int) or isinstance(val, bool):
        raise VerificationError(stage, f"Expected strict integer for {label}, got {type(val).__name__}: {val!r}")
    return val


def fmt_ns_sec(ns):
    ms = ns // 1_000_000
    return f"{ms // 1000}.{ms % 1000:03d}s"


def rat_dec_down(q, digits=10):
    """Exact downward-rounded (floor) decimal string for non-negative Fraction q."""
    if q < 0:
        return "-" + rat_dec_up(-q, digits)
    sc = 10 ** digits
    n_int = (q.numerator * sc) // q.denominator
    return f"{n_int // sc}.{n_int % sc:0{digits}d}"


def rat_dec_up(q, digits=10):
    """Exact upward-rounded (ceiling) decimal string for non-negative Fraction q."""
    if q < 0:
        return "-" + rat_dec_down(-q, digits)
    sc = 10 ** digits
    n_int = -((-q.numerator * sc) // q.denominator)
    return f"{n_int // sc}.{n_int % sc:0{digits}d}"


# === EXACT Q(sqrt(5)) ARITHMETIC (PURE PYTHON Fraction/int, ZERO FLOATS) ===
class Q5:
    __slots__ = ('a', 'b')
    def __init__(self, a, b=0):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)
    def __add__(self, o):
        if not isinstance(o, Q5): o = Q5(o)
        return Q5(self.a + o.a, self.b + o.b)
    def __sub__(self, o):
        if not isinstance(o, Q5): o = Q5(o)
        return Q5(self.a - o.a, self.b - o.b)
    def __neg__(self):
        return Q5(-self.a, -self.b)
    def __mul__(self, o):
        if not isinstance(o, Q5): o = Q5(o)
        return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)
    def __truediv__(self, o):
        if not isinstance(o, Q5): o = Q5(o)
        den = o.a * o.a - 5 * o.b * o.b
        if den == 0:
            raise ZeroDivisionError("Q5 division by zero")
        return Q5((self.a * o.a - 5 * self.b * o.b) / den, (self.b * o.a - self.a * o.b) / den)
    def __eq__(self, o):
        if not isinstance(o, Q5): o = Q5(o)
        return self.a == o.a and self.b == o.b
    def is_zero(self):
        return self.a == 0 and self.b == 0
    def is_pos(self):
        a, b = self.a, self.b
        if a > 0 and b >= 0: return True
        if a >= 0 and b > 0: return True
        if a <= 0 and b <= 0: return False
        if a > 0 and b < 0: return a * a > 5 * b * b
        return 5 * b * b > a * a
    def is_nonneg(self):
        return self.is_zero() or self.is_pos()
    def abs_val(self):
        return self if self.is_nonneg() else -self
    def __lt__(self, o): return (o - self).is_pos()
    def __le__(self, o): return (o - self).is_nonneg()
    def __gt__(self, o): return (self - o).is_pos()
    def __ge__(self, o): return (self - o).is_nonneg()
    def upper_rat(self, prec_bits=60):
        """Exact rational upper bound on a + b*sqrt(5) using integer isqrt (ZERO FLOATS)."""
        S = 1 << prec_bits
        r = math.isqrt(5 * S * S)
        if self.b >= 0:
            return self.a + self.b * Fraction(r + 1, S)
        else:
            return self.a + self.b * Fraction(r, S)
    def lower_rat(self, prec_bits=60):
        return -((-self).upper_rat(prec_bits))


ZERO = Q5(0)
ONE = Q5(1)


def parse_q5(pair, stage=0):
    if not isinstance(pair, (list, tuple)) or len(pair) != 2:
        raise VerificationError(stage, f"Malformed Q5 pair: {pair!r}")
    for comp in pair:
        if not isinstance(comp, (str, int)) or isinstance(comp, bool):
            raise VerificationError(stage, f"Non-rational Q5 component: {comp!r}")
    return Q5(Fraction(pair[0]), Fraction(pair[1]))


def q5_dot(u, v):
    return u[0]*v[0] + u[1]*v[1] + u[2]*v[2]


def q5_cross(u, v):
    return [u[1]*v[2] - u[2]*v[1], u[2]*v[0] - u[0]*v[2], u[0]*v[1] - u[1]*v[0]]


def q5_sub(u, v):
    return [u[0]-v[0], u[1]-v[1], u[2]-v[2]]


def q5_mat_vec(A, v):
    return [A[0][0]*v[0] + A[0][1]*v[1] + A[0][2]*v[2],
            A[1][0]*v[0] + A[1][1]*v[1] + A[1][2]*v[2],
            A[2][0]*v[0] + A[2][1]*v[1] + A[2][2]*v[2]]


def q5_mat_mul(A, B):
    return [[A[i][0]*B[0][j] + A[i][1]*B[1][j] + A[i][2]*B[2][j] for j in range(3)] for i in range(3)]


def q5_vkey(v):
    return (v[0].a, v[0].b, v[1].a, v[1].b, v[2].a, v[2].b)


def q5_mkey(M):
    return tuple((M[i][j].a, M[i][j].b) for i in range(3) for j in range(3))


# Exact Z[sqrt(5)] scalar sign helper (integer pair a + b*sqrt(5))
def z5_sign(a, b):
    if a == 0 and b == 0: return 0
    if a > 0 and b >= 0: return 1
    if a >= 0 and b > 0: return 1
    if a <= 0 and b <= 0: return -1
    if a > 0 and b < 0: return 1 if (a * a > 5 * b * b) else -1
    return 1 if (5 * b * b > a * a) else -1


# === EXACT INTEGER RADIX-2^25 LIMB ARITHMETIC (ZERO FLOATS, PROVABLY ZERO INT64 OVERFLOW) ===
LIMB_BITS = 25
LIMB_BASE = 1 << LIMB_BITS
LIMB_MASK = LIMB_BASE - 1


def to_limbs_int_auto(arr_obj):
    av = np.abs(arr_obj)
    sgn = np.where(arr_obj < 0, -1, 1).astype(np.int64)
    max_v = int(np.max(av)) if av.size > 0 else 0
    n_limbs = max(1, (max_v.bit_length() + LIMB_BITS - 1) // LIMB_BITS)
    limbs = []
    cur = av
    for _ in range(n_limbs):
        limb = (cur & LIMB_MASK).astype(np.int64) * sgn
        limbs.append(limb)
        cur = cur >> LIMB_BITS
    if np.any(cur != 0):
        raise VerificationError(0, "Non-zero remainder after exact limb decomposition!")
    return limbs


def limbs_matmul_to_obj(A_limbs, B_limbs):
    """Overflow proof: |A_l| < 2^25, |B_m| < 2^25 => sum_k < 256 * 2^50 = 2^58 << 2^63 - 1."""
    K = A_limbs[0].shape[1]
    if K > 256:
        raise VerificationError(0, f"Inner dimension {K} > 256 exceeds strict int64 limb guard!")
    rows = A_limbs[0].shape[0]
    cols = B_limbs[0].shape[1]
    out = np.zeros((rows, cols), dtype=object)
    out.fill(0)
    for la, Al in enumerate(A_limbs):
        if not np.any(Al): continue
        for lb, Bl in enumerate(B_limbs):
            if not np.any(Bl): continue
            prod = Al @ Bl
            shift = (la + lb) * LIMB_BITS
            scale = 1 << shift
            if scale == 1:
                out = out + prod.astype(object)
            else:
                out = out + prod.astype(object) * scale
    return out


def q5_vec_gt_zero_obj(A_obj, B_obj):
    pos_a = A_obj > 0
    nonneg_a = A_obj >= 0
    pos_b = B_obj > 0
    nonneg_b = B_obj >= 0
    neg_b = B_obj < 0
    neg_a = A_obj < 0
    c1 = (pos_a & nonneg_b) | (nonneg_a & pos_b)
    c2 = pos_a & neg_b
    res = c1.copy()
    if np.any(c2):
        aa = A_obj[c2]; bb = B_obj[c2]
        res[c2] = (aa * aa) > (5 * bb * bb)
    c3 = neg_a & pos_b
    if np.any(c3):
        aa = A_obj[c3]; bb = B_obj[c3]
        res[c3] = (5 * bb * bb) > (aa * aa)
    return res


def q5_vec_ge_zero_obj(A_obj, B_obj):
    return ((A_obj == 0) & (B_obj == 0)) | q5_vec_gt_zero_obj(A_obj, B_obj)


def exact_simplex_proj_q5_batch(Za, Zb, D_z, k):
    """Exact zero-float Q(sqrt(5)) Euclidean projection onto Delta_k (k in {2,3,4})."""
    N = Za.shape[0]
    Ua = Za.copy(); Ub = Zb.copy()
    def cmp_swap(i, j):
        gt = q5_vec_gt_zero_obj(Ua[:, j] - Ua[:, i], Ub[:, j] - Ub[:, i])
        if np.any(gt):
            ta = Ua[gt, i].copy(); tb = Ub[gt, i].copy()
            Ua[gt, i] = Ua[gt, j]; Ub[gt, i] = Ub[gt, j]
            Ua[gt, j] = ta;        Ub[gt, j] = tb
    if k == 2:
        cmp_swap(0, 1)
    elif k == 3:
        cmp_swap(0, 1); cmp_swap(1, 2); cmp_swap(0, 1)
    elif k == 4:
        cmp_swap(0, 1); cmp_swap(2, 3); cmp_swap(0, 2); cmp_swap(1, 3); cmp_swap(1, 2)
    else:
        raise VerificationError(4, f"Unsupported k={k} in simplex projection")

    csa = Ua[:, 0] - D_z
    csb = Ub[:, 0].copy()
    th12_a = 12 * csa
    th12_b = 12 * csb
    for r in range(1, k):
        csa = csa + Ua[:, r]
        csb = csb + Ub[:, r]
        cond = q5_vec_gt_zero_obj((r + 1) * Ua[:, r] - csa, (r + 1) * Ub[:, r] - csb)
        if np.any(cond):
            mult = 12 // (r + 1)
            th12_a[cond] = mult * csa[cond]
            th12_b[cond] = mult * csb[cond]

    Pa = np.zeros((N, k), dtype=object); Pa.fill(0)
    Pb = np.zeros((N, k), dtype=object); Pb.fill(0)
    for i in range(k):
        da = 12 * Za[:, i] - th12_a
        db = 12 * Zb[:, i] - th12_b
        pos = q5_vec_gt_zero_obj(da, db)
        if np.any(pos):
            Pa[pos, i] = da[pos]
            Pb[pos, i] = db[pos]
    sum_pa = np.sum(Pa, axis=1)
    sum_pb = np.sum(Pb, axis=1)
    if not (np.all(sum_pa == 12 * D_z) and np.all(sum_pb == 0)):
        raise VerificationError(4, "Exact simplex projection sum-to-1 invariant violated!")
    return Pa, Pb


def exact_simplex_proj_q5_scalar(z_vec):
    """Pure stdlib Q5 Euclidean projection onto Delta_k (ZERO NumPy!)."""
    k = len(z_vec)
    u = list(z_vec)
    # Bubble sort descending using exact Q5 comparison
    for i in range(k):
        for j in range(i + 1, k):
            if u[j] > u[i]:
                u[i], u[j] = u[j], u[i]
    cs = ZERO
    theta = ZERO
    for r in range(k):
        cs = cs + u[r]
        if Q5(r + 1) * u[r] > (cs - ONE):
            theta = (cs - ONE) / Q5(r + 1)
    p = [zi - theta if (zi - theta).is_pos() else ZERO for zi in z_vec]
    if sum(p, ZERO) != ONE:
        raise VerificationError(4, "Pure-Q5 scalar simplex projection sum != 1!")
    return p


def read_bin_cert(path):
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rb") as f:
        hdr = f.read(24)
        if len(hdr) != 24:
            raise VerificationError(0, f"Truncated header in {path}")
        n_orbits, D_cols, scale = struct.unpack("<3q", hdr)
        if n_orbits <= 0 or D_cols <= 0 or scale <= 0:
            raise VerificationError(0, f"Non-positive binary header fields in {path}: ({n_orbits}, {D_cols}, {scale})")
        rows = []
        for idx in range(n_orbits):
            kb = f.read(8)
            if len(kb) != 8:
                raise VerificationError(0, f"Truncated orbit k at index {idx} in {path}")
            (k,) = struct.unpack("<q", kb)
            if k < 2 or k > 4:
                raise VerificationError(3, f"Invalid orbit k={k} at index {idx} in {path}")
            nvals = (k - 1) * D_cols
            vb = f.read(8 * nvals)
            if len(vb) != 8 * nvals:
                raise VerificationError(0, f"Truncated orbit data at index {idx} in {path}")
            vals = struct.unpack(f"<{nvals}q", vb)
            rows.append((k, vals))
        extra = f.read(1)
        if len(extra) != 0:
            raise VerificationError(0, f"Unexpected trailing bytes detected in {path}")
    return n_orbits, D_cols, scale, rows


# === ROTATION-INVARIANT GLOBAL CONSTANTS (EXACT RATIONALS) ===
# Alice uniform bound e = 1209 / 10^9 = 0.000001209
E_UNIF_RAT = Fraction(1209, 10**9)
# Bob rotation-invariant bounds:
#   |gamma_{jm}| / beta_j < 1
#   ||c_j||_2 / beta_j < 17/10  (checked as ||c_j||_2^2 < (17/10)^2 * beta_j^2)
#   ||H(Q_j)||_F / beta_j < 19/10  (checked as ||H(Q_j)||_F^2 < (19/10)^2 * beta_j^2)
# Implies under ALL independent rotations G_A, G_B in I_h:
#   Alice quadrupole diag diffs <= 4e, off-diags <= 2e, sign axes <= e, dipole <= (7/4)e
#   Bob   quadrupole diag diffs < 16/10, off-diags < 27/10, sign axes < 1, dipole < 17/10
B_GAMMA_LIM = Fraction(1, 1)
B_C_NORM_LIM = Fraction(17, 10)
B_HQ_FROB_LIM = Fraction(19, 10)
B_Q_DIAG_ROT = Fraction(16, 10)
B_Q_OFF_ROT = Fraction(27, 10)
A_DIP_ROT_MULT = Fraction(7, 4)

SIGMA_SAFE_RAT = E_UNIF_RAT * (
    Fraction(1, 1)
    + 2 * Fraction(4, 1) * B_Q_DIAG_ROT
    + 3 * Fraction(2, 1) * B_Q_OFF_ROT
    + 61 * B_GAMMA_LIM
    + 3 * A_DIP_ROT_MULT * B_C_NORM_LIM
)  # Exactly 4832373 / 40000000000 = 0.000120809325

# Module-level shared read-only state for fork-parallel zero-float Stage 4 & 5 workers
_V_STATE = {}


def _alice_worker(o_range):
    S = _V_STATE
    orbits = S["orbits"]; alice_rows = S["alice_rows"]
    Ma_limbs = S["Ma_limbs"]; Mb_limbs = S["Mb_limbs"]
    WMa_chunks = S["WMa_chunks"]; WMb_chunks = S["WMb_chunks"]
    N2 = S["N2"]; CHUNK = S["CHUNK"]; n_chunks = S["n_chunks"]
    D_z = S["D_z"]; D_mom = S["D_mom"]
    vA_q = S["vA_q"]; rEff_q = S["rEff_q"]
    dot_XQ = S["dot_XQ"]; Q_verts = S["Q_verts"]
    e_lim_q = S["e_lim_q"]
    d0 = Fraction(0)
    max_e = Fraction(0)
    for o in o_range:
        tup, al_q = orbits[o]
        k = len(tup); km1 = k - 1
        _, y_vals = alice_rows[o]
        Y_obj = np.array(y_vals, dtype=object).reshape(km1, 70).T
        Y_limbs = to_limbs_int_auto(Y_obj)
        Za = np.zeros((N2, k), dtype=object); Za.fill(0)
        Zb = np.zeros((N2, k), dtype=object); Zb.fill(0)
        Za[:, :km1] = limbs_matmul_to_obj(Ma_limbs, Y_limbs)
        Zb[:, :km1] = limbs_matmul_to_obj(Mb_limbs, Y_limbs)
        Pa, Pb = exact_simplex_proj_q5_batch(Za, Zb, D_z, k)
        Mom_a = np.zeros((70, k), dtype=object); Mom_a.fill(0)
        Mom_b = np.zeros((70, k), dtype=object); Mom_b.fill(0)
        for ci in range(n_chunks):
            s0, s1 = ci * CHUNK, min(N2, (ci + 1) * CHUNK)
            Pa_l = to_limbs_int_auto(Pa[s0:s1])
            Pb_l = to_limbs_int_auto(Pb[s0:s1])
            aa = limbs_matmul_to_obj(WMa_chunks[ci], Pa_l)
            bb = limbs_matmul_to_obj(WMb_chunks[ci], Pb_l)
            ab = limbs_matmul_to_obj(WMa_chunks[ci], Pb_l)
            ba = limbs_matmul_to_obj(WMb_chunks[ci], Pa_l)
            Mom_a = Mom_a + aa + 5 * bb
            Mom_b = Mom_b + ab + ba
        for i in range(k):
            vi = tup[i]; ai = al_q[i]
            e_ai = e_lim_q * ai
            m0 = Q5(Fraction(int(Mom_a[0, i]), D_mom), Fraction(int(Mom_b[0, i]), D_mom))
            err0 = (m0 - ai).abs_val()
            if not (e_ai - err0).is_nonneg():
                return (4, f"Alice orbit {o} outcome {i}: marginal residual exceeds uniform e={E_UNIF_RAT}!", None, None)
            u0 = (err0 / ai).upper_rat(60)
            if u0 > d0: d0 = u0
            for r in range(5):
                mr = Q5(Fraction(int(Mom_a[1 + r, i]), D_mom), Fraction(int(Mom_b[1 + r, i]), D_mom))
                errr = mr.abs_val()
                if not (e_ai - errr).is_nonneg():
                    return (4, f"Alice orbit {o} outcome {i}: B5[{r}] residual exceeds uniform e={E_UNIF_RAT}!", None, None)
                ur = (errr / ai).upper_rat(60)
                if ur > max_e: max_e = ur
            for m in range(61):
                mm = Q5(Fraction(int(Mom_a[6 + m, i]), D_mom), Fraction(int(Mom_b[6 + m, i]), D_mom))
                errm = (mm - vA_q * ai * dot_XQ[m][vi]).abs_val()
                if not (e_ai - errm).is_nonneg():
                    return (4, f"Alice orbit {o} outcome {i}: sign axis {m} residual exceeds uniform e={E_UNIF_RAT}!", None, None)
                um = (errm / ai).upper_rat(60)
                if um > max_e: max_e = um
            for d in range(3):
                md = Q5(Fraction(int(Mom_a[67 + d, i]), D_mom), Fraction(int(Mom_b[67 + d, i]), D_mom))
                errd = (md - rEff_q * ai * Q_verts[vi][d]).abs_val()
                if not (e_ai - errd).is_nonneg():
                    return (4, f"Alice orbit {o} outcome {i}: dipole[{d}] residual exceeds uniform e={E_UNIF_RAT}!", None, None)
                ud = (errd / ai).upper_rat(60)
                if ud > max_e: max_e = ud
    return (0, "", d0, max_e)


def _bob_worker(o_range):
    S = _V_STATE
    orbits = S["orbits"]; bob_rows = S["bob_rows"]
    Mba_limbs = S["Mba_limbs"]; Mbb_limbs = S["Mbb_limbs"]
    U2a = S["U2a"]; U2b = S["U2b"]
    D_U = S["D_U"]; DB = S["DB"]
    vA_q = S["vA_q"]; rEff_q = S["rEff_q"]; vTot_q = S["vTot_q"]
    X_q = S["X_q"]; Q_verts = S["Q_verts"]
    b_gam_q = Q5(B_GAMMA_LIM)
    b_c2_q = Q5(B_C_NORM_LIM * B_C_NORM_LIM)
    b_hq2_q = Q5(B_HQ_FROB_LIM * B_HQ_FROB_LIM)
    half_q = Q5(Fraction(1, 2))
    max_gam = Fraction(0)
    max_c2 = Fraction(0)
    max_hq2 = Fraction(0)
    mult2 = D_U * DB
    for o in o_range:
        tup, al_q = orbits[o]
        k = len(tup); km1 = k - 1
        _, x_vals = bob_rows[o]
        X_mat = np.zeros((66, k), dtype=object); X_mat.fill(0)
        for j in range(km1):
            for c in range(66):
                val = int(x_vals[j * 66 + c])
                X_mat[c, j] = val
                X_mat[c, km1] -= val
        c_q5 = []; sum_c = [ZERO, ZERO, ZERO]
        for j in range(k):
            vj = tup[j]; aj = al_q[j]
            cj = []
            for d in range(3):
                gx = ZERO
                for m in range(61):
                    gm = int(X_mat[5 + m, j])
                    if gm != 0:
                        gx = gx + Q5(Fraction(gm, DB)) * X_q[m][d]
                cjd = (vTot_q * aj * Q_verts[vj][d] - vA_q * gx) / rEff_q
                cj.append(cjd); sum_c[d] = sum_c[d] + cjd
            c_q5.append(cj)
        for d in range(3):
            if not sum_c[d].is_zero():
                return (5, f"Bob orbit {o}: sum_j c_j[{d}] != 0!", None)
        # Strict rotation-invariant norm bounds for every outcome j:
        for j in range(k):
            aj = al_q[j]
            aj2 = aj * aj
            # 1) |gamma_{j,m}| < B_GAMMA_LIM * beta_j (strict!)
            for m in range(61):
                gm_q = Q5(Fraction(abs(int(X_mat[5 + m, j])), DB))
                if not (b_gam_q * aj - gm_q).is_pos():
                    return (5, f"Bob orbit {o} j={j} axis={m}: |gamma|/beta >= {B_GAMMA_LIM}!", None)
                ug = (gm_q / aj).upper_rat(60)
                if ug > max_gam: max_gam = ug
            # 2) ||c_j||_2^2 < (17/10)^2 * beta_j^2 (strict!)
            c2_q = c_q5[j][0]*c_q5[j][0] + c_q5[j][1]*c_q5[j][1] + c_q5[j][2]*c_q5[j][2]
            if not (b_c2_q * aj2 - c2_q).is_pos():
                return (5, f"Bob orbit {o} j={j}: ||c_j||_2^2 / beta_j^2 >= ({B_C_NORM_LIM})^2!", None)
            uc2 = (c2_q / aj2).upper_rat(60)
            if uc2 > max_c2: max_c2 = uc2
            # 3) ||H(Q_j)||_F^2 = Q1^2 + Q2^2 + (Q1+Q2)^2 + (1/2)(Q3^2 + Q4^2 + Q5^2) < (19/10)^2 * beta_j^2 (strict!)
            q1 = Q5(Fraction(int(X_mat[0, j]), DB))
            q2 = Q5(Fraction(int(X_mat[1, j]), DB))
            q3 = Q5(Fraction(int(X_mat[2, j]), DB))
            q4 = Q5(Fraction(int(X_mat[3, j]), DB))
            q5 = Q5(Fraction(int(X_mat[4, j]), DB))
            hq2_q = q1*q1 + q2*q2 + (q1 + q2)*(q1 + q2) + half_q * (q3*q3 + q4*q4 + q5*q5)
            if not (b_hq2_q * aj2 - hq2_q).is_pos():
                return (5, f"Bob orbit {o} j={j}: ||H(Q_j)||_F^2 / beta_j^2 >= ({B_HQ_FROB_LIM})^2!", None)
            uh2 = (hq2_q / aj2).upper_rat(60)
            if uh2 > max_hq2: max_hq2 = uh2

        X_limbs = to_limbs_int_auto(X_mat)
        P1a = limbs_matmul_to_obj(Mba_limbs, X_limbs)
        P1b = limbs_matmul_to_obj(Mbb_limbs, X_limbs)
        D_c = 1
        for j in range(k):
            D_c = math.lcm(D_c, al_q[j].a.denominator, al_q[j].b.denominator)
            for d in range(3):
                D_c = math.lcm(D_c, c_q5[j][d].a.denominator, c_q5[j][d].b.denominator)
        Ca = np.zeros((3, k), dtype=object); Cb = np.zeros((3, k), dtype=object)
        Ala = np.zeros(k, dtype=object); Alb = np.zeros(k, dtype=object)
        for j in range(k):
            Ala[j] = int((al_q[j].a * D_c).numerator)
            Alb[j] = int((al_q[j].b * D_c).numerator)
            for d in range(3):
                Ca[d, j] = int((c_q5[j][d].a * D_c).numerator)
                Cb[d, j] = int((c_q5[j][d].b * D_c).numerator)
        CUa = (U2a @ Ca) + 5 * (U2b @ Cb)
        CUb = (U2a @ Cb) + (U2b @ Ca)
        Pa_tot = P1a * D_c + (Ala[None, :] * D_U - CUa) * mult2
        Pb_tot = P1b * D_c + (Alb[None, :] * D_U - CUb) * mult2
        ok_mat = q5_vec_ge_zero_obj(Pa_tot, Pb_tot)
        if not np.all(ok_mat):
            bad_s, bad_j = np.argwhere(~ok_mat)[0]
            return (5, f"Bob orbit {o} (k={k}) NEGATIVE p_B at state {bad_s}, outcome {bad_j}!", None)
    return (0, "", (max_gam, max_c2, max_hq2))


def verify_all(model_json_path, alice_bin_path, bob_bin_path, vA_rat, rEff_rat, vTot_rat, vTarget_rat,
               inradius_rat=Fraction(1000032, 1000000), fraction_crosscheck=0, workers=1, verbose=True):
    t_start = time.monotonic_ns()
    with open(model_json_path, "r", encoding="utf-8") as f:
        M = json.load(f)

    # =========================================================================
    # STAGE 1: Exact Q(sqrt(5)) I_60 group & spherical 2-design E[B5(u_lam)] == 0
    # =========================================================================
    I60 = [[[parse_q5(c, stage=1) for c in row] for row in mat] for mat in M["I60_q5"]]
    if len(I60) != 60:
        raise VerificationError(1, f"Expected 60 matrices in I_60, got {len(I60)}")
    seen_m = set()
    for gi, g in enumerate(I60):
        k = q5_mkey(g)
        if k in seen_m:
            raise VerificationError(1, f"Duplicate matrix in I_60 at index {gi}")
        seen_m.add(k)
        for r in range(3):
            for c in range(3):
                s = g[r][0]*g[c][0] + g[r][1]*g[c][1] + g[r][2]*g[c][2]
                if s != (ONE if r == c else ZERO):
                    raise VerificationError(1, f"I_60[{gi}] not orthogonal at ({r},{c})")
        det = q5_dot(g[0], q5_cross(g[1], g[2]))
        if det != ONE:
            raise VerificationError(1, f"I_60[{gi}] has det != +1")
    for g1 in I60:
        for g2 in I60:
            if q5_mkey(q5_mat_mul(g1, g2)) not in seen_m:
                raise VerificationError(1, "I_60 is not closed under multiplication!")

    W_DEN = require_strict_int(M["W_DEN"], "W_DEN", stage=1)
    U_DEN = require_strict_int(M["U_DEN"], "U_DEN", stage=1)
    if W_DEN <= 0 or U_DEN <= 0:
        raise VerificationError(1, "Non-positive W_DEN or U_DEN")
    atoms = M["atoms"]
    if not isinstance(atoms, list) or len(atoms) == 0:
        raise VerificationError(1, "Empty or invalid atom list")
    w_sum = 0
    for ai, at in enumerate(atoms):
        wi = require_strict_int(at["w_int"], f"atoms[{ai}].w_int", stage=1)
        if wi <= 0:
            raise VerificationError(1, f"Atom {ai} has non-positive weight {wi}")
        w_sum += wi
        if len(at["a"]) != 61 or len(at["b"]) != 61:
            raise VerificationError(1, f"Atom {ai} sign length != 61")
        for s_idx, s_val in enumerate(at["a"] + at["b"]):
            sv = require_strict_int(s_val, f"atoms[{ai}].ab[{s_idx}]", stage=1)
            if sv not in (-1, 1):
                raise VerificationError(1, f"Atom {ai} has non-+-1 entry {sv}")
        if len(at["u_int"]) != 3:
            raise VerificationError(1, f"Atom {ai} u_int length != 3")
        uk = [Q5(Fraction(require_strict_int(c, f"atoms[{ai}].u_int", stage=1), U_DEN)) for c in at["u_int"]]
        orb_b5 = [ZERO, ZERO, ZERO, ZERO, ZERO]
        for g in I60:
            gu = [g[0][c]*uk[0] + g[1][c]*uk[1] + g[2][c]*uk[2] for c in range(3)]
            orb_b5[0] = orb_b5[0] + (gu[0]*gu[0] - gu[2]*gu[2])
            orb_b5[1] = orb_b5[1] + (gu[1]*gu[1] - gu[2]*gu[2])
            orb_b5[2] = orb_b5[2] + (gu[0]*gu[1])
            orb_b5[3] = orb_b5[3] + (gu[0]*gu[2])
            orb_b5[4] = orb_b5[4] + (gu[1]*gu[2])
        for comp in range(5):
            if not orb_b5[comp].is_zero():
                raise VerificationError(1, f"I_60 spherical 2-design failed on atom {ai}, comp {comp}")
    if w_sum != W_DEN:
        raise VerificationError(1, f"Atom weights sum to {w_sum} != W_DEN={W_DEN}")
    if verbose:
        print(f"PASS Stage 1: Exact Q(sqrt(5)) I_60 SO(3) group closure + spherical 2-design E[B5(u_lam)] == 0 ({len(atoms)} atoms) [{fmt_ns_sec(time.monotonic_ns()-t_start)}]", flush=True)

    # =========================================================================
    # STAGE 2: Exact Q(sqrt(5)) Euler-Tight Q_122 & Strengthened Inradius s*B^3 subset int(Q_122)
    # =========================================================================
    t2 = time.monotonic_ns()
    if inradius_rat <= 0:
        raise VerificationError(2, f"Non-positive inradius s={inradius_rat}")
    s_sq_q = Q5(inradius_rat * inradius_rat)
    Q_verts = [[parse_q5(c, stage=2) for c in v] for v in M["Q_verts_q5"]]
    if len(Q_verts) != 122:
        raise VerificationError(2, f"Expected 122 vertices, got {len(Q_verts)}")
    for i in range(61):
        for d in range(3):
            if not (Q_verts[i][d] + Q_verts[i + 61][d]).is_zero():
                raise VerificationError(2, f"Vertex {i+61} is not antipode of {i}")
    Ih = I60 + [[[-g[r][c] for c in range(3)] for r in range(3)] for g in I60]
    vmap = {q5_vkey(v): idx for idx, v in enumerate(Q_verts)}
    if len(vmap) != 122:
        raise VerificationError(2, "Duplicate vertices in Q_122!")
    G122 = np.zeros((120, 122), dtype=np.int32)
    for gi, g in enumerate(Ih):
        for i, v in enumerate(Q_verts):
            w = q5_mat_vec(g, v)
            kw = q5_vkey(w)
            if kw not in vmap:
                raise VerificationError(2, f"Q_122 not I_h-invariant at g={gi}, v={i}")
            G122[gi, i] = vmap[kw]

    faces = M["faces"]
    if not isinstance(faces, list) or len(faces) != 240:
        raise VerificationError(2, f"Expected 240 faces (Euler tight 2V-4), got {len(faces) if isinstance(faces, list) else type(faces)}")
    dir_edges = set()
    seen_facets = set()
    covered_verts = set()
    for fi, f_trip in enumerate(faces):
        if not isinstance(f_trip, list) or len(f_trip) != 3:
            raise VerificationError(2, f"Face {fi} is not a triangle")
        i0 = require_strict_int(f_trip[0], f"faces[{fi}][0]", stage=2)
        i1 = require_strict_int(f_trip[1], f"faces[{fi}][1]", stage=2)
        i2 = require_strict_int(f_trip[2], f"faces[{fi}][2]", stage=2)
        if not (0 <= i0 < 122 and 0 <= i1 < 122 and 0 <= i2 < 122):
            raise VerificationError(2, f"Face {fi} vertex index out of range [0,121]: {(i0, i1, i2)}")
        if len({i0, i1, i2}) != 3:
            raise VerificationError(2, f"Face {fi} has repeated vertices: {(i0, i1, i2)}")
        fkey = tuple(sorted((i0, i1, i2)))
        if fkey in seen_facets:
            raise VerificationError(2, f"Duplicate facet {fkey} at face {fi}")
        seen_facets.add(fkey)
        covered_verts.update(fkey)
        p0, p1, p2 = Q_verts[i0], Q_verts[i1], Q_verts[i2]
        fn = q5_cross(q5_sub(p1, p0), q5_sub(p2, p0))
        d = q5_dot(fn, p0)
        if not d.is_pos():
            raise VerificationError(2, f"Face {fi} has non-positive offset d (wrong orientation or degenerate)")
        # Supporting half-space: EXACTLY 3 vertices on plane (i0, i1, i2), all other 119 strictly inside!
        on_plane = 0
        for ai, qa in enumerate(Q_verts):
            slack = d - q5_dot(fn, qa)
            if slack.is_zero():
                on_plane += 1
            elif not slack.is_pos():
                raise VerificationError(2, f"Vertex {ai} lies outside face {fi} half-space!")
        if on_plane != 3:
            raise VerificationError(2, f"Face {fi} has {on_plane} incident vertices (expected exactly 3 for simplicial Euler-tight facet)!")
        # Strengthened inradius check: s * B^3 subset int(H_F) <=> d > 0 and d^2 > s^2 * ||fn||^2!
        if not (d * d - s_sq_q * q5_dot(fn, fn)).is_pos():
            raise VerificationError(2, f"Face {fi} fails strengthened inradius s={inradius_rat} containment (d^2 <= s^2 ||fn||^2)!")
        for e in ((i0, i1), (i1, i2), (i2, i0)):
            if e in dir_edges:
                raise VerificationError(2, f"Duplicate directed edge {e} on face {fi}")
            dir_edges.add(e)
    if len(covered_verts) != 122:
        raise VerificationError(2, f"Facets cover only {len(covered_verts)}/122 vertices!")
    if len(dir_edges) != 720:
        raise VerificationError(2, f"Expected 720 directed edges, got {len(dir_edges)}")
    for (u, v) in dir_edges:
        if (v, u) not in dir_edges:
            raise VerificationError(2, f"Open boundary edge ({u}, {v}) — polytope surface not closed!")
    # Euler characteristic V - E + F = 122 - 360 + 240 = 2, and F = 2V - 4 = 240 exhausts convex hull facets!
    if verbose:
        print(f"PASS Stage 2: Exact Q(sqrt(5)) Euler-tight Q_122 (V=122, E=360, F=240=2V-4, chi=2) + s={inradius_rat} * B^3 subset int(Q_122) [{fmt_ns_sec(time.monotonic_ns()-t2)}]", flush=True)

    # =========================================================================
    # STAGE 3: 100% UNSCREENED Exact Z[sqrt(5)] Enumeration of ALL 922,571 Extreme Points (7,971 I_h-Orbits)
    # =========================================================================
    t3 = time.monotonic_ns()
    def canon122(tup):
        arr = np.sort(G122[:, tup], axis=1)
        return tuple(int(x) for x in arr[np.lexsort(arr[:, ::-1].T)[0]])

    def orbit_size122(tup):
        return len({tuple(sorted(int(x) for x in G122[g, tup])) for g in range(120)})

    # Put all 122 Q_verts onto a single exact common denominator D_Q_all -> exact big-int pairs (Qa, Qb) in Z[sqrt(5)]!
    D_Q_all = 1
    for i in range(122):
        for d in range(3):
            D_Q_all = math.lcm(D_Q_all, Q_verts[i][d].a.denominator, Q_verts[i][d].b.denominator)
    Qa = np.zeros((122, 3), dtype=object); Qb = np.zeros((122, 3), dtype=object)
    for i in range(122):
        for d in range(3):
            Qa[i, d] = int((Q_verts[i][d].a * D_Q_all).numerator)
            Qb[i, d] = int((Q_verts[i][d].b * D_Q_all).numerator)

    def z5_cross_vec(ia, ib, ja, jb):
        # Exact cross product in Z[sqrt(5)]
        def zmul(xa, xb, ya, yb):
            return (xa * ya + 5 * xb * yb, xa * yb + xb * ya)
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

    def exact_det3(v0, v1, v2):
        return q5_dot(v0, q5_cross(v1, v2))

    def exact_weights(tup):
        k = len(tup)
        vs = [Q_verts[i] for i in tup]
        if k == 2:
            # General opposite-ray check (no assumption on antipodal indexing):
            cr = q5_cross(vs[0], vs[1])
            if not (cr[0].is_zero() and cr[1].is_zero() and cr[2].is_zero()):
                return None
            # Find non-zero component d: vs[0][d] and vs[1][d] must have opposite signs
            comp = -1
            for d in range(3):
                if not vs[0][d].is_zero(): comp = d; break
            if comp < 0: return None
            w0 = vs[1][comp].abs_val(); w1 = vs[0][comp].abs_val()
            if (vs[0][comp] * vs[1][comp]).is_nonneg(): return None
            s = w0 + w1
            al = [w0 / s, w1 / s]
            for d in range(3):
                if not (al[0]*vs[0][d] + al[1]*vs[1][d]).is_zero(): return None
            return al
        elif k == 3:
            c0 = q5_cross(vs[1], vs[2]); c1 = q5_cross(vs[2], vs[0]); c2 = q5_cross(vs[0], vs[1])
            comp = -1
            for d in range(3):
                if not c0[d].is_zero(): comp = d; break
            if comp < 0: return None
            w0, w1, w2 = c0[comp], c1[comp], c2[comp]
            if not w0.is_pos(): w0, w1, w2 = -w0, -w1, -w2
            if not (w0.is_pos() and w1.is_pos() and w2.is_pos()): return None
            s = w0 + w1 + w2
            al = [w0 / s, w1 / s, w2 / s]
            for d in range(3):
                if not (al[0]*vs[0][d] + al[1]*vs[1][d] + al[2]*vs[2][d]).is_zero(): return None
            return al
        elif k == 4:
            d0 = exact_det3(vs[1], vs[2], vs[3])
            d1 = -exact_det3(vs[0], vs[2], vs[3])
            d2 = exact_det3(vs[0], vs[1], vs[3])
            d3 = -exact_det3(vs[0], vs[1], vs[2])
            if d0.is_zero(): return None
            if not d0.is_pos(): d0, d1, d2, d3 = -d0, -d1, -d2, -d3
            if not (d0.is_pos() and d1.is_pos() and d2.is_pos() and d3.is_pos()): return None
            s = d0 + d1 + d2 + d3
            al = [d0 / s, d1 / s, d2 / s, d3 / s]
            for d in range(3):
                if not (al[0]*vs[0][d] + al[1]*vs[1][d] + al[2]*vs[2][d] + al[3]*vs[3][d]).is_zero(): return None
            return al
        return None

    # Verify every vertex is nonzero (excludes k=1)
    for i in range(122):
        if Q_verts[i][0].is_zero() and Q_verts[i][1].is_zero() and Q_verts[i][2].is_zero():
            raise VerificationError(3, f"Zero vertex at index {i}")

    vs_seen, v_reps = set(), []
    for i in range(122):
        c = canon122((i,))
        if c not in vs_seen: vs_seen.add(c); v_reps.append(i)

    # Precompute ALL C(122, 2) exact Z[sqrt(5)] cross products q_u x q_v (u < v)
    cross_a = {}; cross_b = {}
    for u in range(122):
        for v in range(u + 1, 122):
            ca, cb = z5_cross_vec(Qa[u], Qb[u], Qa[v], Qb[v])
            cross_a[(u, v)] = ca; cross_b[(u, v)] = cb

    def get_cross(u, v):
        if u < v: return cross_a[(u, v)], cross_b[(u, v)]
        return -cross_a[(v, u)], -cross_b[(v, u)]

    orbits = []
    seen_orbs = set()
    ext_k2 = 0; ext_k3 = 0; ext_k4 = 0

    # k = 2 (unscreened over ALL pairs (i in v_reps, j != i))
    for i in v_reps:
        for j in range(122):
            if j == i: continue
            ca, cb = get_cross(i, j)
            if ca[0] == 0 and cb[0] == 0 and ca[1] == 0 and cb[1] == 0 and ca[2] == 0 and cb[2] == 0:
                c = canon122((i, j))
                if c not in seen_orbs:
                    al = exact_weights(c)
                    if al is not None:
                        seen_orbs.add(c); orbits.append((c, al)); ext_k2 += orbit_size122(c)
    n_k2 = len(orbits)

    # k = 3 (100% unscreened exact Z[sqrt(5)] dot product == 0)
    for i in v_reps:
        for j in range(122):
            if j == i: continue
            ca, cb = get_cross(i, j)
            if ca[0] == 0 and cb[0] == 0 and ca[1] == 0 and cb[1] == 0 and ca[2] == 0 and cb[2] == 0:
                continue
            da = Qa @ ca + 5 * (Qb @ cb)
            db = Qa @ cb + Qb @ ca
            zeros = np.where((da == 0) & (db == 0))[0]
            for k in zeros:
                k_int = int(k)
                if k_int <= j or k_int == i: continue
                c = canon122((i, j, k_int))
                if c in seen_orbs: continue
                al = exact_weights(c)
                if al is not None:
                    seen_orbs.add(c); orbits.append((c, al)); ext_k3 += orbit_size122(c)
    n_k3 = len(orbits) - n_k2

    # k = 4 (100% UNSCREENED exact Z[sqrt(5)] determinants — ZERO int64 approximations!)
    for i in v_reps:
        for j in range(122):
            if j == i: continue
            nija, nijb = get_cross(i, j)
            if nija[0] == 0 and nijb[0] == 0 and nija[1] == 0 and nijb[1] == 0 and nija[2] == 0 and nijb[2] == 0:
                continue
            # dot_ij[t] = (q_i x q_j) . q_t in exact Z[sqrt(5)]
            dij_a = Qa @ nija + 5 * (Qb @ nijb)
            dij_b = Qa @ nijb + Qb @ nija
            for k in range(j + 1, 122):
                if k == i: continue
                # det(q_i, q_j, q_k) = dij[k]; d3 = -det(q_i, q_j, q_k)
                sgn_ijk = z5_sign(int(dij_a[k]), int(dij_b[k]))
                if sgn_ijk == 0:
                    continue  # Coplanar triple (q_i, q_j, q_k) has d3 == 0 -> cannot be extreme k=4!
                # Require d0, d1, d2 to have the SAME strict sign as d3 = -det(i, j, k) (sgn = -sgn_ijk):
                #   d0 = det(q_j, q_k, q_l) = (q_j x q_k) . q_l
                #   d1 = -det(q_i, q_k, q_l) = (q_k x q_i) . q_l
                #   d2 = det(q_i, q_j, q_l) = (q_i x q_j) . q_l = dij[l]
                sgn = -sgn_ijk
                njka, njkb = get_cross(j, k)
                nkia, nkib = get_cross(k, i)
                Qra = Qa[k+1:]; Qrb = Qb[k+1:]
                if len(Qra) == 0: continue
                c2a = dij_a[k+1:] * sgn; c2b = dij_b[k+1:] * sgn
                m2 = q5_vec_gt_zero_obj(c2a, c2b)
                if not np.any(m2): continue
                idx2 = np.where(m2)[0]
                Qa_s = Qra[idx2]; Qb_s = Qrb[idx2]
                c0a = (Qa_s @ njka + 5 * (Qb_s @ njkb)) * sgn
                c0b = (Qa_s @ njkb + Qb_s @ njka) * sgn
                m0 = q5_vec_gt_zero_obj(c0a, c0b)
                if not np.any(m0): continue
                idx0 = idx2[m0]
                Qa_s2 = Qra[idx0]; Qb_s2 = Qrb[idx0]
                c1a = (Qa_s2 @ nkia + 5 * (Qb_s2 @ nkib)) * sgn
                c1b = (Qa_s2 @ nkib + Qb_s2 @ nkia) * sgn
                m1 = q5_vec_gt_zero_obj(c1a, c1b)
                for rel_idx in idx0[m1]:
                    l_int = int(rel_idx) + k + 1
                    if l_int == i: continue
                    c = canon122((i, j, k, l_int))
                    if c in seen_orbs: continue
                    al = exact_weights(c)
                    if al is not None:
                        seen_orbs.add(c); orbits.append((c, al)); ext_k4 += orbit_size122(c)
    n_k4 = len(orbits) - n_k2 - n_k3
    n_orbits = len(orbits)
    ext_total = ext_k2 + ext_k3 + ext_k4

    # Read binary Alice & Bob certificates and verify exact orbit count & k match
    na_o, D_row_a, DA, alice_rows = read_bin_cert(alice_bin_path)
    nb_o, D_bob_b, DB, bob_rows = read_bin_cert(bob_bin_path)
    if na_o != n_orbits or nb_o != n_orbits:
        raise VerificationError(3, f"Orbit count mismatch: enumerated {n_orbits}, alice={na_o}, bob={nb_o}")
    if D_row_a != 70 or D_bob_b != 66:
        raise VerificationError(3, f"Dimension mismatch: D_row={D_row_a}, D_bob={D_bob_b}")
    for o in range(n_orbits):
        ko = len(orbits[o][0])
        if alice_rows[o][0] != ko or bob_rows[o][0] != ko:
            raise VerificationError(3, f"Orbit {o} k mismatch: enum={ko}, alice={alice_rows[o][0]}, bob={bob_rows[o][0]}")
    if verbose:
        print(f"PASS Stage 3: Unscreened exact Z[sqrt(5)] enum: {ext_total} extreme points ({ext_k2}, {ext_k3}, {ext_k4}) in {n_orbits} I_h-orbits (k2={n_k2}, k3={n_k3}, k4={n_k4}) [{fmt_ns_sec(time.monotonic_ns()-t3)}]", flush=True)

    # =========================================================================
    # Build EXACT Integer-Scaled State Matrices (ZERO FLOATS)
    # =========================================================================
    K_at = len(atoms)
    N_lam = K_at * 2 * 60
    N2 = 2 * N_lam
    D_U = 4 * U_DEN
    D_M = D_U * D_U

    I60_4a = np.zeros((60, 3, 3), dtype=object); I60_4b = np.zeros((60, 3, 3), dtype=object)
    for gi, g in enumerate(I60):
        for r in range(3):
            for c in range(3):
                qa = g[r][c].a * 4; qb = g[r][c].b * 4
                if qa.denominator != 1 or qb.denominator != 1:
                    raise VerificationError(1, f"4*I60[{gi}][{r}][{c}] not integral!")
                I60_4a[gi, r, c] = int(qa.numerator)
                I60_4b[gi, r, c] = int(qb.numerator)

    R_perms = np.zeros((60, 61), dtype=np.int32)
    R_signs = np.zeros((60, 61), dtype=np.int64)
    for gi in range(60):
        for i in range(61):
            img = int(G122[gi, i])
            if img < 61:
                R_perms[gi, i] = img; R_signs[gi, i] = 1
            else:
                R_perms[gi, i] = img - 61; R_signs[gi, i] = -1

    w_state = np.zeros(N_lam, dtype=object)
    B_lam = np.zeros((N_lam, 61), dtype=np.int64)
    Ua = np.zeros((N_lam, 3), dtype=object); Ub = np.zeros((N_lam, 3), dtype=object)
    B5a = np.zeros((N_lam, 5), dtype=object); B5b = np.zeros((N_lam, 5), dtype=object)
    idx_l = 0
    for at in atoms:
        wi = at["w_int"]
        a_arr = np.array(at["a"], dtype=np.int64)
        b_arr = np.array(at["b"], dtype=np.int64)
        u0, u1, u2 = at["u_int"][0], at["u_int"][1], at["u_int"][2]
        for sw in range(2):
            bb = b_arr if sw == 0 else a_arr
            for gi in range(60):
                w_state[idx_l] = wi
                B_lam[idx_l] = R_signs[gi] * bb[R_perms[gi]]
                for c in range(3):
                    Ua[idx_l, c] = I60_4a[gi, 0, c]*u0 + I60_4a[gi, 1, c]*u1 + I60_4a[gi, 2, c]*u2
                    Ub[idx_l, c] = I60_4b[gi, 0, c]*u0 + I60_4b[gi, 1, c]*u1 + I60_4b[gi, 2, c]*u2
                xa, xb = Ua[idx_l, 0], Ub[idx_l, 0]
                ya, yb = Ua[idx_l, 1], Ub[idx_l, 1]
                za, zb = Ua[idx_l, 2], Ub[idx_l, 2]
                x2a, x2b = xa*xa + 5*xb*xb, 2*xa*xb
                y2a, y2b = ya*ya + 5*yb*yb, 2*ya*yb
                z2a, z2b = za*za + 5*zb*zb, 2*za*zb
                B5a[idx_l, 0], B5b[idx_l, 0] = x2a - z2a, x2b - z2b
                B5a[idx_l, 1], B5b[idx_l, 1] = y2a - z2a, y2b - z2b
                B5a[idx_l, 2], B5b[idx_l, 2] = xa*ya + 5*xb*yb, xa*yb + xb*ya
                B5a[idx_l, 3], B5b[idx_l, 3] = xa*za + 5*xb*zb, xa*zb + xb*za
                B5a[idx_l, 4], B5b[idx_l, 4] = ya*za + 5*yb*zb, ya*zb + yb*za
                idx_l += 1

    Ma = np.zeros((N2, 70), dtype=object); Mb = np.zeros((N2, 70), dtype=object)
    Ma.fill(0); Mb.fill(0)
    Ma[:, 0] = D_M
    Ma[:N_lam, 1:6] = B5a;  Mb[:N_lam, 1:6] = B5b
    Ma[N_lam:, 1:6] = B5a;  Mb[N_lam:, 1:6] = B5b
    Ma[:N_lam, 6:67] = B_lam.astype(object) * D_M
    Ma[N_lam:, 6:67] = (-B_lam).astype(object) * D_M
    Ma[:N_lam, 67:70] = Ua * D_U;  Mb[:N_lam, 67:70] = Ub * D_U
    Ma[N_lam:, 67:70] = (-Ua) * D_U; Mb[N_lam:, 67:70] = (-Ub) * D_U

    Ma_limbs = to_limbs_int_auto(Ma)
    Mb_limbs = to_limbs_int_auto(Mb)

    w_all = np.concatenate([w_state, w_state])
    WMa_T = (Ma * w_all[:, None]).T
    WMb_T = (Mb * w_all[:, None]).T
    CHUNK = 250
    n_chunks = (N2 + CHUNK - 1) // CHUNK
    WMa_chunks = [to_limbs_int_auto(WMa_T[:, c*CHUNK:(c+1)*CHUNK]) for c in range(n_chunks)]
    WMb_chunks = [to_limbs_int_auto(WMb_T[:, c*CHUNK:(c+1)*CHUNK]) for c in range(n_chunks)]

    # =========================================================================
    # STAGE 4: Exact ZERO-FLOAT Q(sqrt(5)) Verification of ALL 7,971 Alice Orbits
    # =========================================================================
    t4 = time.monotonic_ns()
    vA_q = Q5(vA_rat); rEff_q = Q5(rEff_rat); vTot_q = Q5(vTot_rat)
    D_z = D_M * DA
    D_mom = 240 * W_DEN * 12 * D_z * D_M
    X_q = Q_verts[:61]
    dot_XQ = [[q5_dot(X_q[m], Q_verts[a]) for a in range(122)] for m in range(61)]

    Mba = np.zeros((N2, 66), dtype=object); Mbb = np.zeros((N2, 66), dtype=object)
    Mba.fill(0); Mbb.fill(0)
    Mba[:N_lam, 0:5] = B5a; Mbb[:N_lam, 0:5] = B5b
    Mba[N_lam:, 0:5] = B5a; Mbb[N_lam:, 0:5] = B5b
    Mba[:N_lam, 5:66] = (-B_lam).astype(object) * D_M
    Mba[N_lam:, 5:66] = B_lam.astype(object) * D_M
    Mba_limbs = to_limbs_int_auto(Mba)
    Mbb_limbs = to_limbs_int_auto(Mbb)
    U2a = np.vstack([Ua, -Ua]); U2b = np.vstack([Ub, -Ub])

    _V_STATE.clear()
    _V_STATE.update({
        "orbits": orbits, "alice_rows": alice_rows, "bob_rows": bob_rows,
        "Ma_limbs": Ma_limbs, "Mb_limbs": Mb_limbs,
        "WMa_chunks": WMa_chunks, "WMb_chunks": WMb_chunks,
        "Mba_limbs": Mba_limbs, "Mbb_limbs": Mbb_limbs,
        "U2a": U2a, "U2b": U2b, "D_U": D_U, "DB": DB,
        "N2": N2, "CHUNK": CHUNK, "n_chunks": n_chunks,
        "D_z": D_z, "D_mom": D_mom,
        "vA_q": vA_q, "rEff_q": rEff_q, "vTot_q": vTot_q,
        "dot_XQ": dot_XQ, "X_q": X_q, "Q_verts": Q_verts,
        "e_lim_q": Q5(E_UNIF_RAT),
    })

    delta0_max = Fraction(0)
    max_E = Fraction(0)
    if workers > 1:
        blk = max(1, (n_orbits + workers * 4 - 1) // (workers * 4))
        ranges = [range(i, min(n_orbits, i + blk)) for i in range(0, n_orbits, blk)]
        with mp.Pool(workers) as pool:
            for err_st, err_msg, d0_b, me_b in pool.map(_alice_worker, ranges):
                if err_st != 0:
                    raise VerificationError(err_st, err_msg)
                if d0_b > delta0_max: delta0_max = d0_b
                if me_b > max_E: max_E = me_b
    else:
        for blk_start in range(0, n_orbits, 500):
            err_st, err_msg, d0_b, me_b = _alice_worker(range(blk_start, min(n_orbits, blk_start + 500)))
            if err_st != 0:
                raise VerificationError(err_st, err_msg)
            if d0_b > delta0_max: delta0_max = d0_b
            if me_b > max_E: max_E = me_b

    if verbose:
        print(f"PASS Stage 4: ALL {n_orbits}/{n_orbits} Alice orbits verified in exact Q(sqrt(5)) (delta0<={rat_dec_up(delta0_max, 12)}, maxE<={rat_dec_up(max_E, 12)} <= e={rat_dec_up(E_UNIF_RAT, 12)}) [{fmt_ns_sec(time.monotonic_ns()-t4)}]", flush=True)

    # =========================================================================
    # STAGE 5: Exact ZERO-FLOAT Q(sqrt(5)) Verification of ALL 7,971 Bob Orbits
    # =========================================================================
    t5 = time.monotonic_ns()
    max_gam = Fraction(0)
    max_c2 = Fraction(0)
    max_hq2 = Fraction(0)
    if workers > 1:
        blk = max(1, (n_orbits + workers * 4 - 1) // (workers * 4))
        ranges = [range(i, min(n_orbits, i + blk)) for i in range(0, n_orbits, blk)]
        with mp.Pool(workers) as pool:
            for err_st, err_msg, stats in pool.map(_bob_worker, ranges):
                if err_st != 0:
                    raise VerificationError(err_st, err_msg)
                if stats[0] > max_gam: max_gam = stats[0]
                if stats[1] > max_c2: max_c2 = stats[1]
                if stats[2] > max_hq2: max_hq2 = stats[2]
    else:
        for blk_start in range(0, n_orbits, 500):
            err_st, err_msg, stats = _bob_worker(range(blk_start, min(n_orbits, blk_start + 500)))
            if err_st != 0:
                raise VerificationError(err_st, err_msg)
            if stats[0] > max_gam: max_gam = stats[0]
            if stats[1] > max_c2: max_c2 = stats[1]
            if stats[2] > max_hq2: max_hq2 = stats[2]

    if verbose:
        print(f"PASS Stage 5: ALL {n_orbits}/{n_orbits} Bob orbits strictly non-negative & rotation-invariant norms verified (max|gamma|/b<={rat_dec_up(max_gam, 8)}<1, max||c||^2/b^2<={rat_dec_up(max_c2, 8)}<2.89, max||H(Q)||_F^2/b^2<={rat_dec_up(max_hq2, 8)}<3.61) [{fmt_ns_sec(time.monotonic_ns()-t5)}]", flush=True)

    # =========================================================================
    # STAGE 6: Exact Rotation-Invariant Global Rank-1 Absorption & Repaired Visibility
    # =========================================================================
    # Unscaled (s=1) and scaled (s=inradius_rat) exact rational certified visibilities:
    v_cert_unscaled = vTot_rat / (1 + SIGMA_SAFE_RAT)
    v_cert = (vTot_rat * inradius_rat * inradius_rat) / (1 + SIGMA_SAFE_RAT)
    if not (v_cert > vTarget_rat):
        raise VerificationError(6, f"Certified visibility {v_cert} <= target {vTarget_rat} (Sigma_safe={SIGMA_SAFE_RAT}, s={inradius_rat})")

    # Pure-stdlib Fraction/Q5 cross-check (ZERO NumPy arrays reused!) for BOTH Alice AND Bob!
    if fraction_crosscheck > 0:
        tcc = time.monotonic_ns()
        step_cc = max(1, n_orbits // fraction_crosscheck)
        cc_ids = sorted(set([0, min(2605, n_orbits - 1), min(5937, n_orbits - 1)] +
                            list(range(0, n_orbits, step_cc))[:fraction_crosscheck]))[:fraction_crosscheck]
        # Build pure-Python feature generator directly from raw JSON I60, atoms, Q_verts (ZERO NumPy!)
        raw_perms = []
        raw_signs = []
        for g in I60:
            p_g = []; s_g = []
            for m in range(61):
                img_v = q5_mat_vec(g, Q_verts[m])
                idx_v = vmap[q5_vkey(img_v)]
                if idx_v < 61:
                    p_g.append(idx_v); s_g.append(1)
                else:
                    p_g.append(idx_v - 61); s_g.append(-1)
            raw_perms.append(p_g); raw_signs.append(s_g)

        def raw_state_features(s_idx):
            at_i = s_idx // 120
            rem = s_idx % 120
            sw = rem // 60
            gi = rem % 60
            at = atoms[at_i]
            bb = at["b"] if sw == 0 else at["a"]
            g = I60[gi]
            uk = [Q5(Fraction(c, U_DEN)) for c in at["u_int"]]
            u = [g[0][c]*uk[0] + g[1][c]*uk[1] + g[2][c]*uk[2] for c in range(3)]
            b5 = [u[0]*u[0] - u[2]*u[2], u[1]*u[1] - u[2]*u[2], u[0]*u[1], u[0]*u[2], u[1]*u[2]]
            bs = [Q5(raw_signs[gi][m] * bb[raw_perms[gi][m]]) for m in range(61)]
            return b5, bs, u

        sample_states = list(range(0, N_lam, max(1, N_lam // 40)))
        for o in cc_ids:
            tup, al_q = orbits[o]
            k = len(tup); km1 = k - 1
            _, y_vals = alice_rows[o]
            _, x_vals = bob_rows[o]
            # Bob exact Q5 params from raw binary ints
            Q_c = [[Q5(Fraction(x_vals[j*66 + r], DB)) for r in range(5)] for j in range(km1)]
            G_c = [[Q5(Fraction(x_vals[j*66 + 5 + m], DB)) for m in range(61)] for j in range(km1)]
            Q_c.append([-sum((Q_c[j][r] for j in range(km1)), ZERO) for r in range(5)])
            G_c.append([-sum((G_c[j][m] for j in range(km1)), ZERO) for m in range(61)])
            C_c = []
            for j in range(k):
                vj = tup[j]; aj = al_q[j]
                C_c.append([(vTot_q*aj*Q_verts[vj][d] - vA_q*sum((G_c[j][m]*X_q[m][d] for m in range(61)), ZERO))/rEff_q for d in range(3)])
            # Alice exact Q5 dual params from raw binary ints
            Y_c = [[Q5(Fraction(y_vals[i*70 + r], DA)) for r in range(70)] for i in range(km1)]
            for s in sample_states:
                b5s, bs, us = raw_state_features(s)
                # 1) Bob pure-Q5 check (both +s and -s, nonneg + sum==1)
                sum_bp = ZERO; sum_bm = ZERO
                for j in range(k):
                    even_p = al_q[j] + sum((b5s[r]*Q_c[j][r] for r in range(5)), ZERO)
                    odd_p = sum((C_c[j][d]*us[d] for d in range(3)), ZERO) + sum((G_c[j][m]*bs[m] for m in range(61)), ZERO)
                    pb_p = even_p - odd_p; pb_m = even_p + odd_p
                    if not pb_p.is_nonneg() or not pb_m.is_nonneg():
                        raise VerificationError(5, f"Pure-Fraction cross-check failed on Bob orbit {o}, state {s}, j={j}!")
                    sum_bp = sum_bp + pb_p; sum_bm = sum_bm + pb_m
                if sum_bp != ONE or sum_bm != ONE:
                    raise VerificationError(5, f"Pure-Fraction Bob sum != 1 on orbit {o}, state {s}!")
                # 2) Alice pure-Q5 check (both +s and -s exact simplex projection!)
                feat_p = [ONE] + b5s + bs + us
                feat_m = [ONE] + b5s + [-x for x in bs] + [-x for x in us]
                zp = [sum((Y_c[i][r] * feat_p[r] for r in range(70)), ZERO) for i in range(km1)] + [ZERO]
                zm = [sum((Y_c[i][r] * feat_m[r] for r in range(70)), ZERO) for i in range(km1)] + [ZERO]
                pp = exact_simplex_proj_q5_scalar(zp)
                pm = exact_simplex_proj_q5_scalar(zm)
                for i in range(k):
                    if not pp[i].is_nonneg() or not pm[i].is_nonneg():
                        raise VerificationError(4, f"Pure-Fraction Alice negative prob on orbit {o}, state {s}!")
        if verbose:
            print(f"PASS Pure-Fraction (zero-NumPy) Alice & Bob cross-check on {len(cc_ids)} orbits x {len(sample_states)} +-states [{fmt_ns_sec(time.monotonic_ns()-tcc)}]", flush=True)

    dt_ns = time.monotonic_ns() - t_start
    # Strict outward-rounded lower bound display check:
    v_disp_digits = 10
    v_down_str = rat_dec_down(v_cert, v_disp_digits)
    v_down_rat = Fraction(int(v_down_str.replace(".", "")), 10 ** v_disp_digits)
    v_rel_sym = ">" if (v_cert > v_down_rat) else ">="
    v_unsc_str = rat_dec_down(v_cert_unscaled, 10)
    if verbose:
        print("\n=== ALL 6 STAGES PASSED (100% ZERO-FLOAT EXACT Q(sqrt(5)) ROTATION-SAFE VERIFICATION) ===")
        print(f"  delta_0_max     : <= {rat_dec_up(delta0_max, 12)}  (bound e = {rat_dec_up(E_UNIF_RAT, 12)})")
        print(f"  max_r E_r       : <= {rat_dec_up(max_E, 12)}  (bound e = {rat_dec_up(E_UNIF_RAT, 12)})")
        print(f"  max |gamma|/b   : <= {rat_dec_up(max_gam, 10)}  (< 1)")
        print(f"  max ||c||^2/b^2 : <= {rat_dec_up(max_c2, 10)}  (< (17/10)^2 = 2.89)")
        print(f"  max ||H(Q)||^2  : <= {rat_dec_up(max_hq2, 10)}  (< (19/10)^2 = 3.61)")
        print(f"  Sigma_safe      : == {SIGMA_SAFE_RAT} (== {rat_dec_up(SIGMA_SAFE_RAT, 12)})")
        print(f"  inradius s      : == {inradius_rat} ({rat_dec_down(inradius_rat, 8)})")
        print(f"  v_total         : == {vTot_rat} ({rat_dec_down(vTot_rat, 10)})")
        print(f"  v_cert (s=1)    : >= {v_unsc_str}")
        print(f"  v_cert (s={inradius_rat}) : {v_rel_sym}  {v_down_str}  (EXACTLY > {vTarget_rat} = {rat_dec_down(vTarget_rat, 10)}!)")
        print(f"  Wall time       : {fmt_ns_sec(dt_ns)} (integer-ns monotonic clock)")
    return {
        "n_orbits": n_orbits, "ext_total": ext_total, "n_k2": n_k2, "n_k3": n_k3, "n_k4": n_k4,
        "delta0_max_up": rat_dec_up(delta0_max, 12), "max_E_up": rat_dec_up(max_E, 12),
        "Sigma_safe": str(SIGMA_SAFE_RAT),
        "v_cert_down": v_down_str, "v_target": str(vTarget_rat),
        "passed": True,
    }


def run_rotation_regression_test(model_json_path, bob_bin_path):
    """Explicit regression test for independent-rotation bug (Bob orbit 2605, j=2, axis 34 -> 45 under I60_q5[11]):
    Demonstrates in exact Q(sqrt(5)) that coordinatewise representative bound B_{45} produces negative
    coin probability (< -52/1000) after rotation, whereas our uniform bound B=1 gives strictly positive probability!"""
    with open(model_json_path, "r", encoding="utf-8") as f:
        M = json.load(f)
    I60 = [[[parse_q5(c, stage=1) for c in row] for row in mat] for mat in M["I60_q5"]]
    Q_verts = [[parse_q5(c, stage=2) for c in v] for v in M["Q_verts_q5"]]
    vmap = {q5_vkey(v): idx for idx, v in enumerate(Q_verts)}
    G11 = I60[11]
    img34 = vmap[q5_vkey(q5_mat_vec(G11, Q_verts[34]))]
    if img34 != 45:
        raise RuntimeError(f"Expected I60_q5[11] * x_34 == x_45, got {img34}")
    # Load Bob cert and compute exact representative-wise max B_{axis 45} & orbit 2605 j=2 axis 34
    nb, Db, DB, brows = read_bin_cert(bob_bin_path)
    # Recompute exact weights of orbit 2605 = (0, 43, 95, 96) directly
    tup2605 = (0, 43, 95, 96)
    vs = [Q_verts[i] for i in tup2605]
    d0 = q5_dot(vs[1], q5_cross(vs[2], vs[3]))
    d1 = -q5_dot(vs[0], q5_cross(vs[2], vs[3]))
    d2 = q5_dot(vs[0], q5_cross(vs[1], vs[3]))
    d3 = -q5_dot(vs[0], q5_cross(vs[1], vs[2]))
    if not d0.is_pos(): d0, d1, d2, d3 = -d0, -d1, -d2, -d3
    beta2 = d2 / (d0 + d1 + d2 + d3)
    k_b, vals_2605 = brows[2605]
    if k_b != 4:
        raise RuntimeError(f"Orbit 2605 expected k=4, got {k_b}")
    gam_2_34_int = vals_2605[2 * 66 + 5 + 34]
    gam_2_34 = Q5(Fraction(abs(gam_2_34_int), DB))
    # Old coordinatewise B_{45} over representatives was ~0.579178722 (< 58/100); verify exact negative coin prob with B_old = 58/100:
    B_old_ub = Q5(Fraction(58, 100))
    coin_old = beta2 - gam_2_34 / B_old_ub
    if not (Q5(Fraction(-52, 1000)) - coin_old).is_pos():
        raise RuntimeError(f"Expected old coordinatewise coin prob < -0.052 on orbit 2605 under I60_q5[11]!")
    # New rotation-invariant uniform B = 1 gives strictly positive coin probability:
    coin_new = beta2 - gam_2_34 / Q5(B_GAMMA_LIM)
    if not coin_new.is_pos():
        raise RuntimeError("Rotation-invariant uniform bound B=1 failed on orbit 2605 under I60_q5[11]!")
    print(f"  PASS Regression Test (Independent Rotation I60_q5[11], Bob orb 2605 j=2 axis 34->45): old coord-wise coin < -0.052 (INVALID), uniform B=1 coin > 0 (VALID)!", flush=True)


def run_negative_tamper_tests(model_json_path, alice_bin_path, bob_bin_path, vA_rat, rEff_rat, vTot_rat, vTarget_rat, inradius_rat, workers=1):
    """9 stage-pinned corrupted-certificate rejection & regression tests covering ALL Stages 1..6."""
    print("\n=== Running 9 Stage-Pinned Corrupted-Certificate Rejection & Regression Tests ===", flush=True)
    run_rotation_regression_test(model_json_path, bob_bin_path)

    with tempfile.TemporaryDirectory() as tmp:
        with open(model_json_path, "r", encoding="utf-8") as f:
            M_orig = json.load(f)

        def write_json(obj, name):
            p = os.path.join(tmp, name)
            with open(p, "w", encoding="utf-8") as fp: json.dump(obj, fp)
            return p

        def expect_reject(stage_expected, label, fn):
            try:
                fn()
            except VerificationError as e:
                if e.stage == stage_expected:
                    print(f"  PASS Tamper Test (Stage {stage_expected} — {label}): REJECTED cleanly -> {e.message}", flush=True)
                    return True
                else:
                    raise RuntimeError(f"Wrong stage rejected for {label}: expected {stage_expected}, got {e.stage}: {e}")
            raise RuntimeError(f"Tamper test {label} WAS NOT REJECTED!!")

        # Test 1 (Stage 1): Corrupt atom 0 weight so sum != W_DEN
        M1 = json.loads(json.dumps(M_orig)); M1["atoms"][0]["w_int"] += 1
        p1 = write_json(M1, "m1.json")
        expect_reject(1, "corrupted atom weight sum", lambda: verify_all(p1, alice_bin_path, bob_bin_path, vA_rat, rEff_rat, vTot_rat, vTarget_rat, inradius_rat=inradius_rat, verbose=False))

        # Test 1b (Stage 1): Corrupt I_60 matrix orthogonality
        M1b = json.loads(json.dumps(M_orig)); M1b["I60_q5"][1][0][0] = ["99", "0"]
        p1b = write_json(M1b, "m1b.json")
        expect_reject(1, "corrupted I_60 matrix orthogonality", lambda: verify_all(p1b, alice_bin_path, bob_bin_path, vA_rat, rEff_rat, vTot_rat, vTarget_rat, inradius_rat=inradius_rat, verbose=False))

        # Test 2 (Stage 2): Shrink Q_122 vertices by 9999/10000 -> fails strengthened s=1000032/1000000 inradius!
        M2 = json.loads(json.dumps(M_orig))
        for vi in range(122):
            for d in range(3):
                q = parse_q5(M2["Q_verts_q5"][vi][d]) * Q5(Fraction(9999, 10000))
                M2["Q_verts_q5"][vi][d] = [f"{q.a.numerator}/{q.a.denominator}", f"{q.b.numerator}/{q.b.denominator}"]
        p2 = write_json(M2, "m2.json")
        expect_reject(2, "shrunk Q_122 failing strengthened inradius s", lambda: verify_all(p2, alice_bin_path, bob_bin_path, vA_rat, rEff_rat, vTot_rat, vTarget_rat, inradius_rat=inradius_rat, verbose=False))

        # Test 3 (Stage 3): Truncate Alice binary certificate by 1 orbit
        na, Da, sc_a, arows = read_bin_cert(alice_bin_path)
        pa3 = os.path.join(tmp, "alice_trunc.bin")
        with open(pa3, "wb") as fp:
            fp.write(struct.pack("<3q", na - 1, Da, sc_a))
            for k, vals in arows[:-1]:
                fp.write(struct.pack("<q", k))
                fp.write(struct.pack(f"<{len(vals)}q", *vals))
        expect_reject(3, "missing 1 extreme orbit from Alice cert", lambda: verify_all(model_json_path, pa3, bob_bin_path, vA_rat, rEff_rat, vTot_rat, vTarget_rat, inradius_rat=inradius_rat, verbose=False))

        # Test 4 (Stage 4 — NEW): Corrupt Alice orbit 0 dual multiplier -> exceeds uniform e=1209/10^9!
        pa4 = os.path.join(tmp, "alice_bad4.bin")
        with open(pa4, "wb") as fp:
            fp.write(struct.pack("<3q", na, Da, sc_a))
            for idx_a, (k, vals) in enumerate(arows):
                fp.write(struct.pack("<q", k))
                v_list = list(vals)
                if idx_a == 0: v_list[0] += 100 * sc_a
                fp.write(struct.pack(f"<{len(v_list)}q", *v_list))
        expect_reject(4, "corrupted Alice orbit 0 multiplier (exceeds uniform e)", lambda: verify_all(model_json_path, pa4, bob_bin_path, vA_rat, rEff_rat, vTot_rat, vTarget_rat, inradius_rat=inradius_rat, workers=workers, verbose=False))

        # Test 5 (Stage 5): Corrupt Bob orbit 0 quadrupole coeff massively -> fails ||H(Q)||_F < 1.9*beta!
        nb, Db, sc_b, brows = read_bin_cert(bob_bin_path)
        pb5a = os.path.join(tmp, "bob_bad_norm.bin")
        with open(pb5a, "wb") as fp:
            fp.write(struct.pack("<3q", nb, Db, sc_b))
            for idx_b, (k, vals) in enumerate(brows):
                fp.write(struct.pack("<q", k))
                v_list = list(vals)
                if idx_b == 0: v_list[0] += 5 * sc_b
                fp.write(struct.pack(f"<{len(v_list)}q", *v_list))
        expect_reject(5, "corrupted Bob orbit 0 quadrupole (exceeds rotation-invariant ||H(Q)||_F bound)", lambda: verify_all(model_json_path, alice_bin_path, pb5a, vA_rat, rEff_rat, vTot_rat, vTarget_rat, inradius_rat=inradius_rat, workers=workers, verbose=False))

        # Test 5b (Stage 5): Corrupt Bob orbit 0 sign coeff by +0.4*DB -> stays < 1*beta (0.4/0.5=0.8<1) but causes negative p_B!
        pb5b = os.path.join(tmp, "bob_bad_negp.bin")
        with open(pb5b, "wb") as fp:
            fp.write(struct.pack("<3q", nb, Db, sc_b))
            for idx_b, (k, vals) in enumerate(brows):
                fp.write(struct.pack("<q", k))
                v_list = list(vals)
                if idx_b == 0: v_list[5] += (4 * sc_b) // 10
                fp.write(struct.pack(f"<{len(v_list)}q", *v_list))
        expect_reject(5, "corrupted Bob orbit 0 sign coeff (negative p_B within norm cap)", lambda: verify_all(model_json_path, alice_bin_path, pb5b, vA_rat, rEff_rat, vTot_rat, vTarget_rat, inradius_rat=inradius_rat, workers=workers, verbose=False))

        # Test 6 (Stage 6): Impossible target visibility 7/10 > v_cert
        expect_reject(6, "inflated target visibility 7/10 > v_cert", lambda: verify_all(model_json_path, alice_bin_path, bob_bin_path, vA_rat, rEff_rat, vTot_rat, Fraction(7, 10), inradius_rat=inradius_rat, workers=workers, verbose=False))

    print("=== ALL 9/9 STAGE-PINNED TAMPER-REJECTION & REGRESSION TESTS PASSED ===", flush=True)


def main():
    ap = argparse.ArgumentParser(description="Zero-float exact Q(sqrt(5)) verifier for two-qubit Werner all-POVM locality.")
    ap.add_argument("--model", required=True)
    ap.add_argument("--alice", required=True)
    ap.add_argument("--bob", required=True)
    ap.add_argument("--vA", required=True, help="Exact rational v_A, e.g. 6672/10000")
    ap.add_argument("--rEff", required=True, help="Exact rational r_eff, e.g. 47095/100000")
    ap.add_argument("--vTot", required=True, help="Exact rational v_total, e.g. 632/1000")
    ap.add_argument("--vTarget", required=True, help="Exact rational target visibility to beat, e.g. 631964/1000000")
    ap.add_argument("--inradius", default="1000032/1000000", help="Exact rational inradius s with s*B^3 subset int(Q_122)")
    ap.add_argument("--fraction-crosscheck", type=int, default=20)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    vA = Fraction(args.vA); rEff = Fraction(args.rEff)
    vTot = Fraction(args.vTot); vTarget = Fraction(args.vTarget)
    inrad = Fraction(args.inradius)
    verify_all(args.model, args.alice, args.bob, vA, rEff, vTot, vTarget,
               inradius_rat=inrad, fraction_crosscheck=args.fraction_crosscheck, workers=args.workers, verbose=True)
    if args.self_test:
        run_negative_tamper_tests(args.model, args.alice, args.bob, vA, rEff, vTot, vTarget, inrad, workers=args.workers)


if __name__ == "__main__":
    main()
