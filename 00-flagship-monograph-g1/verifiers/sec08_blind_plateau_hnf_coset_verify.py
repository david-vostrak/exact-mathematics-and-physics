#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák
"""
sec08_blind_plateau_hnf_coset_verify.py -- Exact-(Z, Q) Blind Multi-Band Difference-Plateau HNF & Coset Verifier (Section 8).

Exact integer/Fraction implementation with inline AST self-audit:
  - 0 floats, 0 float(), 0 ast.Div (/), 0 transcendentals.
  - Zero sublattice metadata leakage into blind routines (all inputs hash-shuffled
    via deterministic pure-integer SplitMix64).

Blind Benchmark Matrix (13 shuffled instances + deletion sweeps + quotient audits):
  1.  BW_16-Sumset-33 (N = 142,593)
  2A. BW_16^(50%-del) + B_33 (shared 50%-deleted core sumset, N = 71,280)
  2B. BW_16^(50%-ind-del) + B_33 (independent 50% deletion per coset)
  3.  BW_16 + Random_33_NoCollisions (33 collision-free Sidon shifts mod BW_16)
  4.  BW_16-Dense-AP33 (B = {0, e_1, ..., 32 e_1})
  5A. BW_32-Spiked (N = 146,945, D_covol = 2^32)
  5B. BW_32 + B_9 (N = 1,321,929, D_covol = 2^32)
  6A. BW_16 + Cube_6 (|Q| = 64, N = 276,544)
  6B. BW_16 + Q_tri137 (|Q| = 137, competing rank-15 clique)
  6C. (E_8 U M(E_8)) + B_5 and (E_8 U M(E_8)) + B_17
  6D. Independent deletion-threshold sweep on BW_16^(p-del) + B_33 (p = 1/2, 1/4, 1/8, 1/16)
  6E. Exact quotient group structure (Z^16/BW_16, Z^8/E_8) and parity-mesh h_0 check
"""

import ast
from fractions import Fraction
import gc
import hashlib
from itertools import product
from math import gcd, isqrt
import os
import random
import sys
import time

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")


# ==============================================================================
# PURE-(Z, Q) EXACT RATIONAL HELPERS & SELF-AUDIT
# ==============================================================================

def qdiv(a, b) -> Fraction:
    fa = Fraction(a)
    fb = Fraction(b)
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def fmt_dec(val: Fraction, digits: int = 4) -> str:
    neg = val < 0
    if neg:
        val = -val
    scale = 10 ** digits
    scaled = (val.numerator * scale + val.denominator // 2) // val.denominator
    whole = scaled // scale
    frac = scaled % scale
    s = f"{whole}.{frac:0{digits}d}" if digits > 0 else f"{whole}"
    return f"-{s}" if neg else s


def ast_exact_arithmetic_self_audit(filepath: str) -> None:
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    bad = []
    banned_calls = {"float", "pow", "log", "log2", "log10", "exp", "sqrt", "sin", "cos", "pi"}
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad.append(f"ast.Div at line {node.lineno}")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            bad.append(f"ast.AugAssign(Div) at line {node.lineno}")
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            bad.append(f"float literal {node.value!r} at line {node.lineno}")
        elif isinstance(node, ast.Call):
            fn = node.func
            name = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else None)
            if name in banned_calls:
                bad.append(f"banned call {name}() at line {node.lineno}")
    if bad:
        raise AssertionError("Exact-arithmetic AST check failed: " + "; ".join(bad))


def sha256_file(filepath: str) -> str:
    h = hashlib.sha256()
    with open(filepath, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest().upper()


# ==============================================================================
# PURE-Z UPPER-TRIANGULAR INCREMENTAL HNF, PACKING, & CANONICAL HASH SHUFFLE
# ==============================================================================

def hnf_insert(H: list, vec: tuple[int, ...]) -> bool:
    """Insert integer vector into r x r upper-triangular HNF basis H in-place."""
    r = len(vec)
    v = list(vec)
    changed = False
    for i in range(r):
        vi = v[i]
        if vi == 0:
            continue
        if H[i] is None:
            if vi < 0:
                v = [-x for x in v]
            H[i] = v
            changed = True
            break
        hi = H[i]
        hii = hi[i]
        if vi % hii == 0:
            q = vi // hii
            for c in range(i, r):
                v[c] -= q * hi[c]
        else:
            a, b = hii, vi
            x0, x1, y0, y1 = 1, 0, 0, 1
            while b:
                qe, a, b = a // b, b, a % b
                x0, x1 = x1, x0 - qe * x1
                y0, y1 = y1, y0 - qe * y1
            if a < 0:
                a, x0, y0 = -a, -x0, -y0
            m1, m2 = hii // a, vi // a
            H[i] = [x0 * hi[c] + y0 * v[c] for c in range(r)]
            v = [m1 * v[c] - m2 * hi[c] for c in range(r)]
            changed = True
    if changed:
        for i in range(r - 1, -1, -1):
            if H[i] is None:
                continue
            for j in range(i + 1, r):
                if H[j] is not None and (H[i][j] < 0 or H[i][j] >= H[j][j]):
                    q = H[i][j] // H[j][j]
                    for c in range(j, r):
                        H[i][c] -= q * H[j][c]
    return changed


def hnf_rank(H: list) -> int:
    return sum(1 for row in H if row is not None)


def hnf_det(H: list) -> int:
    det = 1
    for i, row in enumerate(H):
        if row is None:
            return 0
        det *= row[i]
    return det


def hnf_key(H: list) -> tuple:
    return tuple(tuple(row) if row is not None else () for row in H)


def in_hnf(H: list, vec: tuple[int, ...]) -> bool:
    """Exact triangular membership test: vec in Lattice(H)."""
    r = len(vec)
    v = list(vec)
    for i in range(r):
        vi = v[i]
        if vi:
            hi = H[i]
            if hi is None or vi % hi[i] != 0:
                return False
            q = vi // hi[i]
            for c in range(i, r):
                v[c] -= q * hi[c]
    return True


def build_hnf(vecs: list[tuple[int, ...]], r: int) -> tuple[int, int, list]:
    H = [None] * r
    for v in vecs:
        if any(v) and not in_hnf(H, v):
            hnf_insert(H, v)
    return hnf_rank(H), hnf_det(H), H


def check_shifted_full_rank(pts_c: list[tuple[int, ...]], r: int) -> bool:
    """Exact check whether pts_c - pts_c[0] spans rank r (early exit as soon as rk == r)."""
    if len(pts_c) <= r:
        return False
    anc = pts_c[0]
    H = [None] * r
    for p in pts_c[1:]:
        v = tuple(p[c] - anc[c] for c in range(r))
        if any(v) and not in_hnf(H, v):
            hnf_insert(H, v)
            if hnf_rank(H) == r:
                return True
    return False


def pack_vectors(pts: list[tuple[int, ...]]) -> tuple[int, list[int], list[int]]:
    """Exact linear integer packing sum_i x_i * B^i (zero carry overflow on differences)."""
    max_abs = 0
    for p in pts:
        mx = max(p)
        mn = -min(p)
        if mx > max_abs:
            max_abs = mx
        if mn > max_abs:
            max_abs = mn
    base = 4 * max_abs + 4
    r = len(pts[0])
    pows = [1] * r
    for i in range(1, r):
        pows[i] = pows[i - 1] * base
    pows_t = tuple(pows)
    packed = [sum(a * b for a, b in zip(p, pows_t)) for p in pts]
    return base, pows, packed


def unpack_vector(val: int, base: int, r: int) -> tuple[int, ...]:
    """Exact inverse of pack_vectors for points and pairwise differences (|coord| < base//2)."""
    half = base // 2
    out = [0] * r
    x = val
    for i in range(r):
        rem = x % base
        if rem >= half:
            rem -= base
        out[i] = rem
        x = (x - rem) // base
    return tuple(out)


def mix64_fold(x: int) -> int:
    """Pure-integer 64-bit SplitMix hash over arbitrary-width signed integer."""
    m64 = 0xFFFFFFFFFFFFFFFF
    u = (-x) ^ 0xA5A5A5A5A5A5A5A5 if x < 0 else x
    z = (0x517CC1B727220A95 ^ (u & m64) ^ ((u >> 64) & m64) ^ ((u >> 128) & m64)) & m64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & m64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & m64
    return z ^ (z >> 31)


def hash_shuffle_pts(pts: list[tuple[int, ...]]):
    """Canonical order-invariant hash permutation of integer vectors (0 floats, 0 random)."""
    base, pows, packed = pack_vectors(pts)
    n_pts = len(pts)
    order = sorted(range(n_pts), key=lambda i: (mix64_fold(packed[i]), packed[i]))
    s_pts = [pts[i] for i in order]
    s_packed = [packed[i] for i in order]
    return s_pts, base, pows, s_packed, set(s_packed)


def primitive_ray(vec: tuple[int, ...]) -> tuple[int, ...]:
    """Canonical primitive ray direction (+/- normalized, zero ast.Div)."""
    g = 0
    sgn = 1
    first_seen = False
    for v in vec:
        if v != 0:
            if not first_seen:
                sgn = -1 if v < 0 else 1
                first_seen = True
            g = gcd(g, -v if v < 0 else v)
    if g == 0:
        return vec
    return tuple((sgn * v) // g for v in vec)


# ==============================================================================
# EXACT MOD-DELTA COSET BUCKETING & VALIDATION
# ==============================================================================

def coset_partition_validate(
    H: list,
    s_pts: list[tuple[int, ...]],
    r: int,
    plateau_vecs: list[tuple[int, ...]] | None = None,
    ap_shifts: list[tuple[int, ...]] | None = None,
    keep_points: bool = True,
) -> dict:
    """
    Exact quotient bucketing X mod Lattice(H).
    Classifies dense full-rank cosets (size >= max(r+2, max_c//4) and shifted rank == r)
    and verifies coverage > N/2. Also checks plateau/AP-separation consistency.
    """
    rk = hnf_rank(H)
    det_val = hnf_det(H)
    if rk < r or det_val <= 0:
        return {
            "ok": False,
            "det": 0,
            "k": 0,
            "dense_mass": 0,
            "plateau_hits": 0,
            "plateau_total": 0,
            "score": (Fraction(0), 0, 0, 0),
            "coset_counts": {},
            "dense_cosets": {},
            "spikes": [],
        }

    diag = [H[i][i] for i in range(r)]
    tails = [[(c, H[i][c]) for c in range(i, r) if H[i][c] != 0] for i in range(r)]
    coset_buckets: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    for p in s_pts:
        v = list(p)
        for i in range(r):
            vi = v[i]
            di = diag[i]
            if vi < 0 or vi >= di:
                q = vi // di
                for c, h_ic in tails[i]:
                    v[c] -= q * h_ic
        rep = tuple(v)
        bkt = coset_buckets.get(rep)
        if bkt is None:
            coset_buckets[rep] = [p]
        else:
            bkt.append(p)

    n_pts = len(s_pts)
    max_c = max(len(pts_c) for pts_c in coset_buckets.values()) if coset_buckets else 0
    dense_thresh = max(r + 2, max_c // 4)
    dense_cosets: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    coset_counts: dict[tuple[int, ...], int] = {}
    dense_mass = 0
    spikes: list[tuple[int, ...]] = []
    for rep, pts_c in coset_buckets.items():
        if len(pts_c) >= dense_thresh and check_shifted_full_rank(pts_c, r):
            coset_counts[rep] = len(pts_c)
            dense_mass += len(pts_c)
            if keep_points:
                dense_cosets[rep] = pts_c
        else:
            if keep_points:
                spikes.extend(pts_c)

    k_cosets = len(coset_counts)
    # Guard against degenerate over-splitting when k >= N // (2*r)
    ok = k_cosets >= 1 and (2 * dense_mass > n_pts) and (k_cosets * (2 * r) <= n_pts)

    p_hits = 0
    p_tot = 0
    p_ok = 1
    if ap_shifts:
        # When a rank-deficient top shift band (0 < rk < r) exists, prefer sublattices
        # that keep those AP/cube shift directions OUTSIDE H rather than merging them!
        p_ok = 1 if any(not in_hnf(H, sh) for sh in ap_shifts) else 0
    elif plateau_vecs:
        p_tot = len(plateau_vecs)
        for pv in plateau_vecs:
            if in_hnf(H, pv):
                p_hits += 1
        # A genuine sublattice should capture >= 75% of the giant plateau component
        p_ok = 1 if (4 * p_hits >= 3 * p_tot) else 0

    if ok:
        # Primary: covolume-to-coset ratio det / k = 1 / quotient_density
        # Tie-break: AP-separation / plateau consistency, then coarsest (-k_cosets, blocks fake index-2/4 splits!), then dense_mass
        score = (qdiv(det_val, k_cosets), p_ok, -k_cosets, dense_mass)
    else:
        score = (Fraction(0), 0, 0, 0)

    return {
        "ok": ok,
        "det": det_val,
        "k": k_cosets,
        "dense_mass": dense_mass,
        "plateau_hits": p_hits,
        "plateau_total": p_tot,
        "score": score,
        "coset_counts": coset_counts,
        "dense_cosets": dense_cosets,
        "spikes": spikes,
    }


# ==============================================================================
# BLIND MULTI-BAND DIFFERENCE-PLATEAU HNF + MOD-DELTA COSET DECOMPOSITION ENGINE
# ==============================================================================

def _mine_anchor_differences(
    s_packed: list[int],
    pset: set[int],
    base: int,
    r: int,
) -> tuple[list[tuple[int, int, tuple[int, ...]]], int]:
    """
    Two-stage blind anchor-difference screening (0 deletion squaring, pure Z):
      Stage 1: Hash-uniform anchors a_i against scan pool U and probe set P_i.
               Since u + (p_j - a_i) in X <=> p_j - (a_i - u) in X, each d = a_i - u
               with normalized density alpha has hit probability 1 - (1 - alpha)^{s_1}.
      Stage 2: Score ray-diverse surviving candidates against fixed probe set W_chk.
    """
    n_pts = len(s_packed)
    if n_pts <= 4000:
        n_anc = min(n_pts, 8)
        m_u = n_pts
        s_1 = min(n_pts, 48)
        m_chk = n_pts
    elif n_pts <= 200000:
        n_anc = 4
        m_u = min(n_pts, 80000)
        s_1 = 24
        m_chk = 2048
    elif n_pts <= 650000:
        n_anc = 4
        m_u = min(n_pts, 100000)
        s_1 = 28
        m_chk = 2048
    else:
        # Very large N (e.g., BW32 + B_9 with N = 1,321,929)
        n_anc = 3
        m_u = min(n_pts, 90000)
        s_1 = 48
        m_chk = 2048

    u_pk = s_packed[:m_u]
    dp_hits: dict[int, int] = {}

    for ai in range(n_anc):
        a_pk = s_packed[ai]
        p_start = n_anc + ai * s_1
        p_end = min(n_pts, p_start + s_1)
        if p_end <= p_start:
            p_start = 0
            p_end = min(n_pts, s_1)
        deltas = [s_packed[j] - a_pk for j in range(p_start, p_end) if s_packed[j] != a_pk]
        hit_u: dict[int, int] = {}
        for dl in deltas:
            for u in u_pk:
                if (u + dl) in pset:
                    hit_u[u] = hit_u.get(u, 0) + 1
        for u, cnt in hit_u.items():
            dp = a_pk - u
            if dp == 0:
                continue
            # Canonicalize sign (+/- dp have identical frequency in X - X)
            if dp < 0:
                dp = -dp
            prev = dp_hits.get(dp, 0)
            if cnt > prev:
                dp_hits[dp] = cnt

    # Sort Stage-1 survivors by hit count descending and apply ray-diversity cap
    stage1_sorted = sorted(dp_hits.items(), key=lambda kv: (-kv[1], kv[0]))
    cand_dps: list[tuple[int, tuple[int, ...]]] = []
    seen_dp: set[int] = set()
    ray_cnt: dict[tuple[int, ...], int] = {}

    # Keep top 20 raw survivors (preserves dense 1D AP detection for top-band rank check)
    for dp, _ in stage1_sorted[:20]:
        vec = unpack_vector(dp, base, r)
        cand_dps.append((dp, vec))
        seen_dp.add(dp)
        ray = primitive_ray(vec)
        ray_cnt[ray] = ray_cnt.get(ray, 0) + 1

    # Keep up to 360 ray-diverse survivors (<= 2 per primitive ray)
    cap_diverse = 360 if n_pts <= 300000 else 300
    for dp, _ in stage1_sorted:
        if len(cand_dps) >= cap_diverse:
            break
        if dp in seen_dp:
            continue
        vec = unpack_vector(dp, base, r)
        ray = primitive_ray(vec)
        rc = ray_cnt.get(ray, 0)
        if rc < 2:
            ray_cnt[ray] = rc + 1
            seen_dp.add(dp)
            cand_dps.append((dp, vec))

    # Stage 2: Exact empirical frequency over W_chk
    w_chk = s_packed[:m_chk]
    scored: list[tuple[int, int, tuple[int, ...]]] = []
    for dp, vec in cand_dps:
        cnt = 0
        for pw in w_chk:
            if (pw - dp) in pset:
                cnt += 1
        if cnt >= 2:
            scored.append((cnt, dp, vec))
    scored.sort(key=lambda t: (-t[0], t[1]))
    return scored, m_chk


def _band_graph_extractors(
    band_items: list[tuple[int, int, tuple[int, ...]]],
    r: int,
) -> tuple[list[list], list[tuple[int, ...]]]:
    """
    Given candidate differences in a frequency band, build the band-internal additive
    difference graph G(B): edge (d1, d2) iff (d1 - d2) or (d1 + d2) lies in B.
    Returns (list of full-rank candidate HNFs, largest coherent plateau vector list).
    """
    cands: list[list] = []
    m = len(band_items)
    if m < r:
        return cands, []

    # Full band HNF
    rk_all, _, H_all = build_hnf([t[2] for t in band_items], r)
    if rk_all == r:
        cands.append(H_all)

    # Band-internal additive graph G(B) (cap at 320 items for O(m^2) speed)
    items = band_items[:320]
    m2 = len(items)
    dp_set: set[int] = set()
    for _, dp, _ in items:
        dp_set.add(dp)
        dp_set.add(-dp)

    adj: list[list[int]] = [[] for _ in range(m2)]
    for i in range(m2):
        dpi = items[i][1]
        for j in range(i + 1, m2):
            dpj = items[j][1]
            if (dpi - dpj) in dp_set or (dpi + dpj) in dp_set:
                adj[i].append(j)
                adj[j].append(i)

    degs = [len(adj[i]) for i in range(m2)]
    max_deg = max(degs) if degs else 0
    best_plateau: list[tuple[int, ...]] = []

    if max_deg >= 1:
        # 1. Connected components of G(B) with size >= r (crushes BW16-Sumset-33 & BW32 + B_9!)
        visited = [False] * m2
        comps: list[list[int]] = []
        for i in range(m2):
            if not visited[i] and degs[i] >= 1:
                comp = []
                stack = [i]
                visited[i] = True
                while stack:
                    cur = stack.pop()
                    comp.append(cur)
                    for nb in adj[cur]:
                        if not visited[nb]:
                            visited[nb] = True
                            stack.append(nb)
                if len(comp) >= r:
                    comps.append(comp)
        comps.sort(key=len, reverse=True)
        for comp in comps[:4]:
            vecs = [items[idx][2] for idx in comp]
            rk_c, _, H_c = build_hnf(vecs, r)
            if rk_c == r:
                cands.append(H_c)
                if len(vecs) > len(best_plateau):
                    best_plateau = vecs

        # 2. High-triangle core filter (tri >= max(2, max_deg // 3))
        if max_deg >= 4:
            for thr in (max(2, max_deg // 3), max(2, max_deg // 2)):
                core_vecs = [items[i][2] for i in range(m2) if degs[i] >= thr]
                if len(core_vecs) >= r:
                    rk_t, _, H_t = build_hnf(core_vecs, r)
                    if rk_t == r:
                        cands.append(H_t)
                        if len(core_vecs) > len(best_plateau):
                            best_plateau = core_vecs

        # 3. Ego-neighborhood clusters N_B(d_*) for top-degree seeds (separates E_8 U M(E_8)!)
        order_deg = sorted(range(m2), key=lambda i: (-degs[i], i))
        used_seeds: set[int] = set()
        ego_tried = 0
        for s_idx in order_deg:
            if degs[s_idx] < r - 1:
                break
            if s_idx in used_seeds:
                continue
            ego = [items[s_idx][2]] + [items[nb][2] for nb in adj[s_idx]]
            rk_e, _, H_e = build_hnf(ego, r)
            if rk_e == r:
                cands.append(H_e)
                ego_tried += 1
                used_seeds.add(s_idx)
                for nb in adj[s_idx]:
                    used_seeds.add(nb)
                if ego_tried >= 4:
                    break

    return cands, best_plateau


def _boundary_slice_extractors(
    scored: list[tuple[int, int, tuple[int, ...]]],
    s_pts: list[tuple[int, ...]],
    s_packed: list[int],
    m_chk: int,
    r: int,
) -> tuple[list[list], list[tuple[int, ...]]]:
    """
    When the top frequency band has 0 < rank < r (e.g. BW16-Dense-AP33 rk=1,
    BW16 + Cube6 rk=6, BW32 + B_9 rk=4), iteratively peel boundary faces
    X_{j+1} = X_j \\ (X_j - t_j) without deletion squaring to isolate a single coset!
    Returns (candidate HNFs, detected rank-deficient top shift basis).
    """
    cands: list[list] = []
    detected_shifts: list[tuple[int, ...]] = []
    if not scored:
        return cands, detected_shifts
    f_max = scored[0][0]
    if f_max * 10 < m_chk:
        return cands, detected_shifts

    for frac_num, frac_den in ((3, 4), (1, 2)):
        top_vecs = [t for t in scored if t[0] * frac_den >= f_max * frac_num]
        rk_top, _, _ = build_hnf([t[2] for t in top_vecs], r)
        if not (0 < rk_top < r):
            continue
        # Select maximal linearly independent shift vectors from top_vecs
        basis_shifts: list[tuple[int, tuple[int, ...]]] = []
        H_sh = [None] * r
        prev_rk = 0
        for _, dp, vec in top_vecs:
            if not in_hnf(H_sh, vec):
                hnf_insert(H_sh, vec)
                new_rk = hnf_rank(H_sh)
                if new_rk > prev_rk:
                    prev_rk = new_rk
                    basis_shifts.append((dp, vec))
                    if prev_rk == rk_top:
                        break
        if not detected_shifts:
            detected_shifts = [vec for _, vec in basis_shifts]
        # Iteratively take boundary slice X \ (X - t) (capped at <= 8 shifts)
        cur_pts = s_pts
        cur_pk = s_packed
        cur_set = set(cur_pk)
        for dp_sh, _ in basis_shifts[:8]:
            # Check both +dp_sh and -dp_sh, pick the non-empty smaller boundary face
            b_pos_pts = []
            b_pos_pk = []
            for idx in range(len(cur_pk)):
                pk = cur_pk[idx]
                if (pk + dp_sh) not in cur_set:
                    b_pos_pts.append(cur_pts[idx])
                    b_pos_pk.append(pk)
            if len(b_pos_pts) < r + 2 or len(b_pos_pts) * 3 > 2 * len(cur_pts):
                # Try reverse direction if forward didn't shrink cleanly
                b_neg_pts = []
                b_neg_pk = []
                for idx in range(len(cur_pk)):
                    pk = cur_pk[idx]
                    if (pk - dp_sh) not in cur_set:
                        b_neg_pts.append(cur_pts[idx])
                        b_neg_pk.append(pk)
                if r + 2 <= len(b_neg_pts) < len(b_pos_pts):
                    b_pos_pts, b_pos_pk = b_neg_pts, b_neg_pk
            if r + 2 <= len(b_pos_pts) and len(b_pos_pts) * 10 <= 9 * len(cur_pts):
                cur_pts = b_pos_pts
                cur_pk = b_pos_pk
                cur_set = set(cur_pk)
                # Try HNF on shifted boundary face at each step
                anc = cur_pts[0]
                sh_z = [tuple(p[c] - anc[c] for c in range(r)) for p in cur_pts[: min(len(cur_pts), 1024)]]
                rk_b, _, H_b = build_hnf(sh_z, r)
                if rk_b == r:
                    cands.append(H_b)
            else:
                break
    return cands, detected_shifts


def blind_plateau_hnf_decompose(pts: list[tuple[int, ...]]) -> dict:
    """
    100% BLIND (ZERO-ORACLE) Multi-Band Difference-Plateau HNF + Mod-Delta Coset Decomposition.
    Receives ONLY raw integer vectors pts in Z^r.
    """
    t0 = time.monotonic_ns()
    n_pts = len(pts)
    r = len(pts[0])
    s_pts, base, _, s_packed, pset = hash_shuffle_pts(pts)

    # Step 1: Mine & score differences across all density bands
    scored, m_chk = _mine_anchor_differences(s_packed, pset, base, r)

    # Step 2: Generate candidate full-rank HNFs across multi-resolution bands & graph extractors
    cands_H: list[list] = []
    giant_plateau: list[tuple[int, ...]] = []

    # 2A. Dyadic density bands (2^{-j}, 2^{-j+1}] * m_chk
    for j in range(1, 11):
        lo = m_chk >> j
        hi = m_chk >> (j - 1)
        band = [t for t in scored if lo < t[0] <= hi]
        if len(band) >= r:
            b_cands, b_plat = _band_graph_extractors(band, r)
            cands_H.extend(b_cands)
            if len(b_plat) > len(giant_plateau):
                giant_plateau = b_plat

    # 2B. Sub-octave narrow plateau windows [lo_num/lo_den, hi_num/hi_den] around frequency clusters
    #     (separates tightly spaced tiers like 9,306 vs 8,642 vs 12,963!)
    if len(scored) >= r:
        # Global additive graph on top ray-diverse list (stripping any extreme > 4x spikes)
        g_cands, g_plat = _band_graph_extractors(scored, r)
        cands_H.extend(g_cands)
        if len(g_plat) > len(giant_plateau):
            giant_plateau = g_plat

        # Sliding narrow bands over sorted frequencies (width ~ 1.25x and 1.15x)
        stride = max(1, len(scored) // 18)
        tried_anchors: set[int] = set()
        for idx in range(0, len(scored), stride):
            f_anc = scored[idx][0]
            if f_anc in tried_anchors or f_anc < 2:
                continue
            tried_anchors.add(f_anc)
            for num_lo, num_hi, den in ((85, 115, 100), (75, 125, 100)):
                band = [t for t in scored if f_anc * num_lo <= t[0] * den <= f_anc * num_hi]
                if len(band) >= r:
                    b_cands, b_plat = _band_graph_extractors(band, r)
                    cands_H.extend(b_cands)
                    if len(b_plat) > len(giant_plateau):
                        giant_plateau = b_plat

    # 2C. Rank-deficient top-band boundary slice peeling (BW16-Dense-AP33, BW16 + Cube6, BW32 + B_9)
    b_cands, ap_shifts = _boundary_slice_extractors(scored, s_pts, s_packed, m_chk, r)
    cands_H.extend(b_cands)

    # Always include trivial ambient Z^r baseline so fallback is well-defined
    H_id = [[1 if i == j else 0 for j in range(r)] for i in range(r)]
    cands_H.append(H_id)

    # Deduplicate candidate HNFs
    uniq_H: list[list] = []
    seen_keys: set[tuple] = set()
    for H_c in cands_H:
        if hnf_rank(H_c) < r:
            continue
        kh = hnf_key(H_c)
        if kh not in seen_keys:
            seen_keys.add(kh)
            uniq_H.append(H_c)

    # Step 3: Fast screening on hash-uniform sample for huge N, then exact full-dataset validation on top 4
    use_sample = n_pts > 40000
    eval_pts = s_pts[:16384] if use_sample else s_pts

    ranked_cands: list[tuple[tuple, list, dict]] = []
    for H_c in uniq_H:
        val_c = coset_partition_validate(
            H_c, eval_pts, r, plateau_vecs=giant_plateau, ap_shifts=ap_shifts, keep_points=(not use_sample)
        )
        if val_c["ok"]:
            ranked_cands.append((val_c["score"], H_c, val_c))

    ranked_cands.sort(key=lambda item: item[0], reverse=True)

    if use_sample and ranked_cands:
        best_H = H_id
        best_val = None
        top_ratio = ranked_cands[0][0][0]
        # Only run full-dataset bucketing on top candidates within 2x of best det/k
        top_eval = [item for item in ranked_cands[:3] if item[0][0] * 2 >= top_ratio]
        for _, H_c, _ in top_eval:
            full_val = coset_partition_validate(
                H_c, s_pts, r, plateau_vecs=giant_plateau, ap_shifts=ap_shifts, keep_points=True
            )
            if best_val is None or (full_val["ok"] and full_val["score"] > best_val["score"]):
                best_H = H_c
                best_val = full_val
    elif ranked_cands:
        best_H = ranked_cands[0][1]
        best_val = ranked_cands[0][2]
    else:
        best_H = H_id
        best_val = coset_partition_validate(
            H_id, s_pts, r, plateau_vecs=giant_plateau, ap_shifts=ap_shifts, keep_points=True
        )

    # Step 4: Smallest-coset HNF refinement (splits any accidental order-2 coset merger)
    if best_val is not None and best_val["ok"] and best_val["k"] >= 2:
        dc = best_val["dense_cosets"]
        if dc:
            sizes = [len(v) for v in dc.values()]
            if 2 * max(sizes) >= 3 * min(sizes):
                c_small = min(dc.values(), key=len)
                anc_s = c_small[0]
                sh_z = [tuple(p[c] - anc_s[c] for c in range(r)) for p in c_small[: min(len(c_small), 1024)]]
                rk_s, _, H_s = build_hnf(sh_z, r)
                if rk_s == r and hnf_key(H_s) not in seen_keys:
                    v_s = coset_partition_validate(
                        H_s, s_pts, r, plateau_vecs=giant_plateau, ap_shifts=ap_shifts, keep_points=True
                    )
                    if v_s["ok"] and v_s["score"] > best_val["score"]:
                        best_H = H_s
                        best_val = v_s

    dt_ms = (time.monotonic_ns() - t0) // 1000000
    return {
        "H": best_H,
        "det": best_val["det"] if best_val else 1,
        "k_cosets": best_val["k"] if best_val else 0,
        "dense_mass": best_val["dense_mass"] if best_val else 0,
        "n_pts": n_pts,
        "coset_counts": best_val["coset_counts"] if best_val else {},
        "dense_cosets": best_val["dense_cosets"] if best_val else {},
        "spikes": best_val["spikes"] if best_val else [],
        "n_cands_tested": len(uniq_H),
        "n_diffs_scored": len(scored),
        "plateau_size": len(giant_plateau),
        "ms": dt_ms,
    }


# ==============================================================================
# EXACT PURE-Q COVARIANCE, LDLT, GRAM-LLL, & FINCKE-POHST E_OPT/N VERIFIER
# ==============================================================================

def dot_metric(u: list[Fraction], G: list[list[Fraction]], v: list[Fraction]) -> Fraction:
    d = len(u)
    tot = Fraction(0)
    for i in range(d):
        ui = u[i]
        if ui == 0:
            continue
        row = G[i]
        s = Fraction(0)
        for j in range(d):
            if v[j] != 0:
                s += row[j] * v[j]
        tot += ui * s
    return tot


def mat_inv_frac(A: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    M = [list(A[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r_i in range(col, n):
            if M[r_i][col] != 0:
                piv = r_i
                break
        if piv < 0:
            raise ValueError("Singular matrix")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        inv_p = qdiv(1, M[col][col])
        M[col] = [x * inv_p for x in M[col]]
        for r_i in range(n):
            if r_i != col and M[r_i][col] != 0:
                fac = M[r_i][col]
                M[r_i] = [M[r_i][j] - fac * M[col][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def exact_centered_cov(pts: list[tuple[int, ...]]) -> tuple[list[Fraction], list[list[Fraction]]]:
    n = len(pts)
    d = len(pts[0])
    sums = [0] * d
    for p in pts:
        for i in range(d):
            sums[i] += p[i]
    means = [qdiv(sums[i], n) for i in range(d)]
    gram = [[0] * d for _ in range(d)]
    for p in pts:
        for i in range(d):
            pi = p[i]
            if pi == 0:
                continue
            for j in range(i, d):
                gram[i][j] += pi * p[j]
    cov = [[Fraction(0)] * d for _ in range(d)]
    for i in range(d):
        for j in range(i, d):
            v = qdiv(gram[i][j], n) - means[i] * means[j]
            cov[i][j] = v
            cov[j][i] = v
    return means, cov


def exact_ldlt_lower(G: list[list[Fraction]]) -> tuple[list[list[Fraction]], list[Fraction]]:
    n = len(G)
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = G[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        D[j] = s
        if D[j] <= 0:
            raise ValueError(f"Non-PD Gram matrix at pivot {j}: {D[j]}")
        for i in range(j + 1, n):
            s2 = G[i][j]
            for k in range(j):
                s2 -= L[i][k] * L[j][k] * D[k]
            L[i][j] = qdiv(s2, D[j])
    return L, D


def exact_gram_lll(
    G_orig: list[list[Fraction]],
    delta: Fraction = Fraction(99, 100),
) -> tuple[list[list[int]], list[list[Fraction]]]:
    n = len(G_orig)
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    G = [list(row) for row in G_orig]

    def gso():
        mu = [[Fraction(0)] * n for _ in range(n)]
        B = [Fraction(0)] * n
        for i in range(n):
            B[i] = G[i][i]
            for j in range(i):
                s = G[i][j]
                for l_i in range(j):
                    s -= mu[j][l_i] * mu[i][l_i] * B[l_i]
                mu[i][j] = qdiv(s, B[j])
                B[i] -= mu[i][j] * mu[i][j] * B[j]
        return mu, B

    k = 1
    mu, B = gso()
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                mij = mu[k][j]
                q = (2 * mij.numerator + mij.denominator) // (2 * mij.denominator)
                if q != 0:
                    for c in range(n):
                        U[k][c] -= q * U[j][c]
                    for c in range(n):
                        G[k][c] -= q * G[j][c]
                    for r_i in range(n):
                        G[r_i][k] -= q * G[r_i][j]
                    mu, B = gso()
        if B[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * B[k - 1]:
            k += 1
        else:
            U[k], U[k - 1] = U[k - 1], U[k]
            G[k], G[k - 1] = G[k - 1], G[k]
            for r_i in range(n):
                G[r_i][k], G[r_i][k - 1] = G[r_i][k - 1], G[r_i][k]
            mu, B = gso()
            k = max(k - 1, 1)
    return U, G


def fincke_pohst_count_in_sublattice(
    sub_basis_rows: list[list[int]],
    inv_cov_X: list[list[Fraction]],
    mean_X: list[Fraction],
    thresh_R2: Fraction,
    cap: int = 500000,
) -> tuple[int, bool]:
    r = len(sub_basis_rows)
    B_frac = [[Fraction(x) for x in row] for row in sub_basis_rows]
    G_b = [[dot_metric(B_frac[i], inv_cov_X, B_frac[j]) for j in range(r)] for i in range(r)]
    U_lll, G_red = exact_gram_lll(G_b)
    B_red = [
        [sum(U_lll[i][k] * sub_basis_rows[k][c] for k in range(r)) for c in range(r)]
        for i in range(r)
    ]
    B_red_T = [[Fraction(B_red[j][i]) for j in range(r)] for i in range(r)]
    B_red_T_inv = mat_inv_frac(B_red_T)
    c_red = [sum(B_red_T_inv[i][j] * mean_X[j] for j in range(r)) for i in range(r)]
    L, D = exact_ldlt_lower(G_red)
    R = [[L[j][i] for j in range(r)] for i in range(r)]

    cnt = 0
    capped = False
    u = [0] * r

    def rec(level: int, rem: Fraction) -> None:
        nonlocal cnt, capped
        if capped:
            return
        s = -c_red[level]
        r_row = R[level]
        for j in range(level + 1, r):
            if r_row[j] != 0:
                s += r_row[j] * (u[j] - c_red[j])
        di = D[level]
        bq = qdiv(rem, di)
        if bq < 0:
            return
        p, q = bq.numerator, bq.denominator
        a, b = s.numerator, s.denominator
        rad = isqrt((p * b * b) // q)
        lo = -((rad + a) // b)
        hi = (rad - a) // b
        if level == 0:
            if hi >= lo:
                cnt += (hi - lo + 1)
                if cnt >= cap:
                    cnt = cap
                    capped = True
            return
        for val in range(lo, hi + 1):
            diff = val + s
            nrem = rem - di * diff * diff
            if nrem >= 0:
                u[level] = val
                rec(level - 1, nrem)
                if capped:
                    return

    rec(r - 1, thresh_R2)
    return cnt, capped


def exact_e_opt_in_coset(
    coset_pts: list[tuple[int, ...]],
    sub_basis_rows: list[list[int]],
    cap: int = 500000,
) -> dict:
    """Shift coset to origin (so points lie in sublattice Delta) and run exact Fincke-Pohst."""
    r = len(coset_pts[0])
    n = len(coset_pts)
    anc = coset_pts[0]
    shifted = [tuple(p[c] - anc[c] for c in range(r)) for p in coset_pts]
    means, cov = exact_centered_cov(shifted)
    inv_cov = mat_inv_frac(cov)

    # Clear denominators to compute exact R^2_cover fast in pure int
    m_den = 1
    for m in means:
        m_den = (m_den * m.denominator) // gcd(m_den, m.denominator)
    m_num = [(means[c] * m_den).numerator for c in range(r)]
    g_den = 1
    for i in range(r):
        for j in range(r):
            d_ij = inv_cov[i][j].denominator
            g_den = (g_den * d_ij) // gcd(g_den, d_ij)
    G_num = [[(inv_cov[i][j] * g_den).numerator for j in range(r)] for i in range(r)]

    max_q_num = -1
    for p in shifted:
        vi = [p[c] * m_den - m_num[c] for c in range(r)]
        qn = 0
        for i in range(r):
            row_i = G_num[i]
            s = 0
            for j in range(r):
                if vi[j]:
                    s += row_i[j] * vi[j]
            qn += vi[i] * s
        if qn > max_q_num:
            max_q_num = qn

    r2_cov = Fraction(max_q_num, m_den * m_den * g_den)
    r2_opt = min(r2_cov, Fraction(2 * r))
    v_opt, capped = fincke_pohst_count_in_sublattice(sub_basis_rows, inv_cov, means, r2_opt, cap=cap)
    return {
        "n": n,
        "r2_cov": r2_cov,
        "r2_opt": r2_opt,
        "v_opt": v_opt,
        "capped": capped,
        "ratio_opt": qdiv(v_opt, n),
        "cov": cov,
    }


def bw_isotropic_coset_check(coset_pts: list[tuple[int, ...]], r: int, expected_sq: int) -> tuple[bool, Fraction]:
    """
    Fast exact pure-Q verification that a shifted coset is an isotropic kissing shell
    {0} U {v in Delta : ||v||^2 = expected_sq} => |E_opt cap Delta| / N == 1/1 exactly!
    """
    n = len(coset_pts)
    sums = [0] * r
    for p in coset_pts:
        for c in range(r):
            sums[c] += p[c]
    # Mean must be an exact integer center c0 in coset_pts
    if any(sums[c] % n != 0 for c in range(r)):
        return False, Fraction(0)
    c0 = tuple(sums[c] // n for c in range(r))
    nz_sq_ok = True
    z_cnt = 0
    diag_sq = [0] * r
    for p in coset_pts:
        sq = 0
        for c in range(r):
            d = p[c] - c0[c]
            d2 = d * d
            diag_sq[c] += d2
            sq += d2
        if sq == 0:
            z_cnt += 1
        elif sq != expected_sq:
            nz_sq_ok = False
            break
    if not (nz_sq_ok and z_cnt == 1):
        return False, Fraction(0)
    # Check scalar covariance diagonal Cov_ii = ((n-1)*expected_sq / (r*n))
    var_num = (n - 1) * expected_sq
    var_den = r * n
    for i in range(r):
        if diag_sq[i] * var_den != var_num * n:
            return False, Fraction(0)
    r2_cov = qdiv(expected_sq * var_den, var_num)
    return (r2_cov < 2 * r), r2_cov


# ==============================================================================
# LATTICE CONSTRUCTIONS: E_8 (H_8), BW_16, BW_32, & SMITH NORMAL FORM
# ==============================================================================

def build_h8_core() -> list[tuple[int, ...]]:
    rows = [(1, 1, 1, 1, 1, 1, 1, 1), (1, 1, 1, 1, 0, 0, 0, 0), (1, 1, 0, 0, 1, 1, 0, 0), (1, 0, 1, 0, 1, 0, 1, 0)]
    h8 = []
    for mask in range(16):
        c = [0] * 8
        for b in range(4):
            if (mask >> b) & 1:
                for i in range(8):
                    c[i] ^= rows[b][i]
        h8.append(c)
    pts = [(0,) * 8]
    for i in range(8):
        for s in (-2, 2):
            v = [0] * 8
            v[i] = s
            pts.append(tuple(v))
    for c in h8:
        if sum(c) == 4:
            supp = [i for i in range(8) if c[i] == 1]
            for sgn in product((-1, 1), repeat=4):
                v = [0] * 8
                for pos, val in zip(supp, sgn):
                    v[pos] = val
                pts.append(tuple(v))
    return pts


def build_bw16_core() -> list[tuple[int, ...]]:
    rows = [
        tuple(1 for _ in range(16)),
        tuple((x >> 0) & 1 for x in range(16)),
        tuple((x >> 1) & 1 for x in range(16)),
        tuple((x >> 2) & 1 for x in range(16)),
        tuple((x >> 3) & 1 for x in range(16)),
    ]
    pts = [(0,) * 16]
    for i in range(16):
        for j in range(i + 1, 16):
            for si in (-2, 2):
                for sj in (-2, 2):
                    v = [0] * 16
                    v[i], v[j] = si, sj
                    pts.append(tuple(v))
    for mask in range(32):
        sup = [0] * 16
        for b in range(5):
            if (mask >> b) & 1:
                for c in range(16):
                    sup[c] ^= rows[b][c]
        ones = [c for c in range(16) if sup[c]]
        if len(ones) == 8:
            for sgn in range(256):
                v = [0] * 16
                ssum = 0
                for k_i, pos in enumerate(ones):
                    bit = -1 if ((sgn >> k_i) & 1) else 1
                    v[pos] = bit
                    ssum += bit
                if ssum % 4 == 0:
                    pts.append(tuple(v))
    return pts


def build_bw32_core() -> list[tuple[int, ...]]:
    pts = [(0,) * 32]
    for i in range(32):
        v = [0] * 32
        v[i] = 4
        pts.append(tuple(v))
        v[i] = -4
        pts.append(tuple(v))
    for a in range(32):
        for b in range(a + 1, 32):
            for c in range(b + 1, 32):
                d = a ^ b ^ c
                if d > c:
                    for sg in range(16):
                        v = [0] * 32
                        v[a] = -2 if (sg & 1) else 2
                        v[b] = -2 if (sg & 2) else 2
                        v[c] = -2 if (sg & 4) else 2
                        v[d] = -2 if (sg & 8) else 2
                        pts.append(tuple(v))
    rm24_basis = [[1] * 16]
    for bit in range(4):
        rm24_basis.append([(x >> bit) & 1 for x in range(16)])
    for b1 in range(4):
        for b2 in range(b1 + 1, 4):
            rm24_basis.append([((x >> b1) & 1) & ((x >> b2) & 1) for x in range(16)])
    rm24_masks = [0]
    for row in rm24_basis:
        m_int = 0
        for idx, bit in enumerate(row):
            if bit:
                m_int |= (1 << idx)
        rm24_masks = rm24_masks + [x ^ m_int for x in rm24_masks]
    for a in range(1, 32):
        pbit = (a & -a).bit_length() - 1
        other_bits = [k for k in range(5) if k != pbit]
        for c0 in (0, 1):
            h_pos = []
            for idx16 in range(16):
                x = 0
                par = c0
                for j, ob in enumerate(other_bits):
                    if (idx16 >> j) & 1:
                        x |= (1 << ob)
                        if (a >> ob) & 1:
                            par ^= 1
                if par:
                    x |= (1 << pbit)
                h_pos.append(x)
            for m24 in rm24_masks:
                v = [0] * 32
                for j, pos in enumerate(h_pos):
                    v[pos] = -1 if ((m24 >> j) & 1) else 1
                pts.append(tuple(v))
    return pts


def smith_normal_form_diag(M_in: list[list[int]]) -> list[int]:
    """Exact pure-Z Smith Normal Form invariant factors of a square full-rank integer matrix."""
    n = len(M_in)
    A = [list(row) for row in M_in]
    for k in range(n):
        while True:
            # Find smallest nonzero |A[i][j]| in submatrix [k..n-1, k..n-1]
            bi, bj, bval = -1, -1, None
            for i in range(k, n):
                for j in range(k, n):
                    v = abs(A[i][j])
                    if v != 0 and (bval is None or v < bval):
                        bi, bj, bval = i, j, v
            if bi != k:
                A[k], A[bi] = A[bi], A[k]
            if bj != k:
                for i in range(n):
                    A[i][k], A[i][bj] = A[i][bj], A[i][k]
            if A[k][k] < 0:
                for j in range(k, n):
                    A[k][j] = -A[k][j]
            piv = A[k][k]
            changed = False
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    q = A[i][k] // piv
                    for j in range(k, n):
                        A[i][j] -= q * A[k][j]
                    if A[i][k] != 0:
                        changed = True
            if changed:
                continue
            for j in range(k + 1, n):
                if A[k][j] != 0:
                    q = A[k][j] // piv
                    for i in range(k, n):
                        A[i][j] -= q * A[i][k]
                    if A[k][j] != 0:
                        changed = True
            if changed:
                continue
            # Ensure piv divides every entry in remaining submatrix
            bad_ij = None
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    if A[i][j] % piv != 0:
                        bad_ij = (i, j)
                        break
                if bad_ij is not None:
                    break
            if bad_ij is not None:
                bi_row = bad_ij[0]
                for j in range(k, n):
                    A[k][j] += A[bi_row][j]
                continue
            break
    return [A[k][k] for k in range(n)]


def coset_rep_vec(H: list, vec: tuple[int, ...]) -> tuple[int, ...]:
    r = len(vec)
    v = list(vec)
    for i in range(r):
        q = v[i] // H[i][i]
        if q:
            hi = H[i]
            for c in range(i, r):
                v[c] -= q * hi[c]
    return tuple(v)


def shift_add_pts(
    core: list[tuple[int, ...]],
    shifts: list[tuple[int, ...]],
    dedup: bool = True,
) -> list[tuple[int, ...]]:
    r = len(core[0])
    out = []
    for sh in shifts:
        nz = [(c, sh[c]) for c in range(r) if sh[c] != 0]
        if not nz:
            out.extend(core)
        else:
            for p in core:
                v = list(p)
                for c, s_val in nz:
                    v[c] += s_val
                out.append(tuple(v))
    return list(set(out)) if dedup else out


# ==============================================================================
# MAIN BLIND BENCHMARK & BOUNDARY-STRESS SUITE
# ==============================================================================

def main() -> int:
    t_all = time.monotonic_ns()
    ast_exact_arithmetic_self_audit(__file__)
    rng = random.Random(20261213)

    print("=" * 96)
    print("SECTION 8: BLIND MULTI-BAND DIFFERENCE-PLATEAU HNF + MOD-DELTA COSET DECOMPOSITION")
    print("=" * 96)

    bw16 = build_bw16_core()
    assert len(bw16) == 4321
    _, det_bw16_ref, H_bw16_ref = build_hnf(bw16, 16)
    assert det_bw16_ref == 4096

    b33 = [(0,) * 16]
    for i in range(16):
        b33.append(tuple(1 if c == i else 0 for c in range(16)))
        b33.append(tuple(1 if (c == i or c == (i + 1) % 16) else 0 for c in range(16)))
    assert len(b33) == 33
    assert len({coset_rep_vec(H_bw16_ref, s) for s in b33}) == 33

    # --------------------------------------------------------------------------
    # WITNESS 1: BW16-Sumset-33 (N = 142,593)
    # --------------------------------------------------------------------------
    x_w1 = shift_add_pts(bw16, b33)
    assert len(x_w1) == 142593
    rng.shuffle(x_w1)
    res1 = blind_plateau_hnf_decompose(x_w1)
    assert res1["det"] == 4096 and res1["H"] == H_bw16_ref
    assert res1["k_cosets"] == 33 and res1["dense_mass"] == 142593 and len(res1["spikes"]) == 0
    assert all(cnt == 4321 for cnt in res1["coset_counts"].values())
    # Verify Fincke-Pohst 1.0000x on coset 0 AND exact isotropic 1.0000x on ALL 33 cosets!
    coset_list_1 = list(res1["dense_cosets"].values())
    fp1 = exact_e_opt_in_coset(coset_list_1[0], res1["H"])
    assert fp1["ratio_opt"] == 1 and fp1["v_opt"] == 4321
    iso_all_1 = all(bw_isotropic_coset_check(c_pts, 16, 8)[0] for c_pts in coset_list_1)
    assert iso_all_1
    print(
        f"[1. BW16-Sumset-33 (N={len(x_w1)}, d=16)] BLIND det={res1['det']} (EXACT BW16!), "
        f"cosets={res1['k_cosets']}/33 (all 4,321 pts, 0 spikes), "
        f"Fincke-Pohst E_opt/N={fmt_dec(fp1['ratio_opt'], 4)}x (all 33 cosets verified 1.0000x!) "
        f"[{res1['ms']} ms, cands={res1['n_cands_tested']}]"
    )
    del x_w1, res1, coset_list_1
    gc.collect()

    # --------------------------------------------------------------------------
    # WITNESS 2A & 2B: BW16^(50%-del) + B_33 (Shared AND Independent Deletion!)
    # --------------------------------------------------------------------------
    # 2A: Shared 50%-deleted core sumset
    bw16_shuf = list(bw16)
    rng.shuffle(bw16_shuf)
    c50_shared = bw16_shuf[:2160]
    x_w2a = shift_add_pts(c50_shared, b33)
    assert len(x_w2a) == 33 * 2160
    rng.shuffle(x_w2a)
    res2a = blind_plateau_hnf_decompose(x_w2a)
    assert res2a["det"] == 4096 and res2a["H"] == H_bw16_ref
    assert res2a["k_cosets"] == 33 and res2a["dense_mass"] == len(x_w2a) and len(res2a["spikes"]) == 0
    fp2a = exact_e_opt_in_coset(next(iter(res2a["dense_cosets"].values())), res2a["H"])
    print(
        f"[2A. BW16^(50%-shared-del) + B_33 (N={len(x_w2a)}, d=16)] BLIND det={res2a['det']} (EXACT BW16!), "
        f"cosets={res2a['k_cosets']}/33 (all 2,160 pts, 0 spikes), "
        f"peeled coset E_opt/N={fmt_dec(fp2a['ratio_opt'], 4)}x ({fp2a['v_opt']}/2160) [{res2a['ms']} ms]"
    )
    del x_w2a, res2a
    gc.collect()

    # 2B: Independent 50% deletion inside EACH of the 33 cosets (kills X cap (X-t) via p^{2^k}!)
    x_w2b = []
    for sh in b33:
        bw_c = list(bw16)
        rng.shuffle(bw_c)
        sub = bw_c[:2160]
        nz = [(c, sh[c]) for c in range(16) if sh[c] != 0]
        for p in sub:
            v = list(p)
            for c, sv in nz:
                v[c] += sv
            x_w2b.append(tuple(v))
    assert len(x_w2b) == 33 * 2160
    # Explicitly verify naive 4-step X cap (X - e_1) deletion-squaring death!
    e1_vec = (1,) + (0,) * 15
    cur_naive = set(x_w2b)
    naive_sizes = [len(cur_naive)]
    for step_k in range(4):
        sh_k = tuple(1 if c == step_k else 0 for c in range(16))
        cur_naive = {p for p in cur_naive if tuple(p[c] + sh_k[c] for c in range(16)) in cur_naive}
        naive_sizes.append(len(cur_naive))
    rng.shuffle(x_w2b)
    res2b = blind_plateau_hnf_decompose(x_w2b)
    assert res2b["det"] == 4096 and res2b["H"] == H_bw16_ref
    assert res2b["k_cosets"] == 33 and res2b["dense_mass"] == len(x_w2b) and len(res2b["spikes"]) == 0
    fp2b = exact_e_opt_in_coset(next(iter(res2b["dense_cosets"].values())), res2b["H"])
    print(
        f"[2B. BW16^(50%-indep-del) + B_33 (N={len(x_w2b)}, d=16)] naive X cap (X-t) dies: {naive_sizes}!\n"
        f"     -> BLIND det={res2b['det']} (EXACT BW16!), cosets={res2b['k_cosets']}/33 (all 2,160 pts, 0 spikes), "
        f"peeled coset E_opt/N={fmt_dec(fp2b['ratio_opt'], 4)}x ({fp2b['v_opt']}/2160) [{res2b['ms']} ms]"
    )
    del x_w2b, res2b
    gc.collect()

    # --------------------------------------------------------------------------
    # WITNESS 3: BW16 + Random_33_NoCollisions (Sidon shifts mod BW16, N=142,593)
    # --------------------------------------------------------------------------
    rand_shifts = [(0,) * 16]
    used_cosets = {coset_rep_vec(H_bw16_ref, (0,) * 16)}
    used_z_diffs: set[tuple[int, ...]] = set()
    used_mod_diffs: set[tuple[int, ...]] = set()
    while len(rand_shifts) < 33:
        cand = tuple(rng.randint(-4, 4) for _ in range(16))
        rep_c = coset_rep_vec(H_bw16_ref, cand)
        if rep_c in used_cosets:
            continue
        # Ensure zero collisions in pairwise shift differences BOTH in Z^16 AND mod BW16
        # (for distinct pairs {i,j} != {i',j'}, allowing d == -d mod BW16 for order-2 elements)
        new_z = set()
        new_mod = set()
        clash = False
        for prev in rand_shifts:
            dz1 = tuple(cand[c] - prev[c] for c in range(16))
            dz2 = tuple(prev[c] - cand[c] for c in range(16))
            dm1 = coset_rep_vec(H_bw16_ref, dz1)
            dm2 = coset_rep_vec(H_bw16_ref, dz2)
            if (
                dz1 in used_z_diffs or dz2 in used_z_diffs or dz1 in new_z or dz2 in new_z
                or dm1 in used_mod_diffs or dm2 in used_mod_diffs or dm1 in new_mod or dm2 in new_mod
            ):
                clash = True
                break
            new_z.add(dz1)
            new_z.add(dz2)
            new_mod.add(dm1)
            new_mod.add(dm2)
        if not clash:
            rand_shifts.append(cand)
            used_cosets.add(rep_c)
            used_z_diffs.update(new_z)
            used_mod_diffs.update(new_mod)
    x_w3 = shift_add_pts(bw16, rand_shifts)
    assert len(x_w3) == 142593
    rng.shuffle(x_w3)
    res3 = blind_plateau_hnf_decompose(x_w3)
    assert res3["det"] == 4096 and res3["H"] == H_bw16_ref
    assert res3["k_cosets"] == 33 and res3["dense_mass"] == 142593 and len(res3["spikes"]) == 0
    assert all(cnt == 4321 for cnt in res3["coset_counts"].values())
    coset_list_3 = list(res3["dense_cosets"].values())
    fp3 = exact_e_opt_in_coset(coset_list_3[0], res3["H"])
    assert fp3["ratio_opt"] == 1 and all(bw_isotropic_coset_check(c_pts, 16, 8)[0] for c_pts in coset_list_3)
    print(
        f"[3. BW16 + Random_33_NoCollisions (N={len(x_w3)}, d=16)] BLIND det={res3['det']} (EXACT BW16!), "
        f"cosets={res3['k_cosets']}/33 (all 4,321 pts, 0 spikes), "
        f"Fincke-Pohst E_opt/N={fmt_dec(fp3['ratio_opt'], 4)}x (all 33 cosets 1.0000x!) [{res3['ms']} ms]"
    )
    del x_w3, res3, coset_list_3
    gc.collect()

    # --------------------------------------------------------------------------
    # WITNESS 4: BW16-Dense-AP33 (B = {0, e_1, ..., 32 e_1})
    # Note: 4*e_1 in BW16 => B occupies exactly 4 distinct cosets mod BW16!
    # --------------------------------------------------------------------------
    ap33 = [(k,) + (0,) * 15 for k in range(33)]
    x_w4 = shift_add_pts(bw16, ap33)
    exp_cosets_w4 = len({coset_rep_vec(H_bw16_ref, p) for p in x_w4})
    assert exp_cosets_w4 == 4
    rng.shuffle(x_w4)
    res4 = blind_plateau_hnf_decompose(x_w4)
    assert res4["det"] == 4096 and res4["H"] == H_bw16_ref
    assert res4["k_cosets"] == 4 and res4["dense_mass"] == len(x_w4) and len(res4["spikes"]) == 0
    print(
        f"[4. BW16-Dense-AP33 (N={len(x_w4)}, d=16, 4*e_1 in BW16 => 4 mod-BW16 cosets)] "
        f"BLIND det={res4['det']} (EXACT BW16!), cosets={res4['k_cosets']}/4 "
        f"(sizes={sorted(res4['coset_counts'].values())}, 0 spikes) [{res4['ms']} ms]"
    )
    del x_w4, res4
    gc.collect()

    # --------------------------------------------------------------------------
    # WITNESS 5A & 5B: BW32-Spiked (N=146,945) & BW32 + B_9 (N=1,321,929, D=2^32)
    # --------------------------------------------------------------------------
    bw32 = build_bw32_core()
    assert len(bw32) == 146881
    _, det_bw32_ref, H_bw32_ref = build_hnf(bw32[:4096], 32)
    # Ensure full HNF of bw32 has exact det 2^32
    if det_bw32_ref != (1 << 32):
        _, det_bw32_ref, H_bw32_ref = build_hnf(bw32, 32)
    assert det_bw32_ref == (1 << 32)

    spikes32 = [tuple(s if c == i else 0 for c in range(32)) for i in range(32) for s in (-1, 1)]
    x_w5a = list(bw32) + spikes32
    rng.shuffle(x_w5a)
    res5a = blind_plateau_hnf_decompose(x_w5a)
    assert res5a["det"] == (1 << 32) and res5a["H"] == H_bw32_ref
    assert res5a["k_cosets"] == 1 and res5a["dense_mass"] == 146881 and len(res5a["spikes"]) == 64
    iso5a, r2_5a = bw_isotropic_coset_check(next(iter(res5a["dense_cosets"].values())), 32, 16)
    assert iso5a
    print(
        f"[5A. BW32-Spiked (N={len(x_w5a)}, d=32)] BLIND det=2^32={res5a['det']} (EXACT BW32!), "
        f"cosets=1 (146,881 pts, 64/64 spikes stripped), E_opt/N=1.0000x (R2_cov={fmt_dec(r2_5a, 4)}<64) [{res5a['ms']} ms]"
    )
    del x_w5a, res5a
    gc.collect()

    # 5B: BW32 + B_9 where B_9 has 4-cycle edges => r(e_i)=3*146,881=440,643 >> r(d_BW32)=11,178!
    b9_32 = [(0,) * 32]
    for i in range(4):
        b9_32.append(tuple(1 if c == i else 0 for c in range(32)))
        b9_32.append(tuple(1 if (c == i or c == (i + 1) % 4) else 0 for c in range(32)))
    assert len(b9_32) == 9
    assert len({coset_rep_vec(H_bw32_ref, s) for s in b9_32}) == 9
    x_w5b = shift_add_pts(bw32, b9_32, dedup=False)
    assert len(x_w5b) == 9 * 146881
    rng.shuffle(x_w5b)
    res5b = blind_plateau_hnf_decompose(x_w5b)
    assert res5b["det"] == (1 << 32) and res5b["H"] == H_bw32_ref
    assert res5b["k_cosets"] == 9 and res5b["dense_mass"] == len(x_w5b) and len(res5b["spikes"]) == 0
    assert all(cnt == 146881 for cnt in res5b["coset_counts"].values())
    iso_all_5b = all(bw_isotropic_coset_check(c_pts, 32, 16)[0] for c_pts in res5b["dense_cosets"].values())
    assert iso_all_5b
    print(
        f"[5B. BW32 + B_9 (N={len(x_w5b)}, d=32, r(e_i)=440,643 >> r(d_BW32)=11,178)] "
        f"BLIND det=2^32={res5b['det']} (EXACT BW32!), cosets={res5b['k_cosets']}/9 (all 146,881 pts, 0 spikes, 1.0000x each!) "
        f"[{res5b['ms']} ms]"
    )
    del bw32, x_w5b, res5b
    gc.collect()

    # --------------------------------------------------------------------------
    # WITNESS 6: BOUNDARY-STRESS SUITE
    # --------------------------------------------------------------------------
    print("\n--- WITNESS 6: BOUNDARY-STRESS & EXACT MATHEMATICAL THRESHOLDS ---")

    # 6A: BW16 + Cube6 (Q = {0,1}^6 x {0}^10, |Q| = 64, N = 276,544)
    cube6 = [tuple(bits) + (0,) * 10 for bits in product((0, 1), repeat=6)]
    assert len(cube6) == 64
    assert len({coset_rep_vec(H_bw16_ref, s) for s in cube6}) == 64
    x_6a = shift_add_pts(bw16, cube6, dedup=False)
    assert len(x_6a) == 64 * 4321
    rng.shuffle(x_6a)
    res6a = blind_plateau_hnf_decompose(x_6a)
    assert res6a["det"] == 4096 and res6a["H"] == H_bw16_ref
    assert res6a["k_cosets"] == 64 and res6a["dense_mass"] == len(x_6a) and len(res6a["spikes"]) == 0
    iso_all_6a = all(bw_isotropic_coset_check(c_pts, 16, 8)[0] for c_pts in res6a["dense_cosets"].values())
    assert iso_all_6a
    print(
        f"[6A. BOUNDARY BW16 + Cube6 (|Q|=64, N={len(x_6a)}, r(e_i)=138,272=0.5N)] "
        f"BLIND det={res6a['det']} (EXACT BW16!), cosets={res6a['k_cosets']}/64 (all 4,321 pts, 1.0000x!) [{res6a['ms']} ms]"
    )
    del x_6a, res6a
    gc.collect()

    # 6B: BW16 + Q_tri137 (|Q|=137, competing full-rank-15 additive clique {e_i - e_j} at 0.1095N > 0.0653N!)
    q_tri = [(0,) * 16] + [tuple(1 if c == i else 0 for c in range(16)) for i in range(16)]
    for i in range(16):
        for j in range(i + 1, 16):
            q_tri.append(tuple(1 if (c == i or c == j) else 0 for c in range(16)))
    assert len(q_tri) == 137
    assert len({coset_rep_vec(H_bw16_ref, s) for s in q_tri}) == 137
    x_6b = shift_add_pts(bw16, q_tri, dedup=False)
    assert len(x_6b) == 137 * 4321
    rng.shuffle(x_6b)
    res6b = blind_plateau_hnf_decompose(x_6b)
    ok_6b = (res6b["det"] == 4096 and res6b["k_cosets"] == 137 and res6b["dense_mass"] == len(x_6b))
    print(
        f"[6B. BOUNDARY BW16 + Q_tri137 (|Q|=137, N={len(x_6b)}, competing rk-15 clique 0.1095N > 0.0653N)] "
        f"BLIND det={res6b['det']}, cosets={res6b['k_cosets']}/137, mass={res6b['dense_mass']}/{len(x_6b)}, "
        f"exact_pass={ok_6b} [{res6b['ms']} ms]"
    )
    assert ok_6b
    del x_6b, res6b
    gc.collect()

    # 6C: (E_8 U M(E_8)) + B_5 (5 disjoint cosets) AND (E_8 U M(E_8)) + B_17 (Pigeonhole saturation |Z^8/E8|=16!)
    e8 = build_h8_core()
    assert len(e8) == 241
    _, det_e8_ref, H_e8_ref = build_hnf(e8, 8)
    assert det_e8_ref == 16
    # Unimodular shear M in SL_8(Z) mapping E_8 to distinct lattice M(E_8)
    me8 = [tuple(p[c] + (p[(c + 1) % 8] if c == 0 else 0) for c in range(8)) for p in e8]
    _, det_me8_ref, H_me8_ref = build_hnf(me8, 8)
    assert det_me8_ref == 16 and H_me8_ref != H_e8_ref
    e8_union = list(set(e8) | set(me8))

    # 6C-i: (E_8 U M(E_8)) + B_5 (5 disjoint shifts mod E_8)
    b5_8 = [(0,) * 8] + [tuple(1 if c == i else 0 for c in range(8)) for i in range(4)]
    x_6c1 = shift_add_pts(e8_union, b5_8)
    rng.shuffle(x_6c1)
    res6c1 = blind_plateau_hnf_decompose(x_6c1)
    print(
        f"[6C-i. BOUNDARY (E_8 U M(E_8)) + B_5 (N={len(x_6c1)}, d=8)] "
        f"BLIND det={res6c1['det']} (target 16), cosets={res6c1['k_cosets']}, "
        f"mass={res6c1['dense_mass']}/{len(x_6c1)} [{res6c1['ms']} ms]"
    )

    # 6C-ii: (E_8 U M(E_8)) + B_17 (Pigeonhole Quotient-Saturation Boundary: |Z^8/E_8| = 16 < 17!)
    b17_8 = [(0,) * 8]
    for i in range(8):
        b17_8.append(tuple(1 if c == i else 0 for c in range(8)))
        b17_8.append(tuple(1 if (c == i or c == (i + 1) % 8) else 0 for c in range(8)))
    n_occ_e8_b17 = len({coset_rep_vec(H_e8_ref, s) for s in b17_8})
    x_6c2 = shift_add_pts(e8_union, b17_8)
    rng.shuffle(x_6c2)
    res6c2 = blind_plateau_hnf_decompose(x_6c2)
    print(
        f"[6C-ii. BOUNDARY (E_8 U M(E_8)) + B_17 (N={len(x_6c2)}, d=8)] "
        f"B_17 occupies {n_occ_e8_b17}/16 cosets of Z^8/E_8 (SATURATION: det/k={fmt_dec(qdiv(16, n_occ_e8_b17), 3)}!) -> "
        f"BLIND det={res6c2['det']}, cosets={res6c2['k_cosets']} [{res6c2['ms']} ms]"
    )

    # 6D: Exact Deletion-Threshold Sweep on independent p-deleted BW16^(p-del) + B_33
    print("[6D. BOUNDARY SWEEP: Independent p-deleted BW16^(p-del) + B_33 (p = 1/2, 1/4, 1/8, 1/16)]:")
    for inv_p in (2, 4, 8, 16):
        k_keep = 4321 // inv_p
        x_sw = []
        for sh in b33:
            bw_c = list(bw16)
            rng.shuffle(bw_c)
            sub = bw_c[:k_keep]
            nz = [(c, sh[c]) for c in range(16) if sh[c] != 0]
            for p_v in sub:
                v = list(p_v)
                for c, sv in nz:
                    v[c] += sv
                x_sw.append(tuple(v))
        rng.shuffle(x_sw)
        res_sw = blind_plateau_hnf_decompose(x_sw)
        exp_r_dbw = qdiv(33 * 282, inv_p * inv_p)
        exp_alpha = qdiv(282, 4321 * inv_p)
        print(
            f"     p=1/{inv_p:2d} (N={len(x_sw):5d}, E[r(d_BW)]~{fmt_dec(exp_r_dbw, 1)}, alpha~{fmt_dec(exp_alpha, 4)}): "
            f"BLIND det={res_sw['det']:4d}, cosets={res_sw['k_cosets']:2d}/33, "
            f"exact_BW16={res_sw['H'] == H_bw16_ref} [{res_sw['ms']} ms]"
        )
        del x_sw, res_sw

    # 6E: Exact Smith Normal Form of Z^16/BW16 & Z^8/E8 + PARITY_MESH s5 h_0 Check on B_33
    snf_bw16 = smith_normal_form_diag(H_bw16_ref)
    snf_e8 = smith_normal_form_diag(H_e8_ref)
    invar_bw16 = [d for d in snf_bw16 if d > 1]
    invar_e8 = [d for d in snf_e8 if d > 1]
    # Check PARITY_MESH s5 on B_33 mod 2*Z^16 via fast 16-bit integer XOR BFS
    b33_masks = []
    for v in b33:
        mk = 0
        for c in range(16):
            if v[c] & 1:
                mk |= (1 << c)
        b33_masks.append(mk)
    b33_uniq = sorted(set(b33_masks))
    reached = {0}
    step_t = 0
    while len(reached) < (1 << 16) and step_t < 16:
        step_t += 1
        nxt = set(reached)
        for a_m in reached:
            for b_m in b33_uniq:
                nxt.add(a_m ^ b_m)
        reached = nxt
    h0_b33 = 1
    while h0_b33 < step_t:
        h0_b33 *= 2
    b_sharp_b33 = max(1, h0_b33 // 2)
    print(
        f"[6E. QUOTIENT SNF & PARITY_MESH s5]: "
        f"Z^16/BW16 ~= {' x '.join(f'Z/{d}Z' for d in invar_bw16)} (order={det_bw16_ref}, exp={max(invar_bw16)}), "
        f"Z^8/E8 ~= {' x '.join(f'Z/{d}Z' for d in invar_e8)} (order={det_e8_ref}, exp={max(invar_e8)})\n"
        f"     PARITY_MESH s5 on B_33 mod 2Z^16: min_steps={step_t} -> h_0={h0_b33} -> B_sharp=max(1, h_0//2)={b_sharp_b33} "
        f"(fills all {len(reached)}/65536 parity classes, ZERO det(Delta) division!)"
    )

    dt_all_ms = (time.monotonic_ns() - t_all) // 1000000
    print("=" * 96)
    print(f"ALL SECTION 8 BLIND PLATEAU-HNF BENCHMARKS COMPLETE ({dt_all_ms} ms, 0 floats, 0 AST Div, EXIT 0)")
    print(f"SCRIPT SHA-256: {sha256_file(__file__)}")
    print("=" * 96)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
