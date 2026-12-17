#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""
STANDALONE 100% ZERO-FLOAT, ZERO-DIV, ZERO-POW, ZERO-BAREISS, PURE-STDLIB VERIFIER
FOR VT-6B MULTIREFERENCE CURVES DQGT1T2 (306x306) CERTIFICATES (N2, BeH2, HF).

Trust-Base Guarantees:
  - ZERO floats: AST self-audit enforces 0 float literals, 0 references to `float`,
    0 `/` (`ast.Div`) operators, 0 `**` (`ast.Pow`) operators, 0 `pow()` calls,
    0 bare `assert` statements (`python -O` safe!), and 0 external/numeric libs.
  - ZERO Bareiss LDL^T divisions! Every PSD block is verified by exact integer
    sector reconstruction + Pivoted Rump congruence M = R (P S P^T) R^T proven
    strictly PD via SDD or Brauer Ovals (plus exact integer rank-reduction check).
  - ZERO point-group symmetry trusted: every dual certificate is checked for exact
    `0/1` CAR normal-ordered dual stationarity across ALL 471 spin-orbital variables.
  - Pure-integer Slater-Condon FCI Rayleigh quotient upper bound E_up, PLUS exact
    pure-integer spin-purity proof `<v | S^2 | v> == 0` for every `singlet=True`
    certificate (prevents triplet contamination of excited singlet states like
    the BeH2 C2v avoided-crossing transition state!).
  - Exact rational energy barriers, dissociation curves, and S-T gap verification.
  - Exact provenance & metadata hardening:
      * Independently pins SHA-256 of `cert_vt6_chem_t2.json`
        and re-verifies the `N2_R1.10_DQGT1T2` reference certificate from scratch
        (CAR stationarity + Rump-SDD/Brauer PD + FCI UB), rejecting any forged `vt6_ref`.
      * Strict even `n_elec` parity and FCI determinant occupation (`na + nb == n_elec`,
        `len(det_a) + len(det_b) == n_elec`) on every certificate.
      * Cryptographic SHA-256 binding of `(molecule, basis, geom_label, K, n_elec)` to
        the exact canonical rationalized Hamiltonian `(K, scale, ecore_int, h_int, eri_4d)`.
      * Strict `(molecule, basis, n_elec, K)` equality across both endpoints of every
        energy window (blocks cross-molecule / cross-basis windows).
  - Includes `--test-mutations` adversarial suite (16/16 mutations must be REJECTED).

Cold standalone invocation:
  python -I -X utf8 -B -O verify_vt6b_zero_float.py --test-mutations
"""
from __future__ import annotations

import ast
import copy
import hashlib
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Sequence, Tuple


class VerificationError(Exception):
    """Raised on any certificate violation (never disabled by python -O)."""


# ==============================================================================
# 0. HARD ZERO-FLOAT / ZERO-DIV / ZERO-POW / ZERO-ASSERT SELF-AUDIT
# ==============================================================================

def ast_self_audit() -> None:
    forbidden_runtime = (
        "cmath", "numpy", "scipy", "cvxpy", "clarabel",
        "sympy", "torch", "pyscf", "mpmath", "statistics",
    )
    forbidden_ast_imports = ("math", "decimal") + forbidden_runtime
    for mod in forbidden_runtime:
        if mod in sys.modules:
            raise VerificationError(f"Forbidden external/float module loaded: {mod}")
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise VerificationError(f"Float literal forbidden in trust base: {node.value!r}")
        if isinstance(node, ast.Name) and node.id in ("float", "pow"):
            raise VerificationError(f"Reference to {node.id}() forbidden in trust base!")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise VerificationError("True-division '/' operator forbidden in zero-float trust base!")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            raise VerificationError("Power '**' operator forbidden in zero-float trust base!")
        if isinstance(node, ast.Assert):
            raise VerificationError("Bare assert statement forbidden (must be python -O safe)!")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else ([node.module] if node.module else [])
            for nm in names:
                root = nm.split(".")[0]
                if root in forbidden_ast_imports:
                    raise VerificationError(f"Forbidden import in trust base: {nm}")


def _reject_json_float(token: str) -> None:
    raise VerificationError(f"JSON float token rejected in zero-float certificate: {token!r}")


def _reject_json_const(token: str) -> None:
    raise VerificationError(f"JSON non-finite constant rejected: {token!r}")


def load_zero_float_json(raw_text: str) -> Dict[str, object]:
    return json.loads(raw_text, parse_float=_reject_json_float, parse_constant=_reject_json_const)


def parse_exact_rat(val: object) -> Fraction:
    if (
        isinstance(val, list)
        and len(val) == 2
        and isinstance(val[0], int)
        and not isinstance(val[0], bool)
        and isinstance(val[1], int)
        and not isinstance(val[1], bool)
    ):
        if val[1] <= 0:
            raise VerificationError(f"Non-positive rational denominator: {val}")
        return Fraction(val[0], val[1])
    if isinstance(val, str):
        if "." in val or "e" in val or "E" in val:
            raise VerificationError(f"Decimal/float string forbidden: {val!r}")
        return Fraction(val)
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    raise VerificationError(f"Unsupported rational encoding: {val!r}")


def int_pow10(exp: int) -> int:
    res = 1
    for _ in range(exp):
        res *= 10
    return res


def format_fixed_mha(frac_ha: Fraction, decimals: int = 5) -> str:
    neg = frac_ha < 0
    f = -frac_ha if neg else frac_ha
    p10 = int_pow10(decimals)
    scaled = f * 1000 * p10 * 2 + 1
    val = scaled.numerator // (2 * scaled.denominator)
    whole = val // p10
    rem = val % p10
    sign = "-" if neg else ""
    return f"{sign}{whole}.{rem:0{decimals}d}"


def format_fixed_ha(frac_ha: Fraction, decimals: int = 8) -> str:
    neg = frac_ha < 0
    f = -frac_ha if neg else frac_ha
    p10 = int_pow10(decimals)
    scaled = f * p10 * 2 + 1
    val = scaled.numerator // (2 * scaled.denominator)
    whole = val // p10
    rem = val % p10
    sign = "-" if neg else ""
    return f"{sign}{whole}.{rem:0{decimals}d}"


# ==============================================================================
# 1. PURE-INTEGER PIVOTED RUMP / BRAUER SECTOR PSD VERIFIER (ZERO BAREISS!)
# ==============================================================================

def unpack_triu_strict(dim: int, triu: Sequence[int]) -> List[List[int]]:
    expected = dim * (dim + 1) // 2
    if not isinstance(triu, list) or len(triu) != expected:
        raise VerificationError(
            f"Upper triangle length mismatch: got {len(triu) if isinstance(triu, list) else None}, expected {expected}"
        )
    Q = [[0] * dim for _ in range(dim)]
    idx = 0
    for i in range(dim):
        for j in range(i, dim):
            v = triu[idx]
            if not isinstance(v, int) or isinstance(v, bool):
                raise VerificationError(f"Non-integer matrix entry at ({i},{j}): {v!r}")
            idx += 1
            Q[i][j] = v
            Q[j][i] = v
    return Q


def unpack_tril_strict(dim: int, tril: Sequence[int], s: int) -> List[List[int]]:
    expected = dim * (dim + 1) // 2
    if not isinstance(tril, list) or len(tril) != expected:
        raise VerificationError(
            f"Lower triangle length mismatch: got {len(tril) if isinstance(tril, list) else None}, expected {expected}"
        )
    if not isinstance(s, int) or isinstance(s, bool) or s <= 0:
        raise VerificationError(f"Rump diagonal scale s must be positive int, got {s!r}")
    R = [[0] * dim for _ in range(dim)]
    idx = 0
    for i in range(dim):
        for j in range(i + 1):
            v = tril[idx]
            if not isinstance(v, int) or isinstance(v, bool):
                raise VerificationError(f"Non-integer R entry at ({i},{j}): {v!r}")
            if i == j and v != s:
                raise VerificationError(
                    f"Rump lower-triangular diagonal mismatch at ({i},{i}): got {v}, expected s={s}"
                )
            idx += 1
            R[i][j] = v
    return R


def verify_rump_pd_int(Q_int: List[List[int]], rump: Dict[str, object]) -> Tuple[str, int, int]:
    if not isinstance(rump, dict):
        raise VerificationError("Missing or non-dict rump witness")
    n = len(Q_int)
    if rump.get("dim") != n:
        raise VerificationError(f"Rump dim mismatch: {rump.get('dim')} != {n}")
    method = rump.get("method")
    if method not in ("rump_sdd", "rump_brauer"):
        raise VerificationError(f"Unknown Rump method: {method!r}")
    perm = rump.get("perm")
    if not isinstance(perm, list) or len(perm) != n or sorted(perm) != list(range(n)):
        raise VerificationError(f"Invalid Rump permutation: {perm!r}")
    s = rump.get("s")
    R = unpack_tril_strict(n, rump.get("R_tril"), s)

    Qp = [[Q_int[perm[i]][perm[j]] for j in range(n)] for i in range(n)]
    R_nz = [[(k, R[i][k]) for k in range(i + 1) if R[i][k] != 0] for i in range(n)]

    RQ = [[0] * n for _ in range(n)]
    for i in range(n):
        nz = R_nz[i]
        row_out = RQ[i]
        for j in range(n):
            acc = 0
            for k, rik in nz:
                qkj = Qp[k][j]
                if qkj:
                    acc += rik * qkj
            row_out[j] = acc

    M = [[0] * n for _ in range(n)]
    max_M = 0
    for i in range(n):
        RQi = RQ[i]
        for j in range(i, n):
            acc = 0
            for k, rjk in R_nz[j]:
                acc += RQi[k] * rjk
            M[i][j] = acc
            M[j][i] = acc
            ab = -acc if acc < 0 else acc
            if ab > max_M:
                max_M = ab

    r = [sum((-M[i][j] if M[i][j] < 0 else M[i][j]) for j in range(n) if j != i) for i in range(n)]
    if method == "rump_sdd":
        for i in range(n):
            if M[i][i] <= r[i]:
                raise VerificationError(f"Rump-SDD failed at row {i}: M_ii={M[i][i]} <= r_i={r[i]}")
    else:
        for i in range(n):
            if M[i][i] <= 0:
                raise VerificationError(f"Rump-Brauer failed at row {i}: M_ii={M[i][i]} <= 0")
        for i in range(n):
            mii = M[i][i]
            ri = r[i]
            for j in range(i + 1, n):
                if mii * M[j][j] <= ri * r[j]:
                    raise VerificationError(
                        f"Rump-Brauer oval failed at ({i},{j}): {mii}*{M[j][j]} <= {ri}*{r[j]}"
                    )

    max_R = max((-x if x < 0 else x) for row in R for x in row)
    return method, max_R.bit_length(), max_M.bit_length()


def verify_block_diag_and_reconstruct(blk_cert: Dict[str, object]) -> Tuple[Dict[Tuple[int, int], int], int, int]:
    dim = blk_cert.get("dim")
    if not isinstance(dim, int) or isinstance(dim, bool) or dim < 0:
        raise VerificationError(f"Invalid block dim: {dim!r}")
    mode = blk_cert.get("mode")
    if mode == "zero":
        return {}, 0, 0
    if mode != "block_diag_rump":
        raise VerificationError(f"Unsupported block mode: {mode!r}")

    Q_sparse: Dict[Tuple[int, int], int] = defaultdict(int)
    max_rb = 0
    max_mb = 0
    sectors = blk_cert.get("sectors")
    if not isinstance(sectors, list):
        raise VerificationError("sectors must be a list")

    for sec in sectors:
        indices = sec.get("indices")
        if not isinstance(indices, list) or len(indices) == 0:
            raise VerificationError(f"Empty/invalid sector indices: {indices!r}")
        for idx_pos, v in enumerate(indices):
            if not isinstance(v, int) or isinstance(v, bool) or v < 0 or v >= dim:
                raise VerificationError(f"Sector index out of range: {v!r} for dim={dim}")
            if idx_pos > 0 and indices[idx_pos - 1] >= v:
                raise VerificationError(f"Sector indices must be strictly increasing: {indices}")
        m = len(indices)
        S = unpack_triu_strict(m, sec.get("S_triu"))
        kind = sec.get("kind")
        if kind == "direct_rump":
            _, rb, mb = verify_rump_pd_int(S, sec.get("rump"))
        elif kind == "rank_reduced_rump":
            scale_num = sec.get("scale_num")
            rank = sec.get("rank")
            B_int = sec.get("B_int")
            if not isinstance(scale_num, int) or isinstance(scale_num, bool) or scale_num <= 0:
                raise VerificationError(f"Invalid scale_num: {scale_num!r}")
            if not isinstance(rank, int) or isinstance(rank, bool) or rank <= 0 or rank > m:
                raise VerificationError(f"Invalid rank: {rank!r}")
            if not isinstance(B_int, list) or len(B_int) != rank or any(len(row) != m for row in B_int):
                raise VerificationError("Invalid B_int dimensions")
            S_red = unpack_triu_strict(rank, sec.get("S_red_triu"))
            _, rb, mb = verify_rump_pd_int(S_red, sec.get("rump"))
            SB = [[sum(S_red[p][q] * B_int[q][b] for q in range(rank)) for b in range(m)] for p in range(rank)]
            for a in range(m):
                for b in range(a, m):
                    rhs = sum(B_int[p][a] * SB[p][b] for p in range(rank))
                    if scale_num * S[a][b] != rhs:
                        raise VerificationError(
                            f"Rank-reduced identity failed at ({a},{b}): {scale_num * S[a][b]} != {rhs}"
                        )
        else:
            raise VerificationError(f"Unknown sector kind: {kind!r}")

        if rb > max_rb:
            max_rb = rb
        if mb > max_mb:
            max_mb = mb

        for a in range(m):
            ia = indices[a]
            for b in range(a, m):
                v = S[a][b]
                if v != 0:
                    Q_sparse[(ia, indices[b])] += v

    return {k: v for k, v in Q_sparse.items() if v != 0}, max_rb, max_mb


# ==============================================================================
# 2. PURE-INTEGER CAR NORMAL ORDERING ENGINE (ZERO FLOATS!)
# ==============================================================================

def car_normal_order(ops: Sequence[Tuple[bool, int]]) -> Dict[Tuple, int]:
    terms: Dict[Tuple[Tuple[bool, int], ...], int] = {tuple(ops): 1}
    finished: Dict[Tuple, int] = defaultdict(int)
    while terms:
        seq, coef = terms.popitem()
        if coef == 0:
            continue
        inv_idx = -1
        for k in range(len(seq) - 1):
            if (not seq[k][0]) and seq[k + 1][0]:
                inv_idx = k
                break
        if inv_idx != -1:
            p = seq[inv_idx][1]
            q = seq[inv_idx + 1][1]
            if p == q:
                s1 = seq[:inv_idx] + seq[inv_idx + 2:]
                terms[s1] = terms.get(s1, 0) + coef
            s2 = seq[:inv_idx] + (seq[inv_idx + 1], seq[inv_idx]) + seq[inv_idx + 2:]
            terms[s2] = terms.get(s2, 0) - coef
            continue
        n_dag = sum(1 for d, _ in seq if d)
        n_ann = len(seq) - n_dag
        if n_dag != n_ann:
            raise VerificationError(f"CAR number-conserving violation: n_dag={n_dag} != n_ann={n_ann}")
        if n_dag == 0:
            finished[("0",)] += coef
            continue
        dags = [idx for _, idx in seq[:n_dag]]
        anns = [idx for _, idx in seq[n_dag:]]
        if len(set(dags)) < n_dag or len(set(anns)) < n_ann:
            continue

        def sort_parity(arr: List[int]) -> Tuple[Tuple[int, ...], int]:
            a = list(arr)
            swaps = 0
            for i in range(len(a)):
                for j in range(i + 1, len(a)):
                    if a[i] > a[j]:
                        a[i], a[j] = a[j], a[i]
                        swaps += 1
            return tuple(a), (-1 if (swaps & 1) else 1)

        sd, pd = sort_parity(dags)
        if n_dag == 1:
            finished[("1", sd[0], anns[0])] += coef * pd
        elif n_dag == 2:
            sa, pa = sort_parity(anns)
            finished[("2", sd[0], sd[1], sa[0], sa[1])] += coef * pd * (-pa)
        else:
            sa, pa = sort_parity(anns)
            finished[(str(n_dag),) + sd + sa] += coef * pd * pa
    return {k: v for k, v in finished.items() if v != 0}


def anticommutator_normal_order(s1: Sequence[Tuple[bool, int]], s2: Sequence[Tuple[bool, int]]) -> Dict[Tuple, int]:
    t1 = car_normal_order(list(s1) + list(s2))
    t2 = car_normal_order(list(s2) + list(s1))
    out: Dict[Tuple, int] = defaultdict(int)
    for k, v in t1.items():
        out[k] += v
    for k, v in t2.items():
        out[k] += v
    res = {k: v for k, v in out.items() if v != 0}
    for k in res:
        if k[0] not in ("0", "1", "2"):
            raise VerificationError(f"3-body term failed to cancel: {k}")
    return res


def dag_linop(op: List[Tuple[int, List[Tuple[bool, int]]]]) -> List[Tuple[int, List[Tuple[bool, int]]]]:
    return [(c, [(not d, idx) for d, idx in reversed(seq)]) for c, seq in op]


def normal_order_linop_prod(op_left, op_right, anticomm: bool = False) -> Dict[Tuple, int]:
    out: Dict[Tuple, int] = defaultdict(int)
    for c1, s1 in op_left:
        for c2, s2 in op_right:
            pc = c1 * c2
            if pc == 0:
                continue
            terms = anticommutator_normal_order(s1, s2) if anticomm else car_normal_order(list(s1) + list(s2))
            for k, v in terms.items():
                out[k] += pc * v
    res = {k: v for k, v in out.items() if v != 0}
    for k in res:
        if k[0] not in ("0", "1", "2"):
            raise VerificationError(f"Unexpected higher-body CAR term: {k}")
    return res


_CAR_PROD_CACHE: Dict[Tuple[int, str, int, int], Dict[Tuple, int]] = {}


# ==============================================================================
# 3. SPARSE-ACTIVE PURE-STDLIB CAR MODEL (ZERO POINT-GROUP TRUST!)
# ==============================================================================

class ZeroFloatCARModel:
    def __init__(self, K: int, n_elec: int, level: str, singlet: bool):
        if not isinstance(K, int) or isinstance(K, bool) or K < 1:
            raise VerificationError(f"Invalid K={K!r}")
        if (
            not isinstance(n_elec, int)
            or isinstance(n_elec, bool)
            or n_elec < 2
            or (n_elec & 1) != 0
            or n_elec > 2 * K
        ):
            raise VerificationError(
                f"Invalid n_elec={n_elec!r} for Sz=0 model with K={K} (must be even integer in [2, 2K])"
            )
        self.K = K
        self.n_elec = n_elec
        self.na = n_elec // 2
        self.nb = n_elec - self.na
        if self.na != self.nb or self.na + self.nb != self.n_elec:
            raise VerificationError(f"Particle-number split violation: na={self.na}, nb={self.nb}, n_elec={self.n_elec}")
        self.level = level
        self.singlet = singlet

        self.aa_pairs = list(combinations(range(K), 2))
        self.aa_idx = {p: i for i, p in enumerate(self.aa_pairs)}
        self.n_aa = len(self.aa_pairs)
        self.sym_pairs = [(p, q) for p in range(K) for q in range(p, K)]
        self.sym_idx = {p: i for i, p in enumerate(self.sym_pairs)}
        self.n_sym = len(self.sym_pairs)
        self.anti_pairs = list(combinations(range(K), 2))
        self.anti_idx = {p: i for i, p in enumerate(self.anti_pairs)}
        self.n_anti = len(self.anti_pairs)

        self.var_map: Dict[Tuple[str, int, int], int] = {}
        self.var_list: List[Tuple[str, int, int]] = []
        for tag, dim in (("aa", self.n_aa), ("ab_sym", self.n_sym), ("ab_anti", self.n_anti)):
            for i in range(dim):
                for j in range(i, dim):
                    idx = len(self.var_list)
                    self.var_list.append((tag, i, j))
                    self.var_map[(tag, i, j)] = idx
                    self.var_map[(tag, j, i)] = idx
        self.n_vars = len(self.var_list)

        self.dab_expr: Dict[Tuple[int, int, int, int], Dict[int, Fraction]] = {}
        for p in range(K):
            for q in range(K):
                for r in range(K):
                    for s in range(K):
                        self.dab_expr[(p, q, r, s)] = self._build_dab(p, q, r, s)

        self.gamma_expr: Dict[Tuple[int, int], Dict[int, Fraction]] = {}
        inv_nb = Fraction(1, self.nb)
        for p in range(K):
            for r in range(K):
                acc: Dict[int, Fraction] = defaultdict(Fraction)
                for q in range(K):
                    for vid, coef in self.dab_expr[(p, q, r, q)].items():
                        acc[vid] += inv_nb * coef
                clean = {k: v for k, v in acc.items() if v != 0}
                self.gamma_expr[(2 * p, 2 * r)] = clean
                self.gamma_expr[(2 * p + 1, 2 * r + 1)] = clean

        self.eq_rows: List[Tuple[str, Dict[int, Fraction], Fraction]] = []
        self._build_eqs()
        self.block_specs: Dict[str, Tuple[List, List, bool]] = {}
        self._build_block_specs()

    def _build_dab(self, p: int, q: int, r: int, s: int) -> Dict[int, Fraction]:
        res: Dict[int, Fraction] = defaultdict(Fraction)
        if p == q:
            u1s, cs1, u1a, ca1 = self.sym_idx[(p, p)], Fraction(1), None, Fraction(0)
        elif p < q:
            u1s, cs1, u1a, ca1 = self.sym_idx[(p, q)], Fraction(1, 2), self.anti_idx[(p, q)], Fraction(1, 2)
        else:
            u1s, cs1, u1a, ca1 = self.sym_idx[(q, p)], Fraction(1, 2), self.anti_idx[(q, p)], Fraction(-1, 2)
        if r == s:
            u2s, cs2, u2a, ca2 = self.sym_idx[(r, r)], Fraction(1), None, Fraction(0)
        elif r < s:
            u2s, cs2, u2a, ca2 = self.sym_idx[(r, s)], Fraction(1, 2), self.anti_idx[(r, s)], Fraction(1, 2)
        else:
            u2s, cs2, u2a, ca2 = self.sym_idx[(s, r)], Fraction(1, 2), self.anti_idx[(s, r)], Fraction(-1, 2)
        res[self.var_map[("ab_sym", u1s, u2s)]] += cs1 * cs2
        if u1a is not None and u2a is not None:
            res[self.var_map[("ab_anti", u1a, u2a)]] += ca1 * ca2
        return {k: v for k, v in res.items() if v != 0}

    def car_to_affine(self, car_terms: Dict[Tuple, int]) -> Tuple[Fraction, Dict[int, Fraction]]:
        const = Fraction(0)
        lin: Dict[int, Fraction] = defaultdict(Fraction)
        for key, coef in car_terms.items():
            c = Fraction(coef)
            if key[0] == "0":
                const += c
            elif key[0] == "1":
                p, q = key[1], key[2]
                if (p & 1) == (q & 1):
                    for vid, gcoef in self.gamma_expr[(p, q)].items():
                        lin[vid] += c * gcoef
            elif key[0] == "2":
                p, q, r, s = key[1], key[2], key[3], key[4]
                sp_p, sp_q, sp_r, sp_s = p & 1, q & 1, r & 1, s & 1
                if sp_p + sp_q != sp_r + sp_s:
                    continue
                op_p, op_q, op_r, op_s = p >> 1, q >> 1, r >> 1, s >> 1
                if (sp_p == 0 and sp_q == 0) or (sp_p == 1 and sp_q == 1):
                    lin[self.var_map[("aa", self.aa_idx[(op_p, op_q)], self.aa_idx[(op_r, op_s)])]] += c
                else:
                    sgn = 1
                    if sp_p == 0:
                        a1, b1 = op_p, op_q
                    else:
                        a1, b1 = op_q, op_p
                        sgn = -sgn
                    if sp_r == 0:
                        a2, b2 = op_r, op_s
                    else:
                        a2, b2 = op_s, op_r
                        sgn = -sgn
                    for vid, dcoef in self.dab_expr[(a1, b1, a2, b2)].items():
                        lin[vid] += c * sgn * dcoef
            else:
                raise VerificationError(f"Unexpected CAR key: {key}")
        return const, {k: v for k, v in lin.items() if v != 0}

    def _build_eqs(self) -> None:
        K = self.K
        row_ab: Dict[int, Fraction] = defaultdict(Fraction)
        for p in range(K):
            for q in range(K):
                for vid, coef in self.dab_expr[(p, q, p, q)].items():
                    row_ab[vid] += coef
        self.eq_rows.append(("Tr_D_ab", {k: v for k, v in row_ab.items() if v != 0}, Fraction(self.na * self.nb)))

        if self.na == 1:
            for i in range(self.n_aa):
                for j in range(i, self.n_aa):
                    self.eq_rows.append((f"zero_aa_{i}_{j}", {self.var_map[("aa", i, j)]: Fraction(1)}, Fraction(0)))
        else:
            for p in range(K):
                for r in range(p, K):
                    row: Dict[int, Fraction] = defaultdict(Fraction)
                    for q in range(K):
                        if q == p or q == r:
                            continue
                        sgn = 1
                        if p < q:
                            i1 = self.aa_idx[(p, q)]
                        else:
                            i1 = self.aa_idx[(q, p)]
                            sgn = -sgn
                        if r < q:
                            i2 = self.aa_idx[(r, q)]
                        else:
                            i2 = self.aa_idx[(q, r)]
                            sgn = -sgn
                        row[self.var_map[("aa", i1, i2)]] += Fraction(sgn)
                    for vid, gcoef in self.gamma_expr[(2 * p, 2 * r)].items():
                        row[vid] -= Fraction(self.na - 1) * gcoef
                    rc = {k: v for k, v in row.items() if v != 0}
                    if rc:
                        self.eq_rows.append((f"contract_aa_{p}_{r}", rc, Fraction(0)))
        if self.singlet:
            row_s2: Dict[int, Fraction] = defaultdict(Fraction)
            for p in range(K):
                for q in range(K):
                    for vid, coef in self.dab_expr[(p, q, q, p)].items():
                        row_s2[vid] += coef
            self.eq_rows.append(("Singlet_S2_zero", {k: v for k, v in row_s2.items() if v != 0}, Fraction(self.na)))

    def _reg(self, name: str, ops: List, anticomm: bool = False) -> None:
        if ops:
            self.block_specs[name] = (ops, [dag_linop(o) for o in ops], anticomm)

    def _build_block_specs(self) -> None:
        K = self.K
        if self.na >= 2:
            self._reg("D_aa", [[(1, [(False, 2 * q), (False, 2 * p)])] for (p, q) in self.aa_pairs])
        self._reg("D_ab_sym", [
            [(1, [(False, 2 * p + 1), (False, 2 * p)])] if p == q else
            [(1, [(False, 2 * q + 1), (False, 2 * p)]), (1, [(False, 2 * p + 1), (False, 2 * q)])]
            for (p, q) in self.sym_pairs
        ])
        if self.n_anti > 0:
            self._reg("D_ab_anti", [
                [(1, [(False, 2 * q + 1), (False, 2 * p)]), (-1, [(False, 2 * p + 1), (False, 2 * q)])]
                for (p, q) in self.anti_pairs
            ])
        if self.n_aa > 0 and (self.K - self.na) >= 2:
            self._reg("Q_aa", [[(1, [(True, 2 * q), (True, 2 * p)])] for (p, q) in self.aa_pairs])
        self._reg("Q_ab_sym", [
            [(1, [(True, 2 * p + 1), (True, 2 * p)])] if p == q else
            [(1, [(True, 2 * q + 1), (True, 2 * p)]), (1, [(True, 2 * p + 1), (True, 2 * q)])]
            for (p, q) in self.sym_pairs
        ])
        if self.n_anti > 0:
            self._reg("Q_ab_anti", [
                [(1, [(True, 2 * q + 1), (True, 2 * p)]), (-1, [(True, 2 * p + 1), (True, 2 * q)])]
                for (p, q) in self.anti_pairs
            ])
        self._reg("G_0_plus", [
            [(1, [(True, 2 * p), (False, 2 * q)]), (1, [(True, 2 * p + 1), (False, 2 * q + 1)])]
            for p in range(K) for q in range(K)
        ])
        g0_m = [
            [(1, [(True, 2 * p), (False, 2 * p)]), (-1, [(True, 2 * p + 1), (False, 2 * p + 1)]),
             (-1, [(True, 0), (False, 0)]), (1, [(True, 1), (False, 1)])]
            for p in range(1, K)
        ] + [
            [(1, [(True, 2 * p), (False, 2 * q)]), (-1, [(True, 2 * p + 1), (False, 2 * q + 1)])]
            for p in range(K) for q in range(K) if p != q
        ]
        self._reg("G_0_minus", g0_m)
        self._reg("G_ab", [[(1, [(True, 2 * p), (False, 2 * q + 1)])] for p in range(K) for q in range(K)])
        if self.level in ("DQGT1", "DQGT1T2"):
            if K >= 3:
                self._reg("T1_aaa", [
                    [(1, [(False, 2 * r), (False, 2 * q), (False, 2 * p)])]
                    for (p, q, r) in combinations(range(K), 3)
                ], anticomm=True)
            if K >= 2:
                self._reg("T1_aab", [
                    [(1, [(False, 2 * r + 1), (False, 2 * q), (False, 2 * p)])]
                    for (p, q) in self.aa_pairs for r in range(K)
                ], anticomm=True)
        if self.level == "DQGT1T2" and K >= 2:
            self._reg("T2_aab", [
                [(1, [(True, 2 * r + 1), (False, 2 * q), (False, 2 * p)])]
                for (p, q) in self.aa_pairs for r in range(K)
            ], anticomm=True)
            t2_m = (
                [[(1, [(True, 2 * r), (False, 2 * q), (False, 2 * p)])] for (p, q) in self.aa_pairs for r in range(K)]
                + [[(1, [(True, 2 * r + 1), (False, 2 * q + 1), (False, 2 * p)])] for p in range(K) for q in range(K) for r in range(K)]
            )
            self._reg("T2_mhalf", t2_m, anticomm=True)

    def hamiltonian_vector(self, h_int: List[List[int]], eri_4d: List[List[List[List[int]]]], scale: int) -> Dict[int, Fraction]:
        K = self.K
        c_vec: Dict[int, Fraction] = defaultdict(Fraction)
        for p in range(K):
            for q in range(K):
                hpq = h_int[p][q]
                if hpq != 0:
                    val = Fraction(2 * hpq, scale)
                    for vid, gcoef in self.gamma_expr[(2 * p, 2 * q)].items():
                        c_vec[vid] += val * gcoef
        for p in range(K):
            for q in range(K):
                for r in range(K):
                    for s in range(K):
                        v_int = eri_4d[p][q][r][s]
                        if v_int == 0:
                            continue
                        w = Fraction(v_int, 2 * scale)
                        for vid, dcoef in self.dab_expr[(p, r, q, s)].items():
                            c_vec[vid] += 2 * w * dcoef
                        if p != r and q != s:
                            sgn = 1
                            if p < r:
                                i1 = self.aa_idx[(p, r)]
                            else:
                                i1 = self.aa_idx[(r, p)]
                                sgn = -sgn
                            if q < s:
                                i2 = self.aa_idx[(q, s)]
                            else:
                                i2 = self.aa_idx[(s, q)]
                                sgn = -sgn
                            c_vec[self.var_map[("aa", i1, i2)]] += 2 * w * sgn
        return {k: v for k, v in c_vec.items() if v != 0}


# ==============================================================================
# 4. PURE-INTEGER SLATER-CONDON FCI RAYLEIGH & EXACT SINGLET S^2 == 0 VERIFIER
# ==============================================================================

def exact_integer_fci_rayleigh_and_spin(
    K: int, n_elec: int, h_int: List[List[int]],
    eri_4d: List[List[List[List[int]]]], ecore_int: int,
    scale: int, v_int: List[int], require_singlet: bool,
) -> Fraction:
    if (
        not isinstance(n_elec, int)
        or isinstance(n_elec, bool)
        or n_elec < 2
        or (n_elec & 1) != 0
        or n_elec > 2 * K
    ):
        raise VerificationError(
            f"FCI n_elec={n_elec!r} invalid for Sz=0 with K={K} (must be even in [2, 2K])"
        )
    na = n_elec // 2
    nb = n_elec - na
    if na != nb or na + nb != n_elec:
        raise VerificationError(f"FCI Sz=0 occupation mismatch: na={na}, nb={nb}, n_elec={n_elec}")
    a_dets = list(combinations(range(K), na))
    b_dets = list(combinations(range(K), nb))
    if not a_dets or not b_dets or len(a_dets[0]) + len(b_dets[0]) != n_elec:
        raise VerificationError(f"FCI determinant occupation mismatch for K={K}, n_elec={n_elec}")
    Na, Nb = len(a_dets), len(b_dets)
    if not isinstance(v_int, list) or len(v_int) != Na * Nb:
        raise VerificationError(f"FCI witness length {len(v_int) if isinstance(v_int, list) else -1} != {Na * Nb}")
    for x in v_int:
        if not isinstance(x, int) or isinstance(x, bool):
            raise VerificationError(f"Non-integer entry in v_int_fci: {x!r}")
    denom_norm = sum(x * x for x in v_int)
    if denom_norm <= 0:
        raise VerificationError("FCI witness is zero vector!")
    a_idx = {d: i for i, d in enumerate(a_dets)}
    b_idx = {d: i for i, d in enumerate(b_dets)}

    def build_singles(dets, d2i):
        by_pq: Dict[Tuple[int, int], List[Tuple[int, int, int]]] = defaultdict(list)
        for j, det in enumerate(dets):
            occ = set(det)
            for pos_q, q in enumerate(det):
                rem = list(det[:pos_q]) + list(det[pos_q + 1:])
                for p in range(K):
                    if p == q or p not in occ:
                        nl = sorted(rem + [p])
                        pos_p = nl.index(p)
                        sgn = -1 if ((pos_q + pos_p) & 1) else 1
                        by_pq[(p, q)].append((d2i[tuple(nl)], j, sgn))
        return by_pq

    a_sing = build_singles(a_dets, a_idx)
    b_sing = build_singles(b_dets, b_idx)

    h_eff_2 = [[2 * h_int[p][q] - sum(eri_4d[p][r][r][q] for r in range(K)) for q in range(K)] for p in range(K)]
    V = [[v_int[ia * Nb + ib] for ib in range(Nb)] for ia in range(Na)]

    def frob_dot(A: List[List[int]], B: List[List[int]]) -> int:
        tot = 0
        for ia in range(Na):
            ra, rb = A[ia], B[ia]
            for ib in range(Nb):
                tot += ra[ib] * rb[ib]
        return tot

    EV: Dict[Tuple[int, int], List[List[int]]] = {}
    s2_num = na * denom_norm if require_singlet else 0
    for p in range(K):
        for q in range(K):
            Ma = [[0] * Nb for _ in range(Na)]
            for ia, ja, sgn in a_sing.get((p, q), ()):
                row_m = Ma[ia]
                row_v = V[ja]
                if sgn == 1:
                    for ib in range(Nb):
                        row_m[ib] += row_v[ib]
                else:
                    for ib in range(Nb):
                        row_m[ib] -= row_v[ib]
            Mb = [[0] * Nb for _ in range(Na)]
            for ib, jb, sgn in b_sing.get((p, q), ()):
                if sgn == 1:
                    for ia in range(Na):
                        Mb[ia][ib] += V[ia][jb]
                else:
                    for ia in range(Na):
                        Mb[ia][ib] -= V[ia][jb]
            if require_singlet:
                s2_num -= frob_dot(Ma, Mb)
            EV[(p, q)] = [[Ma[ia][ib] + Mb[ia][ib] for ib in range(Nb)] for ia in range(Na)]

    if require_singlet and s2_num != 0:
        raise VerificationError(
            f"Singlet spin-purity violation: exact integer <v|S^2|v> = {s2_num} != 0 (triplet/higher-spin contamination!)"
        )

    num_2 = 2 * ecore_int * denom_norm
    for p in range(K):
        for q in range(K):
            h2 = h_eff_2[p][q]
            if h2 != 0:
                num_2 += h2 * frob_dot(V, EV[(p, q)])
    for p in range(K):
        for q in range(K):
            for r in range(K):
                for s in range(K):
                    v_e = eri_4d[p][q][r][s]
                    if v_e != 0:
                        num_2 += v_e * frob_dot(EV[(q, p)], EV[(r, s)])
    return Fraction(num_2, 2 * scale * denom_norm)


def unpack_eri_4d(K: int, eri_sparse: Sequence[Sequence[int]]) -> List[List[List[List[int]]]]:
    if not isinstance(eri_sparse, list):
        raise VerificationError("eri_sparse_8fold must be a list")
    eri = [[[[0] * K for _ in range(K)] for _ in range(K)] for _ in range(K)]
    for entry in eri_sparse:
        if not isinstance(entry, list) or len(entry) != 5:
            raise VerificationError(f"Malformed ERI entry: {entry!r}")
        p, q, r, s, v = entry
        for idx in (p, q, r, s):
            if not isinstance(idx, int) or isinstance(idx, bool) or idx < 0 or idx >= K:
                raise VerificationError(f"ERI index out of range [0,{K}): {entry!r}")
        if not isinstance(v, int) or isinstance(v, bool):
            raise VerificationError(f"Non-integer ERI value: {entry!r}")
        for (a, b, c, d) in (
            (p, q, r, s), (q, p, r, s), (p, q, s, r), (q, p, s, r),
            (r, s, p, q), (s, r, p, q), (r, s, q, p), (s, r, q, p),
        ):
            eri[a][b][c][d] = v
    return eri


EXPECTED_VT6_CERT_SHA256 = "5dbbb2e6a7b0102faaf7c6f80a7a2ee296c0a5a62ecde3eb68a3ba9dcc4f460e"

# Canonical SHA-256 of [K, scale, ecore_int, h_int, eri_4d] -> (molecule, basis, geom_label, K, n_elec)
EXPECTED_HAMILTONIAN_META: Dict[str, Tuple[str, str, str, int, int]] = {
    "c8683837ecb9bca21552a695c899159b9c2d1d69d97370f5cf950c2d0e345892": ("N2", "STO-3G CAS(6e,6o)", "R=1.10 A", 6, 6),
    "79c0cbf3b61a4de2aa77b9b03a05176666e67fa9678e599e80beaa0a2af0c11a": ("N2", "STO-3G CAS(6e,6o)", "R=1.40 A", 6, 6),
    "5eef34722cace41404f176b8b1368ac2066442d696c96cf0b5c4e2339b60bf18": ("N2", "STO-3G CAS(6e,6o)", "R=1.80 A", 6, 6),
    "5c8bbf6f4945240bac8cad4275874e4d5b237b5b69463672c37eb50126475336": ("N2", "STO-3G CAS(6e,6o)", "R=2.20 A", 6, 6),
    "873bb41361350cced51e557bfe9fa4d76ab9a9aaaefefdcf3965179dcef7dccc": ("N2", "STO-3G CAS(6e,6o)", "R=3.00 A", 6, 6),
    "209929dd28b73ce7bd2dba5dd114f060a2c70a83514752fc72d5e6a51edae174": ("BeH2", "STO-3G frozen-1s CAS(4e,6o)", "linear eq (x=0.00, y=2.540 Bohr)", 6, 4),
    "6f66aee17b1080727ef800066c484b7b7e9189a61a059a1d591e4666b9e6db3b": ("BeH2", "STO-3G frozen-1s CAS(4e,6o)", "C2v avoided-crossing TS (x=2.85, y=1.229 Bohr)", 6, 4),
    "61a30b5913a3ee58aa878a879c63f74e0dc9e9d61cef08b81a6beeb7689dc4dd": ("BeH2", "STO-3G frozen-1s CAS(4e,6o)", "separated Be+H2 (x=4.00, y=0.700 Bohr)", 6, 4),
    "e9774c92516a2a5431270f96018553e4aa145c12f48bd8ecdfb2cb68efb1bd0b": ("HF", "STO-3G full all-electron (10e,6o)", "R=0.917 A", 6, 10),
    "cbcbbeeda710f90dac1c5cb24ce62d1e365410cc127fd39b44e75d68fe2fab59": ("HF", "STO-3G full all-electron (10e,6o)", "R=2.000 A", 6, 10),
}


def compute_hamiltonian_sha256(
    K: int, scale: int, ecore_int: int, h_int: List[List[int]], eri_4d: List[List[List[List[int]]]]
) -> str:
    payload = json.dumps([K, scale, ecore_int, h_int, eri_4d], separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


# ==============================================================================
# 5. FULL CERTIFICATE & ENERGY WINDOW VERIFICATION
# ==============================================================================

_MODEL_CACHE: Dict[Tuple[int, int, str, bool], ZeroFloatCARModel] = {}


def get_model(K: int, n_elec: int, level: str, singlet: bool) -> ZeroFloatCARModel:
    key = (K, n_elec, level, singlet)
    if key not in _MODEL_CACHE:
        _MODEL_CACHE[key] = ZeroFloatCARModel(K, n_elec, level, singlet)
    return _MODEL_CACHE[key]


def verify_molecular_cert(cert: Dict[str, object]) -> Dict[str, object]:
    cid = cert["case_id"]
    molecule = cert.get("molecule")
    basis = cert.get("basis")
    geom_label = cert.get("geom_label")
    for fname, fval in (("case_id", cid), ("molecule", molecule), ("basis", basis), ("geom_label", geom_label)):
        if not isinstance(fval, str) or len(fval) == 0:
            raise VerificationError(f"{cid}: missing/invalid metadata string {fname}={fval!r}")
    K = cert["K"]
    n_elec = cert["n_elec"]
    if not isinstance(K, int) or isinstance(K, bool) or K < 1:
        raise VerificationError(f"{cid}: invalid K={K!r}")
    if (
        not isinstance(n_elec, int)
        or isinstance(n_elec, bool)
        or n_elec < 2
        or (n_elec & 1) != 0
        or n_elec > 2 * K
    ):
        raise VerificationError(
            f"{cid}: invalid n_elec={n_elec!r} for Sz=0 sector with K={K} (must be even in [2, 2K])"
        )
    level = cert["level"]
    singlet = cert["singlet"]
    if not isinstance(singlet, bool):
        raise VerificationError(f"{cid}: singlet must be bool, got {singlet!r}")
    scale = cert["scale"]
    if not isinstance(scale, int) or isinstance(scale, bool) or scale <= 0:
        raise VerificationError(f"{cid}: invalid scale={scale!r}")
    ecore_int = cert["ecore_int"]
    if not isinstance(ecore_int, int) or isinstance(ecore_int, bool):
        raise VerificationError(f"{cid}: invalid ecore_int={ecore_int!r}")
    h_int = cert["h_int"]
    if not isinstance(h_int, list) or len(h_int) != K:
        raise VerificationError(f"{cid}: h_int row count mismatch")
    for p in range(K):
        row = h_int[p]
        if not isinstance(row, list) or len(row) != K:
            raise VerificationError(f"{cid}: h_int col count mismatch at row {p}")
        for q in range(K):
            v = row[q]
            if not isinstance(v, int) or isinstance(v, bool):
                raise VerificationError(f"{cid}: non-integer h_int[{p}][{q}]={v!r}")
    for p in range(K):
        for q in range(p + 1, K):
            if h_int[p][q] != h_int[q][p]:
                raise VerificationError(f"{cid}: asymmetric h_int at ({p},{q})")
    eri_4d = unpack_eri_4d(K, cert["eri_sparse_8fold"])

    ham_sha = compute_hamiltonian_sha256(K, scale, ecore_int, h_int, eri_4d)
    if ham_sha not in EXPECTED_HAMILTONIAN_META:
        raise VerificationError(f"{cid}: unrecognized Hamiltonian SHA-256={ham_sha}")
    exp_meta = EXPECTED_HAMILTONIAN_META[ham_sha]
    got_meta = (molecule, basis, geom_label, K, n_elec)
    if got_meta != exp_meta:
        raise VerificationError(
            f"{cid}: Hamiltonian provenance mismatch for SHA-256={ham_sha[:16]}: "
            f"claimed={got_meta} != expected={exp_meta}"
        )

    model = get_model(K, n_elec, level, singlet)
    c_dict = model.hamiltonian_vector(h_int, eri_4d, scale)

    lam_raw = cert["lam_eq"]
    if not isinstance(lam_raw, list) or len(lam_raw) != len(model.eq_rows):
        raise VerificationError(
            f"{cid}: lam_eq length {len(lam_raw) if isinstance(lam_raw, list) else -1} != {len(model.eq_rows)}"
        )
    lam_frac = [parse_exact_rat(v) for v in lam_raw]

    blocks_dict = cert["blocks"]
    if not isinstance(blocks_dict, dict) or set(blocks_dict.keys()) != set(model.block_specs.keys()):
        raise VerificationError(
            f"{cid}: block set mismatch {set(blocks_dict.keys()) if isinstance(blocks_dict, dict) else None} != {set(model.block_specs.keys())}"
        )

    res_vec: Dict[int, Fraction] = defaultdict(Fraction)
    for vid, val in c_dict.items():
        res_vec[vid] += val
    E_lb_elec = Fraction(0)
    for r_idx, (_, rdict, rhs) in enumerate(model.eq_rows):
        lv = lam_frac[r_idx]
        if lv != 0:
            E_lb_elec -= lv * rhs
            for vid, coef in rdict.items():
                res_vec[vid] += lv * coef

    max_dim = 0
    max_R_bits = 0
    max_M_bits = 0
    total_sectors = 0

    for bname, (ops, dags, anticomm) in model.block_specs.items():
        bcert = blocks_dict[bname]
        dim = len(ops)
        if bcert.get("dim") != dim:
            raise VerificationError(f"{cid}:{bname}: dim mismatch {bcert.get('dim')} != {dim}")
        if dim > max_dim:
            max_dim = dim
        den = bcert.get("den")
        if not isinstance(den, int) or isinstance(den, bool) or den <= 0:
            raise VerificationError(f"{cid}:{bname}: invalid den={den!r}")

        Q_sparse, rb, mb = verify_block_diag_and_reconstruct(bcert)
        if rb > max_R_bits:
            max_R_bits = rb
        if mb > max_M_bits:
            max_M_bits = mb
        total_sectors += len(bcert.get("sectors", []))

        for (i, j), q_ij in Q_sparse.items():
            w_ij = Fraction(q_ij, den)
            mult = w_ij if i == j else (2 * w_ij)
            ckey = (K, bname, i, j)
            car = _CAR_PROD_CACHE.get(ckey)
            if car is None:
                car = normal_order_linop_prod(dags[i], ops[j], anticomm=anticomm)
                _CAR_PROD_CACHE[ckey] = car
            c0, lin = model.car_to_affine(car)
            if c0 != 0:
                E_lb_elec -= c0 * mult
            for vid, coef in lin.items():
                res_vec[vid] -= coef * mult

    for vid in range(model.n_vars):
        if res_vec.get(vid, Fraction(0)) != 0:
            raise VerificationError(f"{cid}: non-zero dual stationarity residual at var {vid}: {res_vec[vid]}")

    E_lb_calc = E_lb_elec + Fraction(ecore_int, scale)
    E_lb_claimed = parse_exact_rat(cert["E_lb_exact"])
    if E_lb_calc != E_lb_claimed:
        raise VerificationError(f"{cid}: E_lb mismatch calc={E_lb_calc} != claimed={E_lb_claimed}")

    E_up_calc = exact_integer_fci_rayleigh_and_spin(
        K, n_elec, h_int, eri_4d, ecore_int, scale, cert["v_int_fci"], require_singlet=singlet
    )
    E_up_claimed = parse_exact_rat(cert["E_up_exact"])
    if E_up_calc != E_up_claimed:
        raise VerificationError(f"{cid}: E_up mismatch calc={E_up_calc} != claimed={E_up_claimed}")

    if E_lb_calc > E_up_calc:
        raise VerificationError(f"{cid}: bound inversion E_lb={E_lb_calc} > E_up={E_up_calc}")

    return {
        "case_id": cid, "molecule": molecule, "basis": basis, "geom_label": geom_label,
        "ham_sha256": ham_sha, "K": K, "n_elec": n_elec, "level": level, "singlet": singlet,
        "max_dim": max_dim, "total_sectors": total_sectors,
        "max_R_bits": max_R_bits, "max_M_bits": max_M_bits,
        "E_lb": E_lb_calc, "E_up": E_up_calc, "gap": E_up_calc - E_lb_calc,
    }


def default_vt6_cert_path() -> Path:
    return Path(__file__).resolve().parent.joinpath("cert_vt6_chem_t2.json")


def verify_vt6_n2_r110_reference(vt6_ref: Dict[str, object], vt6_cert_path: Path) -> Dict[str, object]:
    if not isinstance(vt6_ref, dict):
        raise VerificationError("Missing vt6_proved_n2_r110_ref")
    ref_cid = vt6_ref.get("case_id")
    if ref_cid != "N2_R1.10_DQGT1T2":
        raise VerificationError(f"Unexpected VT-6 ref case_id: {ref_cid!r}")
    claimed_sha = vt6_ref.get("cert_sha256")
    if claimed_sha != EXPECTED_VT6_CERT_SHA256:
        raise VerificationError(
            f"VT-6 ref cert_sha256 mismatch: claimed={claimed_sha!r} != pinned={EXPECTED_VT6_CERT_SHA256}"
        )
    if not vt6_cert_path.is_file():
        raise VerificationError(f"VT-6 reference certificate file missing: {vt6_cert_path}")
    vt6_bytes = vt6_cert_path.read_bytes()
    actual_sha = hashlib.sha256(vt6_bytes).hexdigest()
    if actual_sha != EXPECTED_VT6_CERT_SHA256:
        raise VerificationError(
            f"VT-6 file SHA-256 mismatch: disk={actual_sha} != pinned={EXPECTED_VT6_CERT_SHA256}"
        )
    vt6_data = load_zero_float_json(vt6_bytes.decode("utf-8"))
    vt6_certs = vt6_data.get("certificates")
    if not isinstance(vt6_certs, list):
        raise VerificationError("VT-6 file missing certificates list")
    matches = [c for c in vt6_certs if isinstance(c, dict) and c.get("case_id") == ref_cid]
    if len(matches) != 1:
        raise VerificationError(f"Expected unique {ref_cid} in VT-6 file, found {len(matches)}")

    # Independently re-verify N2_R1.10_DQGT1T2 from scratch (CAR stationarity + Rump PD + FCI UB)!
    vt6_res = verify_molecular_cert(matches[0])

    vt6_lb_claimed = parse_exact_rat(vt6_ref["E_lb_exact"])
    vt6_up_claimed = parse_exact_rat(vt6_ref["E_up_exact"])
    if vt6_lb_claimed > vt6_up_claimed:
        raise VerificationError("VT-6 ref bound inversion")
    if vt6_lb_claimed != vt6_res["E_lb"]:
        raise VerificationError(
            f"Forged VT-6 ref E_lb_exact: claimed={vt6_lb_claimed} != independently_verified={vt6_res['E_lb']}"
        )
    if vt6_up_claimed != vt6_res["E_up"]:
        raise VerificationError(
            f"Forged VT-6 ref E_up_exact: claimed={vt6_up_claimed} != independently_verified={vt6_res['E_up']}"
        )
    return vt6_res


def verify_full_bundle(
    data: Dict[str, object], verbose: bool = True, vt6_cert_path: Path | None = None
) -> None:
    if data.get("schema") != "VT6B_MULTIREFERENCE_CURVES_DQGT1T2_ZERO_FLOAT_V1":
        raise VerificationError(f"Unexpected schema: {data.get('schema')!r}")

    certs = data.get("certificates")
    if not isinstance(certs, list) or len(certs) < 8:
        raise VerificationError("Missing or insufficient certificates list")

    verified: Dict[str, Dict[str, object]] = {}
    if verbose:
        print("=== PART 1: SPIN-ADAPTED DQGT1T2 (306x306) ZERO-FLOAT CERTIFICATES ===")
    for c in certs:
        t0 = time.perf_counter_ns()
        res = verify_molecular_cert(c)
        dt_ms = (time.perf_counter_ns() - t0) // 1_000_000
        if res["case_id"] in verified:
            raise VerificationError(f"Duplicate case_id: {res['case_id']}")
        verified[res["case_id"]] = res
        if verbose:
            i64_tag = "i64<=62b" if res["max_M_bits"] <= 62 else f"M={res['max_M_bits']}b"
            s_tag = "S=0(0/1)" if res["singlet"] else "Sz=0    "
            print(
                f"  [PASS] {res['case_id']:30s} | {s_tag} | max={res['max_dim']:3d} | sec={res['total_sectors']:2d} | "
                f"R<={res['max_R_bits']:2d}b {i64_tag:8s} | res=0/1 | "
                f"E_LB={format_fixed_ha(res['E_lb'])} <= E_UP={format_fixed_ha(res['E_up'])} | "
                f"gap={format_fixed_mha(res['gap'])} mHa | {dt_ms}ms"
            )

    ref_path = default_vt6_cert_path() if vt6_cert_path is None else vt6_cert_path
    t_ref = time.perf_counter_ns()
    vt6_res = verify_vt6_n2_r110_reference(data.get("vt6_proved_n2_r110_ref"), ref_path)
    dt_ref_ms = (time.perf_counter_ns() - t_ref) // 1_000_000
    if vt6_res["case_id"] in verified:
        raise VerificationError(f"Duplicate case_id with VT-6 ref: {vt6_res['case_id']}")
    verified[vt6_res["case_id"]] = vt6_res
    if verbose:
        i64_tag = "i64<=62b" if vt6_res["max_M_bits"] <= 62 else f"M={vt6_res['max_M_bits']}b"
        print(
            f"  [PASS] {vt6_res['case_id']:30s} | VT6-REF  | max={vt6_res['max_dim']:3d} | sec={vt6_res['total_sectors']:2d} | "
            f"R<={vt6_res['max_R_bits']:2d}b {i64_tag:8s} | res=0/1 | "
            f"E_LB={format_fixed_ha(vt6_res['E_lb'])} <= E_UP={format_fixed_ha(vt6_res['E_up'])} | "
            f"gap={format_fixed_mha(vt6_res['gap'])} mHa | {dt_ref_ms}ms [re-verified from VT-6]"
        )

    windows = data.get("energy_windows")
    if not isinstance(windows, list) or len(windows) == 0:
        raise VerificationError("Missing energy_windows")
    expected_ext_ref = f"VT-6:cert_vt6_chem_t2.json:sha256={EXPECTED_VT6_CERT_SHA256}"
    if verbose:
        print("\n=== PART 2: CERTIFIED ZERO-FLOAT BARRIERS & DISSOCIATION ENERGY WINDOWS ===")
    for w in windows:
        wid = w["window_id"]
        lo_id = w["low_case_id"]
        hi_id = w["high_case_id"]
        if lo_id not in verified or hi_id not in verified:
            raise VerificationError(f"Window {wid} references unverified case ({lo_id}, {hi_id})")
        lo_res = verified[lo_id]
        hi_res = verified[hi_id]
        lo_sig = (lo_res["molecule"], lo_res["basis"], lo_res["n_elec"], lo_res["K"])
        hi_sig = (hi_res["molecule"], hi_res["basis"], hi_res["n_elec"], hi_res["K"])
        if lo_sig != hi_sig:
            raise VerificationError(
                f"Window {wid} cross-system/basis mismatch: low={lo_sig} != high={hi_sig}"
            )
        if "external_proved_ref" in w and w["external_proved_ref"] != expected_ext_ref:
            raise VerificationError(
                f"Window {wid} external_proved_ref mismatch: {w['external_proved_ref']!r} != {expected_ext_ref!r}"
            )
        lo_calc = hi_res["E_lb"] - lo_res["E_up"]
        hi_calc = hi_res["E_up"] - lo_res["E_lb"]
        lo_clm = parse_exact_rat(w["delta_E_lb_exact"])
        hi_clm = parse_exact_rat(w["delta_E_ub_exact"])
        if lo_calc != lo_clm or hi_calc != hi_clm:
            raise VerificationError(
                f"Window {wid} mismatch: calc=[{lo_calc}, {hi_calc}] != claimed=[{lo_clm}, {hi_clm}]"
            )
        if lo_calc <= 0 or lo_calc > hi_calc:
            raise VerificationError(f"Window {wid} non-positive or inverted: [{lo_calc}, {hi_calc}]")
        if verbose:
            print(
                f"  [PASS] {wid:40s} | [{format_fixed_ha(lo_calc)}, {format_fixed_ha(hi_calc)}] Ha "
                f"| width={format_fixed_mha(hi_calc - lo_calc)} mHa"
            )


# ==============================================================================
# 6. ADVERSARIAL MUTATION SUITE (16/16 MUST BE REJECTED!)
# ==============================================================================

def run_adversarial_mutations(raw_text: str, clean_data: Dict[str, object]) -> None:
    print("\n=== ADVERSARIAL MUTATION SUITE (16/16 MUST BE REJECTED) ===")
    mutations = []
    big_shift = 1_000_000_000_000

    # M1: JSON float injection
    def m1():
        bad_text = raw_text.replace('"dim":306', '"dim":306.0', 1)
        load_zero_float_json(bad_text)
    mutations.append(("M1_json_float_injection", m1))

    # M2: Rump lower-triangular diagonal s tamper on N2_R1.40 T2_mhalf
    def m2():
        d = copy.deepcopy(clean_data)
        c = [x for x in d["certificates"] if x["case_id"] == "N2_R1.40_DQGT1T2"][0]
        c["blocks"]["T2_mhalf"]["sectors"][0]["rump"]["R_tril"][0] += 1
        verify_full_bundle(d, verbose=False)
    mutations.append(("M2_rump_R_diag_tamper_N2_140", m2))

    # M3: Non-bijective permutation in Rump congruence on BeH2_TS_x2.85_singlet
    def m3():
        d = copy.deepcopy(clean_data)
        c = [x for x in d["certificates"] if x["case_id"] == "BeH2_TS_x2.85_singlet_DQGT1T2"][0]
        sec = max(c["blocks"]["T2_mhalf"]["sectors"], key=lambda s: len(s["indices"]))
        sec["rump"]["perm"][0] = sec["rump"]["perm"][1]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M3_rump_non_bijective_perm_BeH2_TS", m3))

    # M4: Destroy PD on N2_R1.80 306x306 T2_mhalf sector
    def m4():
        d = copy.deepcopy(clean_data)
        c = [x for x in d["certificates"] if x["case_id"] == "N2_R1.80_DQGT1T2"][0]
        c["blocks"]["T2_mhalf"]["sectors"][0]["S_triu"][0] -= big_shift
        verify_full_bundle(d, verbose=False)
    mutations.append(("M4_sector_psd_violation_N2_180", m4))

    # M5: Destroy PD on HF_R2.000 T2_mhalf sector
    def m5():
        d = copy.deepcopy(clean_data)
        c = [x for x in d["certificates"] if x["case_id"] == "HF_R2.000_DQGT1T2"][0]
        sec = max(c["blocks"]["T2_mhalf"]["sectors"], key=lambda s: len(s["indices"]))
        sec["S_triu"][0] -= big_shift
        verify_full_bundle(d, verbose=False)
    mutations.append(("M5_sector_psd_violation_HF_200", m5))

    # M6: Dual stationarity violation on N2_R2.20
    def m6():
        d = copy.deepcopy(clean_data)
        c = [x for x in d["certificates"] if x["case_id"] == "N2_R2.20_DQGT1T2"][0]
        c["lam_eq"][0][0] += 1
        verify_full_bundle(d, verbose=False)
    mutations.append(("M6_stationarity_violation_N2_220", m6))

    # M7: Inflate E_lb_exact on N2_R3.00
    def m7():
        d = copy.deepcopy(clean_data)
        c = [x for x in d["certificates"] if x["case_id"] == "N2_R3.00_DQGT1T2"][0]
        elb = parse_exact_rat(c["E_lb_exact"]) + Fraction(1, 10000)
        c["E_lb_exact"] = [elb.numerator, elb.denominator]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M7_inflated_E_lb_N2_300", m7))

    # M8: Falsify FCI upper bound E_up_exact on BeH2_eq_x0.00
    def m8():
        d = copy.deepcopy(clean_data)
        c = [x for x in d["certificates"] if x["case_id"] == "BeH2_eq_x0.00_DQGT1T2"][0]
        eup = parse_exact_rat(c["E_up_exact"]) - Fraction(1, 10000)
        c["E_up_exact"] = [eup.numerator, eup.denominator]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M8_falsified_FCI_ub_BeH2_eq", m8))

    # M9: Triplet spin contamination injected into BeH2_TS_x2.85_singlet v_int_fci!
    def m9():
        d = copy.deepcopy(clean_data)
        c = [x for x in d["certificates"] if x["case_id"] == "BeH2_TS_x2.85_singlet_DQGT1T2"][0]
        # Asymmetric off-diagonal perturbation breaks S^2 == 0!
        c["v_int_fci"][1] += 1
        verify_full_bundle(d, verbose=False)
    mutations.append(("M9_triplet_contamination_BeH2_TS_S0", m9))

    # M10: Drop T2_mhalf block from BeH2_sep_x4.00
    def m10():
        d = copy.deepcopy(clean_data)
        c = [x for x in d["certificates"] if x["case_id"] == "BeH2_sep_x4.00_DQGT1T2"][0]
        del c["blocks"]["T2_mhalf"]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M10_missing_block_T2_mhalf_BeH2_sep", m10))

    # M11: Tamper N2 triple-bond dissociation energy window (3.00 - 1.10)
    def m11():
        d = copy.deepcopy(clean_data)
        w = [x for x in d["energy_windows"] if x["window_id"] == "N2_triple_bond_3.00_minus_1.10"][0]
        lo = parse_exact_rat(w["delta_E_lb_exact"]) + Fraction(1, 10000)
        w["delta_E_lb_exact"] = [lo.numerator, lo.denominator]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M11_tampered_N2_dissoc_window", m11))

    # M12: Tamper BeH2 forward insertion barrier window (TS - sep)
    def m12():
        d = copy.deepcopy(clean_data)
        w = [x for x in d["energy_windows"] if x["window_id"] == "BeH2_fwd_insertion_barrier_TS_minus_sep"][0]
        hi = parse_exact_rat(w["delta_E_ub_exact"]) - Fraction(1, 10000)
        w["delta_E_ub_exact"] = [hi.numerator, hi.denominator]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M12_tampered_BeH2_barrier_window", m12))

    # M13: Forged VT-6 N2 R=1.10 reference (raise E_lb and recompute all N2 windows consistently!)
    def m13():
        d = copy.deepcopy(clean_data)
        ref = d["vt6_proved_n2_r110_ref"]
        new_lb = parse_exact_rat(ref["E_lb_exact"]) + Fraction(1, 100000)
        ref["E_lb_exact"] = [new_lb.numerator, new_lb.denominator]
        by_cid = {c["case_id"]: c for c in d["certificates"]}
        for w in d["energy_windows"]:
            if w["low_case_id"] == ref["case_id"]:
                hi_up = parse_exact_rat(by_cid[w["high_case_id"]]["E_up_exact"])
                new_hi = hi_up - new_lb
                w["delta_E_ub_exact"] = [new_hi.numerator, new_hi.denominator]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M13_forged_vt6_ref", m13))

    # M14: Cross-molecule window (BeH2_eq minus N2_R1.40 with exact recomputed bounds)
    def m14():
        d = copy.deepcopy(clean_data)
        by_cid = {c["case_id"]: c for c in d["certificates"]}
        c_lo = by_cid["N2_R1.40_DQGT1T2"]
        c_hi = by_cid["BeH2_eq_x0.00_DQGT1T2"]
        lo_val = parse_exact_rat(c_hi["E_lb_exact"]) - parse_exact_rat(c_lo["E_up_exact"])
        hi_val = parse_exact_rat(c_hi["E_up_exact"]) - parse_exact_rat(c_lo["E_lb_exact"])
        d["energy_windows"].append({
            "window_id": "FORGED_cross_molecule_BeH2_minus_N2",
            "low_case_id": c_lo["case_id"],
            "high_case_id": c_hi["case_id"],
            "delta_E_lb_exact": [lo_val.numerator, lo_val.denominator],
            "delta_E_ub_exact": [hi_val.numerator, hi_val.denominator],
        })
        verify_full_bundle(d, verbose=False)
    mutations.append(("M14_cross_molecule_window", m14))

    # M15: Tamper n_elec parity on N2_R1.40 (6 -> 7)
    def m15():
        d = copy.deepcopy(clean_data)
        c = [x for x in d["certificates"] if x["case_id"] == "N2_R1.40_DQGT1T2"][0]
        c["n_elec"] = 7
        verify_full_bundle(d, verbose=False)
    mutations.append(("M15_n_elec_tamper", m15))

    # M16: Swap geom_label between N2_R1.40 and N2_R1.80
    def m16():
        d = copy.deepcopy(clean_data)
        c1 = [x for x in d["certificates"] if x["case_id"] == "N2_R1.40_DQGT1T2"][0]
        c2 = [x for x in d["certificates"] if x["case_id"] == "N2_R1.80_DQGT1T2"][0]
        c1["geom_label"], c2["geom_label"] = c2["geom_label"], c1["geom_label"]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M16_geom_label_swap", m16))

    for name, fn in mutations:
        try:
            fn()
        except VerificationError as exc:
            print(f"  [REJECTED OK] {name:38s} -> {exc}")
        else:
            raise VerificationError(f"MUTATION FAILED TO REJECT: {name}!")
    print(f"  -> ALL {len(mutations)}/{len(mutations)} ADVERSARIAL MUTATIONS REJECTED!")


def main() -> None:
    ast_self_audit()
    cert_path = Path(__file__).resolve().parent.joinpath("cert_vt6b_curves.json")
    if len(sys.argv) > 1 and not sys.argv[1].startswith("--"):
        cert_path = Path(sys.argv[1])
    raw_bytes = cert_path.read_bytes()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    raw_text = raw_bytes.decode("utf-8")

    t0 = time.perf_counter_ns()
    data = load_zero_float_json(raw_text)
    print(f"VT-6B ZERO-FLOAT VERIFIER (python -O safe: __debug__={__debug__})")
    print(f"Certificate: {cert_path.name} ({len(raw_bytes):,} bytes, SHA256={sha})")
    verify_full_bundle(data, verbose=True)
    dt_ms = (time.perf_counter_ns() - t0) // 1_000_000
    print(
        f"\n[ZERO-FLOAT PASS] Full verification completed in {dt_ms // 1000}.{dt_ms % 1000:03d}s "
        f"with 0 floats, 0 '/' divisions, 0 '**' powers, 0 Bareiss, 0 external libs!"
    )

    if "--test-mutations" in sys.argv:
        run_adversarial_mutations(raw_text, data)


if __name__ == "__main__":
    main()
