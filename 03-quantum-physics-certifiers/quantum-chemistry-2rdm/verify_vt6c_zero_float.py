#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""
STANDALONE 100% ZERO-FLOAT, ZERO-DIV, ZERO-POW, ZERO-BAREISS, PURE-STDLIB VERIFIER
FOR VT-6C SPLIT-VALENCE & CORRELATION-CONSISTENT K = 8..12 (16..24 SPIN-ORBITAL)
MOLECULAR 2-RDM CERTIFICATES (DQG, DQGT1, & 736x736 DQGT1T2).

Trust-Base Guarantees:
  - ZERO floats: AST self-audit enforces 0 float literals, 0 references to `float`,
    0 true-division `/` (`ast.Div`), 0 exponentiation `**` (`ast.Pow`) / `pow()`,
    and 0 forbidden numeric/external libraries.
  - ZERO bare `assert` statements (100% identical enforcement under `python -O`).
  - ZERO Bareiss LDL^T divisions anywhere! Every dual PSD block is certified by
    exact integer symmetry/spin-adapted block-diagonal sector reconstruction +
    Pivoted Rump congruence M = R (P S P^T) R^T verified strictly PD by SDD or
    Brauer Ovals (plus optional exact integer rank-reduction scale_num * S == B^T S_red B).
  - ZERO point-group symmetry trusted by the verifier! Every molecular dual
    certificate is checked for exact `0/1` CAR normal-ordered dual stationarity
    across ALL spin-orbital variables (`1,478` at K=8; `3,610` at K=10; `6,348` at K=12),
    exact rational dual lower bound E_lb, exact pure-integer Slater-Condon FCI
    Rayleigh upper bound E_up, E_lb <= E_up, and exact rational chemical energy
    enclosure windows!
  - Exact provenance & metadata hardening:
      * Strict even `n_elec` parity and determinant occupation (`na + nb == n_elec`,
        `len(det_a) + len(det_b) == n_elec`, `fci_dim == C(K, na)^2`) in both the CAR
        dual model and the pure-integer Slater-Condon FCI engine.
      * Cryptographic SHA-256 binding of `(molecule, basis, geom_label, K, n_elec)` to
        the exact canonical rationalized Hamiltonian `(K, scale, ecore_int, h_int, eri_4d)`.
      * Strict `(molecule, basis, n_elec, K)` equality across both endpoints of every
        energy enclosure window (blocks cross-basis / cross-molecule windows).
  - Includes `--test-mutations` adversarial suite (13/13 mutations must be REJECTED).

Cold standalone invocation:
  python -I -X utf8 -B -O verify_vt6c_zero_float.py --test-mutations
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
# 0. HARD ZERO-FLOAT / ZERO-DIV / ZERO-POW / ZERO-ASSERT / ZERO-EXTERNAL AUDIT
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


def _pow10_int(decimals: int) -> int:
    p = 1
    for _ in range(decimals):
        p *= 10
    return p


def format_fixed_mha(frac_ha: Fraction, decimals: int = 4) -> str:
    neg = frac_ha < 0
    f = -frac_ha if neg else frac_ha
    pow10 = _pow10_int(decimals)
    scaled = f * 1000 * pow10 * 2 + 1
    val = scaled.numerator // (2 * scaled.denominator)
    whole = val // pow10
    rem = val % pow10
    sign = "-" if neg else ""
    return f"{sign}{whole}.{rem:0{decimals}d}"


def format_fixed_ha(frac_ha: Fraction, decimals: int = 8) -> str:
    neg = frac_ha < 0
    f = -frac_ha if neg else frac_ha
    pow10 = _pow10_int(decimals)
    scaled = f * pow10 * 2 + 1
    val = scaled.numerator // (2 * scaled.denominator)
    whole = val // pow10
    rem = val % pow10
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
        Qi = Q[i]
        for j in range(i, dim):
            v = triu[idx]
            if not isinstance(v, int) or isinstance(v, bool):
                raise VerificationError(f"Non-integer matrix entry at ({i},{j}): {v!r}")
            idx += 1
            Qi[j] = v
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
        Ri = R[i]
        for j in range(i + 1):
            v = tril[idx]
            if not isinstance(v, int) or isinstance(v, bool):
                raise VerificationError(f"Non-integer R entry at ({i},{j}): {v!r}")
            if i == j and v != s:
                raise VerificationError(
                    f"Rump lower-triangular diagonal mismatch at ({i},{i}): got {v}, expected s={s}"
                )
            idx += 1
            Ri[j] = v
    return R


def verify_rump_pd_int(Q_int: List[List[int]], rump: Dict[str, object]) -> Tuple[str, int, int]:
    """
    100% pure-integer verification of Pivoted Rump Inverse-Factor Congruence:
      1. perm is a valid bijection on {0, ..., n-1}
      2. R is lower-triangular with constant positive integer diagonal s > 0 (det(R) = s^n > 0)
      3. M := R (P Q P^T) R^T satisfies EITHER:
           - 'rump_sdd':    M_ii > sum_{j != i} |M_ij| for all i, OR
           - 'rump_brauer': M_ii > 0 for all i AND M_ii * M_jj > r_i * r_j for all i < j!
    Unconditionally proves Q_int > 0 over R with ZERO divisions and ZERO floats!
    """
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
        Mi = M[i]
        for j in range(i, n):
            acc = 0
            for k, rjk in R_nz[j]:
                acc += RQi[k] * rjk
            Mi[j] = acc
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
            Sa = S[a]
            for b in range(a, m):
                v = Sa[b]
                if v != 0:
                    Q_sparse[(ia, indices[b])] += v

    return {k: v for k, v in Q_sparse.items() if v != 0}, max_rb, max_mb


# ==============================================================================
# 2. FAST PURE-INTEGER CAR NORMAL ORDERING ENGINE (ZERO FLOATS!)
# ==============================================================================

def _sort_parity_small(arr: List[int]) -> Tuple[Tuple[int, ...], int]:
    n = len(arr)
    if n == 1:
        return (arr[0],), 1
    if n == 2:
        a, b = arr[0], arr[1]
        if a < b:
            return (a, b), 1
        return (b, a), -1
    if n == 3:
        a, b, c = arr[0], arr[1], arr[2]
        p = 1
        if a > b:
            a, b = b, a
            p = -p
        if b > c:
            b, c = c, b
            p = -p
        if a > b:
            a, b = b, a
            p = -p
        return (a, b, c), p
    a = list(arr)
    swaps = 0
    for i in range(n):
        for j in range(i + 1, n):
            if a[i] > a[j]:
                a[i], a[j] = a[j], a[i]
                swaps += 1
    return tuple(a), (-1 if (swaps & 1) else 1)


def car_normal_order(ops: Sequence[Tuple[bool, int]]) -> Dict[Tuple, int]:
    terms: Dict[Tuple[Tuple[bool, int], ...], int] = {tuple(ops): 1}
    finished: Dict[Tuple, int] = defaultdict(int)
    while terms:
        seq, coef = terms.popitem()
        if coef == 0:
            continue
        inv_idx = -1
        L = len(seq)
        for k in range(L - 1):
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
        n_dag = 0
        for d, _ in seq:
            if d:
                n_dag += 1
        n_ann = L - n_dag
        if n_dag != n_ann:
            raise VerificationError(f"CAR number-conserving violation: n_dag={n_dag} != n_ann={n_ann}")
        if n_dag == 0:
            finished[("0",)] += coef
            continue
        dags = [seq[k][1] for k in range(n_dag)]
        anns = [seq[k][1] for k in range(n_dag, L)]
        if n_dag == 1:
            finished[("1", dags[0], anns[0])] += coef
        elif n_dag == 2:
            if dags[0] == dags[1] or anns[0] == anns[1]:
                continue
            sd, pd = _sort_parity_small(dags)
            sa, pa = _sort_parity_small(anns)
            finished[("2", sd[0], sd[1], sa[0], sa[1])] += coef * pd * (-pa)
        else:
            if len(set(dags)) < n_dag or len(set(anns)) < n_ann:
                continue
            sd, pd = _sort_parity_small(dags)
            sa, pa = _sort_parity_small(anns)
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
# 4. SPARSE PURE-INTEGER SLATER-CONDON FCI RAYLEIGH QUOTIENT VERIFIER
# ==============================================================================

_SINGLES_CACHE: Dict[Tuple[int, int], Tuple[int, Dict[Tuple[int, int], Dict[int, List[Tuple[int, int]]]]]] = {}


def get_singles_by_j(K: int, na: int):
    key = (K, na)
    if key not in _SINGLES_CACHE:
        dets = list(combinations(range(K), na))
        N = len(dets)
        d2i = {d: i for i, d in enumerate(dets)}
        by_pq_j: Dict[Tuple[int, int], Dict[int, List[Tuple[int, int]]]] = {}
        for p in range(K):
            for q in range(K):
                by_pq_j[(p, q)] = defaultdict(list)
        for j, det in enumerate(dets):
            occ = set(det)
            for pos_q, q in enumerate(det):
                rem = list(det[:pos_q]) + list(det[pos_q + 1:])
                for p in range(K):
                    if p == q or p not in occ:
                        nl = sorted(rem + [p])
                        pos_p = nl.index(p)
                        sgn = -1 if ((pos_q + pos_p) & 1) else 1
                        by_pq_j[(p, q)][j].append((d2i[tuple(nl)], sgn))
        _SINGLES_CACHE[key] = (N, {k: dict(v) for k, v in by_pq_j.items()})
    return _SINGLES_CACHE[key]


def exact_integer_fci_rayleigh_sparse(
    K: int, n_elec: int, h_int: List[List[int]],
    eri_4d: List[List[List[List[int]]]], ecore_int: int,
    scale: int, v_int_sparse: Sequence[Sequence[int]],
    claimed_fci_dim: object = None,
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
    first_det = tuple(range(na))
    if len(first_det) + len(first_det) != n_elec:
        raise VerificationError(f"Determinant occupation mismatch: 2*{len(first_det)} != {n_elec}")
    N, by_pq_j = get_singles_by_j(K, na)
    dim_fci = N * N
    if claimed_fci_dim is not None:
        if not isinstance(claimed_fci_dim, int) or isinstance(claimed_fci_dim, bool) or claimed_fci_dim != dim_fci:
            raise VerificationError(f"fci_dim mismatch: claimed={claimed_fci_dim!r} != exact={dim_fci}")
    if not isinstance(v_int_sparse, list) or len(v_int_sparse) == 0:
        raise VerificationError("FCI sparse witness missing or empty")
    V_sp: Dict[int, int] = {}
    prev_idx = -1
    denom_norm = 0
    for pair in v_int_sparse:
        if not isinstance(pair, list) or len(pair) != 2:
            raise VerificationError(f"Invalid sparse FCI entry: {pair!r}")
        idx, val = pair
        if not isinstance(idx, int) or isinstance(idx, bool) or idx < 0 or idx >= dim_fci:
            raise VerificationError(f"FCI index out of range: {idx!r} for dim={dim_fci}")
        if idx <= prev_idx:
            raise VerificationError(f"FCI sparse indices must be strictly increasing at {idx}")
        if not isinstance(val, int) or isinstance(val, bool) or val == 0:
            raise VerificationError(f"FCI sparse value must be non-zero int, got {val!r}")
        prev_idx = idx
        V_sp[idx] = val
        denom_norm += val * val
    if denom_norm <= 0:
        raise VerificationError("FCI witness is zero vector")

    h_eff_2 = [[2 * h_int[p][q] - sum(eri_4d[p][r][r][q] for r in range(K)) for q in range(K)] for p in range(K)]

    # Pre-split sparse V indices into (ja, jb, val)
    v_items = [(idx // N, idx % N, val) for idx, val in V_sp.items()]
    EV: Dict[Tuple[int, int], Dict[int, int]] = {}
    for p in range(K):
        for q in range(K):
            acc: Dict[int, int] = defaultdict(int)
            bj = by_pq_j[(p, q)]
            for ja, jb, val in v_items:
                la = bj.get(ja)
                if la:
                    for ia, sgn in la:
                        acc[ia * N + jb] += sgn * val
                lb = bj.get(jb)
                if lb:
                    for ib, sgn in lb:
                        acc[ja * N + ib] += sgn * val
            EV[(p, q)] = {k: v for k, v in acc.items() if v != 0}

    def sp_dot(A: Dict[int, int], B: Dict[int, int]) -> int:
        if len(A) > len(B):
            A, B = B, A
        tot = 0
        for k, va in A.items():
            vb = B.get(k)
            if vb:
                tot += va * vb
        return tot

    num_2 = 2 * ecore_int * denom_norm
    for p in range(K):
        for q in range(K):
            h2 = h_eff_2[p][q]
            if h2 != 0:
                num_2 += h2 * sp_dot(V_sp, EV[(p, q)])
    for p in range(K):
        for q in range(K):
            for r in range(K):
                for s in range(K):
                    ve = eri_4d[p][q][r][s]
                    if ve != 0:
                        num_2 += ve * sp_dot(EV[(q, p)], EV[(r, s)])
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


# Canonical SHA-256 of [K, scale, ecore_int, h_int, eri_4d] -> (molecule, basis, geom_label, K, n_elec)
EXPECTED_HAMILTONIAN_META: Dict[str, Tuple[str, str, str, int, int]] = {
    "6581195ca6d84b074ad0a4ab9e99898ab1c8b7d3c2de923f00b20ebbb988d14f": ("H4", "6-31G (full 4e,8o)", "sq 1.50x1.50A", 8, 4),
    "10bc374051832d11584e0a8d46f8209077b2ea7971d5c82b959a01465dea0fec": ("H4", "6-31G (full 4e,8o)", "rect 1.50x2.20A", 8, 4),
    "272f4da32415efcfea17c938c5181275f1662ee78828e55f9e5af71e40704478": ("H4", "6-31G (full 4e,8o)", "lin R=1.00A", 8, 4),
    "d40a35c78c3099edebf40655114e325731589070e48b67abeb864e67fc90dbdd": ("LiH", "6-31G CAS(4e,8o)", "R=1.60A", 8, 4),
    "94faffa0043921be12d6077baa98b5180eee377f019bba83768e0d08038ea81f": ("LiH", "6-31G CAS(4e,8o)", "R=3.20A", 8, 4),
    "fdf6c34e0d743128ba4ee97a3866a31e4445b0fdf275a488660c1c31da62f99a": ("LiH", "6-31G CAS(2e,10o) fc", "R=1.60A", 10, 2),
    "0d0a2ec087dfa178237583e3ccdf4a501bf257f780458684ce230a79c12cbe2a": ("LiH", "6-31G CAS(2e,10o) fc", "R=3.20A", 10, 2),
    "c0026199b5d844963c4d48cb0280f9b0c151db56ab86684db0d216aa42d58fec": ("H2O", "6-31G CAS(8e,8o)", "R=0.9572A 104.52d", 8, 8),
    "45c5e2c874ecd162b1313f653750164967ee85f96f2e261de4e670250e4bab98": ("He2", "cc-pVDZ (full 4e,10o)", "R=1.20A", 10, 4),
    "28449f6381770b948088e17f4712d8cffb308d527e2115e3a321585a715fc62d": ("He2", "cc-pVDZ (full 4e,10o)", "R=1.50A", 10, 4),
    "3c59cec428623f387b1c370b87422f9e85e8d85da489e66e9865923da858e6a5": ("H4", "6-311G (full 4e,12o)", "sq 1.50x1.50A", 12, 4),
    "97e3a943b2a310106a5caba73a8ebc9ea259a4adeade2524525203841210f1a4": ("H4", "6-311G (full 4e,12o)", "rect 1.50x2.20A", 12, 4),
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

    E_up_calc = exact_integer_fci_rayleigh_sparse(
        K, n_elec, h_int, eri_4d, ecore_int, scale, cert["v_int_fci_sparse"],
        claimed_fci_dim=cert.get("fci_dim"),
    )
    E_up_claimed = parse_exact_rat(cert["E_up_exact"])
    if E_up_calc != E_up_claimed:
        raise VerificationError(f"{cid}: E_up mismatch calc={E_up_calc} != claimed={E_up_claimed}")

    if E_lb_calc > E_up_calc:
        raise VerificationError(f"{cid}: bound inversion E_lb={E_lb_calc} > E_up={E_up_calc}")

    return {
        "case_id": cid, "molecule": molecule, "basis": basis, "geom_label": geom_label,
        "ham_sha256": ham_sha, "K": K, "n_elec": n_elec, "level": level,
        "n_vars": model.n_vars, "max_dim": max_dim, "total_sectors": total_sectors,
        "max_R_bits": max_R_bits, "max_M_bits": max_M_bits,
        "E_lb": E_lb_calc, "E_up": E_up_calc, "gap": E_up_calc - E_lb_calc,
    }


def verify_full_bundle(data: Dict[str, object], verbose: bool = True) -> None:
    if data.get("schema") != "VT6C_K8_K12_SPLIT_VALENCE_2RDM_ZERO_FLOAT_V1":
        raise VerificationError(f"Unexpected schema: {data.get('schema')!r}")

    certs = data.get("certificates")
    if not isinstance(certs, list) or len(certs) < 10:
        raise VerificationError("Missing or insufficient certificates list")

    verified: Dict[str, Dict[str, object]] = {}
    if verbose:
        print("=== PART 1: SPLIT-VALENCE & cc-pVDZ K = 8..12 ZERO-FLOAT 2-RDM CERTIFICATES ===")
    for c in certs:
        t0 = time.perf_counter_ns()
        res = verify_molecular_cert(c)
        dt_ms = (time.perf_counter_ns() - t0) // 1_000_000
        if res["case_id"] in verified:
            raise VerificationError(f"Duplicate case_id: {res['case_id']}")
        verified[res["case_id"]] = res
        if verbose:
            i64_tag = "i64<=62b" if res["max_M_bits"] <= 62 else f"M={res['max_M_bits']}b"
            print(
                f"  [PASS] {res['case_id']:29s} | K={res['K']:2d} {res['level']:7s} | "
                f"maxblk={res['max_dim']:3d} | vars={res['n_vars']:4d} | "
                f"R<={res['max_R_bits']:2d}b {i64_tag:8s} | res=0/1 | "
                f"gap={format_fixed_mha(res['gap']):>7s} mHa | {dt_ms:4d}ms"
            )

    windows = data.get("energy_windows")
    if not isinstance(windows, list) or len(windows) == 0:
        raise VerificationError("Missing energy_windows")
    if verbose:
        print("\n=== PART 2: CERTIFIED ZERO-FLOAT CHEMICAL ENERGY ENCLOSURE WINDOWS ===")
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
                f"  [PASS] {wid:32s} | [{format_fixed_ha(lo_calc)}, {format_fixed_ha(hi_calc)}] Ha "
                f"| width={format_fixed_mha(hi_calc - lo_calc)} mHa"
            )


# ==============================================================================
# 6. ADVERSARIAL MUTATION SUITE (13/13 MUST BE REJECTED!)
# ==============================================================================

def run_adversarial_mutations(raw_text: str, clean_data: Dict[str, object]) -> None:
    print("\n=== ADVERSARIAL MUTATION SUITE (13/13 MUST BE REJECTED) ===")
    mutations = []
    by_id = {c["case_id"]: idx for idx, c in enumerate(clean_data["certificates"])}

    def m1():
        bad_text = raw_text.replace('"dim":736', '"dim":736.0', 1)
        load_zero_float_json(bad_text)
    mutations.append(("M1_json_float_injection", m1))

    def m2():
        d = copy.deepcopy(clean_data)
        c = d["certificates"][by_id["H4_631G_sq_DQGT1T2"]]
        c["blocks"]["T2_mhalf"]["sectors"][0]["rump"]["R_tril"][0] += 1
        verify_full_bundle(d, verbose=False)
    mutations.append(("M2_rump_R_diag_tamper_736", m2))

    def m3():
        d = copy.deepcopy(clean_data)
        c = d["certificates"][by_id["He2_ccPVDZ_R1.20_K10_DQGT1"]]
        sec = c["blocks"]["T1_aab"]["sectors"][0]
        sec["rump"]["perm"][0] = sec["rump"]["perm"][1]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M3_rump_non_bijective_perm_K10_450", m3))

    def m4():
        d = copy.deepcopy(clean_data)
        c = d["certificates"][by_id["H4_631G_sq_DQGT1T2"]]
        c["blocks"]["T2_mhalf"]["sectors"][0]["S_triu"][0] -= 1000000000000
        verify_full_bundle(d, verbose=False)
    mutations.append(("M4_sector_psd_violation_736", m4))

    def m5():
        d = copy.deepcopy(clean_data)
        c = d["certificates"][by_id["H4_6311G_sq_K12_DQG"]]
        c["blocks"]["G_0_plus"]["sectors"][0]["S_triu"][0] -= 1000000000000
        verify_full_bundle(d, verbose=False)
    mutations.append(("M5_sector_psd_violation_K12_144", m5))

    def m6():
        d = copy.deepcopy(clean_data)
        c = d["certificates"][by_id["He2_ccPVDZ_R1.20_K10_DQGT1"]]
        c["lam_eq"][0][0] += 1
        verify_full_bundle(d, verbose=False)
    mutations.append(("M6_stationarity_violation_K10_3610v", m6))

    def m7():
        d = copy.deepcopy(clean_data)
        c = d["certificates"][by_id["H2O_631G_eq_CAS8e8o_DQGT1"]]
        elb = parse_exact_rat(c["E_lb_exact"]) + Fraction(1, 10000)
        c["E_lb_exact"] = [elb.numerator, elb.denominator]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M7_inflated_E_lb_H2O_K8", m7))

    def m8():
        d = copy.deepcopy(clean_data)
        c = d["certificates"][by_id["LiH_631G_R1.60_CAS4e8o_DQGT1"]]
        eup = parse_exact_rat(c["E_up_exact"]) - Fraction(1, 10000)
        c["E_up_exact"] = [eup.numerator, eup.denominator]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M8_falsified_FCI_ub_LiH_K8", m8))

    def m9():
        d = copy.deepcopy(clean_data)
        c = d["certificates"][by_id["He2_ccPVDZ_R1.20_K10_DQGT1"]]
        del c["blocks"]["T1_aab"]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M9_missing_block_T1_aab_K10", m9))

    def m10():
        d = copy.deepcopy(clean_data)
        w0 = d["energy_windows"][0]
        lo = parse_exact_rat(w0["delta_E_lb_exact"]) + Fraction(1, 10000)
        w0["delta_E_lb_exact"] = [lo.numerator, lo.denominator]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M10_tampered_energy_window", m10))

    def m11():
        d = copy.deepcopy(clean_data)
        c = d["certificates"][by_id["H4_631G_sq_DQG"]]
        c["n_elec"] = 5
        verify_full_bundle(d, verbose=False)
    mutations.append(("M11_n_elec_tamper", m11))

    def m12():
        d = copy.deepcopy(clean_data)
        c_sq = d["certificates"][by_id["H4_631G_sq_DQG"]]
        c_rect = d["certificates"][by_id["H4_631G_rect_DQG"]]
        c_sq["geom_label"], c_rect["geom_label"] = c_rect["geom_label"], c_sq["geom_label"]
        verify_full_bundle(d, verbose=False)
    mutations.append(("M12_geom_label_swap", m12))

    def m13():
        d = copy.deepcopy(clean_data)
        c_lo = d["certificates"][by_id["H4_6311G_rect_K12_DQG"]]
        c_hi = d["certificates"][by_id["H4_631G_sq_DQG"]]
        lo_val = parse_exact_rat(c_hi["E_lb_exact"]) - parse_exact_rat(c_lo["E_up_exact"])
        hi_val = parse_exact_rat(c_hi["E_up_exact"]) - parse_exact_rat(c_lo["E_lb_exact"])
        d["energy_windows"].append({
            "window_id": "FORGED_cross_basis_631G_sq_minus_6311G_rect",
            "low_case_id": c_lo["case_id"],
            "high_case_id": c_hi["case_id"],
            "delta_E_lb_exact": [lo_val.numerator, lo_val.denominator],
            "delta_E_ub_exact": [hi_val.numerator, hi_val.denominator],
        })
        verify_full_bundle(d, verbose=False)
    mutations.append(("M13_cross_basis_window", m13))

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
    cert_path = Path(__file__).resolve().parent.joinpath("cert_vt6c_k8.json")
    if len(sys.argv) > 1 and not sys.argv[1].startswith("--"):
        cert_path = Path(sys.argv[1])
    raw_bytes = cert_path.read_bytes()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    raw_text = raw_bytes.decode("utf-8")

    t0 = time.perf_counter_ns()
    data = load_zero_float_json(raw_text)
    print(f"VT-6C ZERO-FLOAT VERIFIER (python -O safe: __debug__={__debug__})")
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
