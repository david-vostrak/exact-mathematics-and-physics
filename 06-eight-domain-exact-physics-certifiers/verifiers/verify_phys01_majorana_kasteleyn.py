# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostrak. Licensed under the Apache License, Version 2.0.
"""
Zero-Float Exact Rational Verifier: Physics #1
Topological Superconductors (Disordered Kitaev Majorana BdG Z2 Pfaffian),
Exact Kasteleyn Dimer Enumeration (Planar Polycyclic Hydrocarbons), and
Extended Gate: BC-Specific Operator-Norm / Chemical-Potential Stability Radii.

Zero-float contract: pure integer arithmetic and exact Fraction (no float,
no ast.Div, no assert, no __future__, no external packages).
"""

import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple


def check(cond: bool, msg: str = "verification failed") -> None:
    if not cond:
        raise RuntimeError(msg)


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    check(b.numerator != 0, "division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def frac_to_dec(x: Fraction, places: int = 8, round_up: bool = False) -> str:
    """True signed outward floor/ceiling decimal formatter."""
    s = 10 ** places
    q, rem = divmod(x.numerator * s, x.denominator)
    if round_up and rem != 0:
        q += 1
    if q < 0:
        aq = -q
        return f"-{aq // s}.{aq % s:0{places}d}"
    return f"{q // s}.{q % s:0{places}d}"


def is_skew_symmetric_int(A: List[List[int]]) -> bool:
    n = len(A)
    for i in range(n):
        if len(A[i]) != n or A[i][i] != 0:
            return False
        for j in range(i + 1, n):
            if A[i][j] != -A[j][i]:
                return False
    return True


def bareiss_det_int(M: List[List[int]]) -> int:
    """Exact fraction-free Bareiss determinant over Z."""
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign = 1
    prev_pivot = 1
    for k in range(n):
        if A[k][k] == 0:
            swap_row = -1
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    swap_row = r
                    break
            if swap_row == -1:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                if k > 0:
                    if num % prev_pivot != 0:
                        raise AssertionError("Bareiss exact divisibility violated")
                    num = num // prev_pivot
                A[i][j] = num
        prev_pivot = piv
    return sign * A[n - 1][n - 1]


def bareiss_pfaffian_int(M: List[List[int]]) -> int:
    """
    Exact fraction-free integer Pfaffian for a 2m x 2m skew-symmetric matrix
    via the Galbiati-Maffioli / Parlett-Reid integer-preserving elimination:
      a'_{ij} = (p_k * a_{ij} - a_{2k,i} * a_{2k+1,j} + a_{2k,j} * a_{2k+1,i}) // p_{k-1}
    with exact divisibility checked at every step.
    """
    if not is_skew_symmetric_int(M):
        raise ValueError("Matrix is not skew-symmetric over Z")
    n = len(M)
    if n % 2 != 0:
        return 0
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign = 1
    prev_pivot = 1
    m = n // 2
    for k in range(m):
        r = 2 * k
        piv_col = -1
        for j in range(r + 1, n):
            if A[r][j] != 0:
                piv_col = j
                break
        if piv_col == -1:
            return 0
        if piv_col != r + 1:
            A[r + 1], A[piv_col] = A[piv_col], A[r + 1]
            for row in A:
                row[r + 1], row[piv_col] = row[piv_col], row[r + 1]
            sign = -sign
        piv = A[r][r + 1]
        for i in range(r + 2, n):
            a_ri = A[r][i]
            a_r1i = A[r + 1][i]
            for j in range(i + 1, n):
                num = piv * A[i][j] - a_ri * A[r + 1][j] + A[r][j] * a_r1i
                if k > 0:
                    if num % prev_pivot != 0:
                        raise AssertionError("Pfaffian Bareiss divisibility violated")
                    num = num // prev_pivot
                A[i][j] = num
                A[j][i] = -num
        prev_pivot = piv
    return sign * prev_pivot


def sign_int(x: int) -> int:
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


def is_spd_exact(A: List[List[Fraction]]) -> bool:
    """Exact rational LDL^T strict positive definiteness check (no pivoting needed for SPD)."""
    n = len(A)
    M = [row[:] for row in A]
    for k in range(n):
        piv = M[k][k]
        if piv <= Fraction(0, 1):
            return False
        for i in range(k + 1, n):
            rik = M[i][k]
            if rik != Fraction(0, 1):
                fac = frac_div(rik, piv)
                for j in range(i, n):
                    val = M[i][j] - fac * M[k][j]
                    M[i][j] = val
                    M[j][i] = val
    return True


def build_kitaev_majorana_matrix(
    L: int,
    mu_nums: List[int],
    t_num: int,
    delta_num: int,
    bc_sign: int,
) -> List[List[int]]:
    """
    Exact integer skew-symmetric Majorana BdG matrix A (size 2L x 2L) for the
    disordered Kitaev chain H = (i/2) sum gamma^T A gamma with all parameters
    cleared by common denominator D.
    """
    check(len(mu_nums) == L)
    check(bc_sign in (1, -1))
    n = 2 * L
    A = [[0] * n for _ in range(n)]
    for j in range(L):
        ia = 2 * j
        ib = 2 * j + 1
        A[ia][ib] -= mu_nums[j]
        A[ib][ia] += mu_nums[j]
        jn = (j + 1) % L
        sgn = bc_sign if j == L - 1 else 1
        ja = 2 * jn
        jb = 2 * jn + 1
        c_ba = sgn * (t_num + delta_num)
        c_ab = sgn * (-t_num + delta_num)
        A[ib][ja] += c_ba
        A[ja][ib] -= c_ba
        A[ia][jb] += c_ab
        A[jb][ia] -= c_ab
    return A


def certify_bc_stability_radii() -> Dict[str, object]:
    """
    Extended Gate: Exact BC-specific operator-norm / chemical-potential stability radii.
    For skew-symmetric B_bc (scaled by D = 10000), certifying B_bc^T B_bc - (r * D)^2 I > 0
    via exact rational LDL^T proves sigma_min(B_bc / D) > r, guaranteeing that every skew-symmetric
    perturbation with ||dB||_2 <= r (in particular max_j |dmu_j| <= r) preserves sgn(Pf(B_bc + dB)).
    """
    D_scale = 10000
    half = Fraction(1, 2)
    radii: Dict[str, object] = {}
    for L in (16, 32):
        for phase, mu_base in (("topological", 19998), ("trivial", 20002)):
            mu = [mu_base + (1 if j % 2 == 0 else -1) for j in range(L)]
            bc_info: Dict[str, object] = {}
            for bc_label, bc_sign in (("periodic_k0", 1), ("antiperiodic_kpi", -1)):
                B_int = build_kitaev_majorana_matrix(L, mu, 10000, 10000, bc_sign)
                pf = bareiss_pfaffian_int(B_int)
                check(pf != 0, "Singular BdG matrix in stability radius check")
                n = 2 * L
                M_int = [[0] * n for _ in range(n)]
                for i in range(n):
                    for k in range(n):
                        bik = B_int[k][i]
                        if bik:
                            for j in range(n):
                                if B_int[k][j]:
                                    M_int[i][j] += bik * B_int[k][j]

                def check_r(r_q: Fraction) -> bool:
                    shift = (r_q * D_scale) * (r_q * D_scale)
                    A = [
                        [Fraction(M_int[i][j], 1) - (shift if i == j else Fraction(0, 1)) for j in range(n)]
                        for i in range(n)
                    ]
                    return is_spd_exact(A)

                lo_r = Fraction(0, 1)
                hi_r = Fraction(1, 1000) if bc_sign == 1 else Fraction(4, 1)
                check(check_r(lo_r), "M_int not PD at shift 0")
                while check_r(hi_r):
                    hi_r = hi_r * 2
                steps = 12 if L == 16 else 8
                for _ in range(steps):
                    mid = (lo_r + hi_r) * half
                    if check_r(mid):
                        lo_r = mid
                    else:
                        hi_r = mid
                check(check_r(lo_r) and (not check_r(hi_r)), "Final BC radius bracket check failed")
                bc_info[bc_label] = {
                    "pf_sign": sign_int(pf),
                    "certified_safe_radius_lo": frac_to_dec(lo_r, 8, False),
                    "certified_safe_radius_lo_exact": f"{lo_r.numerator}/{lo_r.denominator}",
                    "upper_radius_hi": frac_to_dec(hi_r, 8, True),
                    "upper_radius_hi_exact": f"{hi_r.numerator}/{hi_r.denominator}",
                }
            r_k0_lo = Fraction(*map(int, str(bc_info["periodic_k0"]["certified_safe_radius_lo_exact"]).split("/")))
            r_k0_hi = Fraction(*map(int, str(bc_info["periodic_k0"]["upper_radius_hi_exact"]).split("/")))
            r_kpi_lo = Fraction(*map(int, str(bc_info["antiperiodic_kpi"]["certified_safe_radius_lo_exact"]).split("/")))
            sep_ratio = frac_div(r_kpi_lo, r_k0_hi)
            bc_info["phase_stability_radius_min"] = frac_to_dec(min(r_k0_lo, r_kpi_lo), 8, False)
            bc_info["bc_separation_ratio_lo"] = frac_to_dec(sep_ratio, 2, False)
            radii[f"L{L}_{phase}"] = bc_info

    # Verify explicit separation thresholds at L=16 and L=32
    r16_k0 = Fraction(*map(int, str(radii["L16_topological"]["periodic_k0"]["certified_safe_radius_lo_exact"]).split("/")))
    r16_kpi = Fraction(*map(int, str(radii["L16_topological"]["antiperiodic_kpi"]["certified_safe_radius_lo_exact"]).split("/")))
    check(r16_k0 >= Fraction(19995, 100000000), "L=16 k=0 radius below 0.00019995")
    check(r16_kpi >= Fraction(39160, 100000), "L=16 k=pi radius below 0.39160")
    r32_k0 = Fraction(*map(int, str(radii["L32_topological"]["periodic_k0"]["certified_safe_radius_lo_exact"]).split("/")))
    r32_kpi = Fraction(*map(int, str(radii["L32_topological"]["antiperiodic_kpi"]["certified_safe_radius_lo_exact"]).split("/")))
    check(r32_k0 >= Fraction(19921, 100000000), "L=32 k=0 radius below 0.00019921")
    check(r32_kpi >= Fraction(1875, 10000), "L=32 k=pi radius below 0.1875")

    # Explicit phase-flip witness: delta_mu = +4e-4 > r_k0 flips L=16 topological Z2=-1 to trivial Z2=+1!
    mu_flipped = [19998 + 4 + (1 if j % 2 == 0 else -1) for j in range(16)]
    z2_flip = sign_int(bareiss_pfaffian_int(build_kitaev_majorana_matrix(16, mu_flipped, 10000, 10000, 1))) * sign_int(
        bareiss_pfaffian_int(build_kitaev_majorana_matrix(16, mu_flipped, 10000, 10000, -1))
    )
    check(z2_flip == 1, "Phase-flip witness delta_mu=+4e-4 did not flip Z2 to +1")
    return {
        "radii_by_length_and_bc": radii,
        "phase_flip_witness_L16_delta_mu_plus_4e_4_gives_z2": z2_flip,
    }


def verify_kasteleyn_orientation(
    n_verts: int,
    directed_edges: List[Tuple[int, int]],
    faces_cw: List[List[int]],
) -> Tuple[bool, List[List[int]]]:
    edge_set = set(directed_edges)
    for u, v in directed_edges:
        if u == v or (v, u) in edge_set:
            return False, []
    for face in faces_cw:
        m = len(face)
        cw_count = 0
        for idx in range(m):
            u = face[idx]
            v = face[(idx + 1) % m]
            if (u, v) in edge_set:
                cw_count += 1
            elif (v, u) in edge_set:
                pass
            else:
                return False, []
        if cw_count % 2 != 1:
            return False, []
    K = [[0] * n_verts for _ in range(n_verts)]
    for u, v in directed_edges:
        K[u][v] = 1
        K[v][u] = -1
    return True, K


def build_hex_patch_graph(hex_axial_coords: List[Tuple[int, int]]) -> Tuple[int, List[Tuple[int, int]], List[List[int]]]:
    offsets_cw = [(0, 2), (3, 1), (3, -1), (0, -2), (-3, -1), (-3, 1)]
    vert_map: Dict[Tuple[int, int], int] = {}
    faces_cw: List[List[int]] = []
    undirected = set()

    for q, r in hex_axial_coords:
        cx = 6 * q + 3 * r
        cy = 3 * r
        face: List[int] = []
        for dx, dy in offsets_cw:
            pt = (cx + dx, cy + dy)
            if pt not in vert_map:
                vert_map[pt] = len(vert_map)
            face.append(vert_map[pt])
        faces_cw.append(face)
        for i in range(6):
            u, v = face[i], face[(i + 1) % 6]
            undirected.add((u, v) if u < v else (v, u))

    n_verts = len(vert_map)
    remaining_faces = [f[:] for f in faces_cw]
    peel_order: List[Tuple[List[int], Tuple[int, int]]] = []
    while remaining_faces:
        edge_freq: Dict[Tuple[int, int], int] = {}
        for f in remaining_faces:
            for i in range(6):
                u, v = f[i], f[(i + 1) % 6]
                e = (u, v) if u < v else (v, u)
                edge_freq[e] = edge_freq.get(e, 0) + 1
        chosen_idx = -1
        chosen_edge = (-1, -1)
        for fi, f in enumerate(remaining_faces):
            for i in range(6):
                u, v = f[i], f[(i + 1) % 6]
                e = (u, v) if u < v else (v, u)
                if edge_freq[e] == 1:
                    chosen_idx = fi
                    chosen_edge = (u, v)
                    break
            if chosen_idx != -1:
                break
        if chosen_idx == -1:
            raise RuntimeError("Benzenoid patch dual is not peelable")
        f_pop = remaining_faces.pop(chosen_idx)
        peel_order.append((f_pop, chosen_edge))

    closing_undir = set((u, v) if u < v else (v, u) for _, (u, v) in peel_order)
    oriented: Dict[Tuple[int, int], Tuple[int, int]] = {}
    for e in sorted(undirected):
        if e not in closing_undir:
            oriented[e] = e

    for face, (cu, cv) in reversed(peel_order):
        ce = (cu, cv) if cu < cv else (cv, cu)
        cw_other = 0
        for i in range(6):
            u, v = face[i], face[(i + 1) % 6]
            e = (u, v) if u < v else (v, u)
            if e == ce:
                continue
            if oriented[e] == (u, v):
                cw_other += 1
        if cw_other % 2 == 0:
            oriented[ce] = (cu, cv)
        else:
            oriented[ce] = (cv, cu)

    directed_edges = sorted(oriented.values())
    return n_verts, directed_edges, faces_cw


def run_suite(out_json_path: Path) -> Dict[str, object]:
    # 1. Self-check Pfaffian^2 == Det on 8x8 skew-symmetric test matrix
    test_A = build_kitaev_majorana_matrix(4, [3, 5, 7, 11], 4, 3, 1)
    pf_4 = bareiss_pfaffian_int(test_A)
    det_4 = bareiss_det_int(test_A)
    check(pf_4 * pf_4 == det_4, "Pf^2 != det self-check failed")

    # 2. Disordered Kitaev Majorana chains L = 16, 32, 64 with gap 2e-4 around mu = 2t
    kitaev_results = []
    for L in (16, 32, 64):
        mu_topo = [19998 + (1 if j % 2 == 0 else -1) for j in range(L)]
        mu_triv = [20002 + (1 if j % 2 == 0 else -1) for j in range(L)]

        pf0_topo = bareiss_pfaffian_int(build_kitaev_majorana_matrix(L, mu_topo, 10000, 10000, 1))
        pfpi_topo = bareiss_pfaffian_int(build_kitaev_majorana_matrix(L, mu_topo, 10000, 10000, -1))
        z2_topo = sign_int(pf0_topo) * sign_int(pfpi_topo)
        check(z2_topo == -1, f"Expected topological Z2=-1 at L={L}, got {z2_topo}")

        pf0_triv = bareiss_pfaffian_int(build_kitaev_majorana_matrix(L, mu_triv, 10000, 10000, 1))
        pfpi_triv = bareiss_pfaffian_int(build_kitaev_majorana_matrix(L, mu_triv, 10000, 10000, -1))
        z2_triv = sign_int(pf0_triv) * sign_int(pfpi_triv)
        check(z2_triv == 1, f"Expected trivial Z2=+1 at L={L}, got {z2_triv}")

        pf2_det_checked = False
        if L == 16:
            check(pf0_topo * pf0_topo == bareiss_det_int(build_kitaev_majorana_matrix(L, mu_topo, 10000, 10000, 1)), "L=16 topo k=0 Pf^2!=det")
            check(pfpi_topo * pfpi_topo == bareiss_det_int(build_kitaev_majorana_matrix(L, mu_topo, 10000, 10000, -1)), "L=16 topo k=pi Pf^2!=det")
            check(pf0_triv * pf0_triv == bareiss_det_int(build_kitaev_majorana_matrix(L, mu_triv, 10000, 10000, 1)), "L=16 triv k=0 Pf^2!=det")
            check(pfpi_triv * pfpi_triv == bareiss_det_int(build_kitaev_majorana_matrix(L, mu_triv, 10000, 10000, -1)), "L=16 triv k=pi Pf^2!=det")
            pf2_det_checked = True

        kitaev_results.append({
            "L": L,
            "matrix_dim": 2 * L,
            "potential_type": "period_2_staggered_deterministic",
            "gap_scale": "2/10000",
            "topological_z2": z2_topo,
            "trivial_z2": z2_triv,
            "pf0_topo_bitlen": abs(pf0_topo).bit_length(),
            "pfpi_topo_bitlen": abs(pfpi_topo).bit_length(),
            "pf_sq_eq_det_verified_at_this_L": pf2_det_checked,
        })

    # 3. Extended Gate: BC-specific stability radii + phase-flip witness
    stability_radii = certify_bc_stability_radii()

    # 4. Exact Kasteleyn dimer / Kekule counts for planar PAH molecules
    molecules = [
        ("benzene_C6H6", [(0, 0)], 2),
        ("naphthalene_C10H8", [(0, 0), (1, 0)], 3),
        ("pyrene_C16H10", [(0, 0), (1, 0), (0, 1), (1, -1)], 6),
        ("coronene_C24H12", [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)], 20),
    ]
    kasteleyn_results = []
    coronene_cache = None
    for name, hexes, expected_kekule in molecules:
        n_v, dir_edges, faces_cw = build_hex_patch_graph(hexes)
        ok, K = verify_kasteleyn_orientation(n_v, dir_edges, faces_cw)
        check(ok, f"Kasteleyn parity check failed for {name}")
        pf = bareiss_pfaffian_int(K)
        det_k = bareiss_det_int(K)
        check(pf * pf == det_k, f"{name}: Pf^2 != det")
        kekule = abs(pf)
        check(kekule == expected_kekule, f"{name}: got {kekule}, expected {expected_kekule}")
        if name == "coronene_C24H12":
            coronene_cache = (n_v, dir_edges, faces_cw)
        kasteleyn_results.append({
            "molecule": name,
            "carbons": n_v,
            "hex_rings": len(hexes),
            "edges": len(dir_edges),
            "kekule_count_exact": kekule,
            "pf_sq_eq_det_verified": True,
            "kasteleyn_all_faces_odd": ok,
        })

    # 5. Mandatory Negative Tamper Traps (3/3 must be rejected!)
    traps = {}
    check(coronene_cache is not None)
    cn_v, cn_edges, cn_faces = coronene_cache
    tampered_edges = cn_edges[:]
    u0, v0 = tampered_edges[0]
    tampered_edges[0] = (v0, u0)
    ok_t1, _ = verify_kasteleyn_orientation(cn_v, tampered_edges, cn_faces)
    traps["trap1_flipped_kasteleyn_edge_rejected"] = (not ok_t1)

    mu_triv_32 = [20002 + (1 if j % 2 == 0 else -1) for j in range(32)]
    z2_t2 = sign_int(bareiss_pfaffian_int(build_kitaev_majorana_matrix(32, mu_triv_32, 10000, 10000, 1))) * sign_int(
        bareiss_pfaffian_int(build_kitaev_majorana_matrix(32, mu_triv_32, 10000, 10000, -1))
    )
    traps["trap2_trivial_claimed_topological_rejected"] = (z2_t2 != -1)

    bad_mat = [row[:] for row in test_A]
    bad_mat[0][1] += 1
    raised_t3 = False
    try:
        bareiss_pfaffian_int(bad_mat)
    except ValueError:
        raised_t3 = True
    traps["trap3_nonskew_matrix_rejected"] = raised_t3

    check(all(traps.values()), f"Tamper trap failed: {traps}")

    cert = {
        "physics_id": "PHYS_01_MAJORANA_BDG_Z2_AND_KASTELEYN_DIMERS",
        "pfaffian_sq_eq_det_check": True,
        "kitaev_disordered_chains": kitaev_results,
        "bc_specific_stability_radii": stability_radii,
        "kasteleyn_pah_molecules": kasteleyn_results,
        "tamper_traps": traps,
        "verdict": "ALL_GATES_AND_TRAPS_PASSED",
    }
    out_json_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    return cert


if __name__ == "__main__":
    default_out = Path(__file__).with_name("cert_phys01_majorana_kasteleyn.json")
    out_p = Path(sys.argv[1]) if len(sys.argv) > 1 else default_out
    res = run_suite(out_p)
    r16 = res["bc_specific_stability_radii"]["radii_by_length_and_bc"]["L16_topological"]
    r32 = res["bc_specific_stability_radii"]["radii_by_length_and_bc"]["L32_topological"]
    print(
        f"PHYS01 PASS | L16 r_k0>={r16['periodic_k0']['certified_safe_radius_lo']} vs r_kpi>={r16['antiperiodic_kpi']['certified_safe_radius_lo']} "
        f"({r16['bc_separation_ratio_lo']}x) | L32 r_k0>={r32['periodic_k0']['certified_safe_radius_lo']} vs r_kpi>={r32['antiperiodic_kpi']['certified_safe_radius_lo']} "
        f"| flip_witness=+1 | traps=3/3"
    )
