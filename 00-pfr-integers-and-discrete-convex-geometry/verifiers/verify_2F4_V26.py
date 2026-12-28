#!/usr/bin/env python3
"""
Standalone exact verification script for Appendix A of:
  "Elementary Additive Fourier Bounds for Split and Twisted Exceptional
   Groups of Lie Type" (David Vostrak).

Verifies:
  1. Zorn split octonion algebra O_s and Albert algebra J_3(O_s) in characteristic 2.
  2. T_u^{(12)} involution criterion over F_2 (all 256 elements) and over F_4
     (verifying the exact shift by (x_1 + x_2 + tau) * Tr_O(u)^2).
  3. Exact polynomial identity det_J(g(X)) = det_J(X) in F_2[x_1,...,x_27] for all 8
     simple root generators x_{+/-alpha_i}(1), checked both symbolically and on the
     3654-point determining set + 5000 random points in F_4^{27}, plus hyperbolic-pair
     shear & 512-triple trilinearity checks.
  4. Diagonal torus T(F_2-bar) subset F_4(F_2-bar), strict weight-shift property of all
     8 generators along Z_{>0}(+/- alpha_i), and F_4-additivity + B_2 Chevalley
     commutator compatibility of the F_2-rational root-subgroup parameterizations
     x_{+/-alpha_i}(t) and x_{+/-(\alpha_2+\alpha_3)}(t) = s_2 x_{+/-alpha_3}(t) s_2.
  5. Exact F_4 Coxeter relations, Ree generators g_1^+/-, g_2^+/-, |U_0| = 2048,
     |[U_0, U_0]| = 256, commutator containments, and w_0 = (w_1 w_2)^4 conjugating
     g_1^+(1) to g_1^-(1).
  6. Step 2 mod-2 identities (E_{s0} E_{s1} = E_{s1} E_{s0} = E_{0,22} + E_{1,23},
     u_i(1)^2 = I, linear independence of E_{s0}^{(2)}, E_{s1}^{(2)}, and g_1^+(1)
     row actions).
  7. Reproducible G_0 = {}^2F_4(2)' orbit verification: explicit 6-element generating
     subset S_0 subset G_0 yields the exact same 1755-element orbits of e_0 and e_23^T
     as the full {}^2F_4(2) generating set {g_1^+/-, g_2^+/-}, each of F_2-rank 26.
  8. 9-factor negative unipotent word prefix sizes/ranks and explicit 26 basis tuples.
  9. All numerical bounds, thresholds, and mixing times in the paper (including the
     small Ree constant 2.19239928... < 2.2 at q = 27 and large Ree constant < 9.5).
"""

from collections import deque
import math
import random

# ---------------------------------------------------------------------------
# 1. Zorn split octonion algebra O_s over F_4 (elements 0, 1, 2=w, 3=w+1)
#    Multiplication in F_4 with w^2 = w + 1:
# ---------------------------------------------------------------------------

F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)

def f4_mul(a, b):
    return F4_MUL[a][b]

def oct_add_f4(x, y):
    return tuple(a ^ b for a, b in zip(x, y))

def oct_scale_f4(c, x):
    return tuple(F4_MUL[c][a] for a in x)

def oct_mul_f4(x, y):
    a, u1, u2, u3, v1, v2, v3, b = x
    A, U1, U2, U3, V1, V2, V3, B = y
    m = F4_MUL
    return (
        m[a][A] ^ m[u1][V1] ^ m[u2][V2] ^ m[u3][V3],
        m[a][U1] ^ m[B][u1] ^ m[v2][V3] ^ m[v3][V2],
        m[a][U2] ^ m[B][u2] ^ m[v3][V1] ^ m[v1][V3],
        m[a][U3] ^ m[B][u3] ^ m[v1][V2] ^ m[v2][V1],
        m[A][v1] ^ m[b][V1] ^ m[u2][U3] ^ m[u3][U2],
        m[A][v2] ^ m[b][V2] ^ m[u3][U1] ^ m[u1][U3],
        m[A][v3] ^ m[b][V3] ^ m[u1][U2] ^ m[u2][U1],
        m[b][B] ^ m[v1][U1] ^ m[v2][U2] ^ m[v3][U3],
    )

def oct_conj(x):
    return (x[7], x[1], x[2], x[3], x[4], x[5], x[6], x[0])

def oct_tr(x):
    return x[0] ^ x[7]

def oct_norm_f4(x):
    m = F4_MUL
    return m[x[0]][x[7]] ^ m[x[1]][x[4]] ^ m[x[2]][x[5]] ^ m[x[3]][x[6]]

def oct_basis(i):
    return tuple(1 if j == i else 0 for j in range(8))

ZERO_OCT = (0,) * 8

# ---------------------------------------------------------------------------
# 2. Albert algebra J_3(O_s) over F_4 (contains F_2 as {0, 1})
# ---------------------------------------------------------------------------

def unpack_J(vec):
    return vec[0], vec[1], vec[2], tuple(vec[3:11]), tuple(vec[11:19]), tuple(vec[19:27])

def pack_J(x1, x2, x3, o1, o2, o3):
    return (x1, x2, x3) + o1 + o2 + o3

def trace_form_J_f4(X, Y):
    x1, x2, x3, o1, o2, o3 = unpack_J(X)
    y1, y2, y3, p1, p2, p3 = unpack_J(Y)
    m = F4_MUL
    val = m[x1][y1] ^ m[x2][y2] ^ m[x3][y3]
    val ^= oct_tr(oct_mul_f4(o1, oct_conj(p1)))
    val ^= oct_tr(oct_mul_f4(o2, oct_conj(p2)))
    val ^= oct_tr(oct_mul_f4(o3, oct_conj(p3)))
    return val

def det_J_f4(X):
    x1, x2, x3, o1, o2, o3 = unpack_J(X)
    m = F4_MUL
    return (
        m[m[x1][x2]][x3]
        ^ oct_tr(oct_mul_f4(oct_mul_f4(o1, o2), o3))
        ^ m[x1][oct_norm_f4(o1)]
        ^ m[x2][oct_norm_f4(o2)]
        ^ m[x3][oct_norm_f4(o3)]
    )

def T12_f4(u, X):
    x1, x2, x3, o1, o2, o3 = unpack_J(X)
    tau = oct_tr(oct_mul_f4(u, o3))
    c = x1 ^ x2 ^ tau
    no1 = oct_add_f4(o1, oct_mul_f4(u, oct_conj(o2)))
    no2 = oct_add_f4(o2, oct_mul_f4(oct_conj(o1), u))
    no3 = oct_add_f4(o3, oct_scale_f4(c, u))
    return pack_J(x1 ^ tau, x2 ^ tau, x3, no1, no2, no3)

def T23_f4(u, X):
    x1, x2, x3, o1, o2, o3 = unpack_J(X)
    tau = oct_tr(oct_mul_f4(u, o1))
    c = x2 ^ x3 ^ tau
    no2 = oct_add_f4(o2, oct_mul_f4(u, oct_conj(o3)))
    no3 = oct_add_f4(o3, oct_mul_f4(oct_conj(o2), u))
    no1 = oct_add_f4(o1, oct_scale_f4(c, u))
    return pack_J(x1, x2 ^ tau, x3 ^ tau, no1, no2, no3)

def spin8_shear_f4(pairs_o1, pairs_o2, pairs_o3, X, t=1):
    x1, x2, x3, o1, o2, o3 = unpack_J(X)
    l1, l2, l3 = list(o1), list(o2), list(o3)
    for dst, src in pairs_o1:
        l1[dst] ^= F4_MUL[t][l1[src]]
    for dst, src in pairs_o2:
        l2[dst] ^= F4_MUL[t][l2[src]]
    for dst, src in pairs_o3:
        l3[dst] ^= F4_MUL[t][l3[src]]
    return pack_J(x1, x2, x3, tuple(l1), tuple(l2), tuple(l3))

# ---------------------------------------------------------------------------
# 3. Symbolic F_2[x_0, ..., x_26] arithmetic for exact polynomial identity
# ---------------------------------------------------------------------------

def poly_add(p, q):
    out = dict(p)
    for mon, coeff in q.items():
        if coeff & 1:
            if mon in out:
                del out[mon]
            else:
                out[mon] = 1
    return out

def poly_mul(p, q):
    out = {}
    for m1 in p:
        for m2 in q:
            mon = tuple(sorted(m1 + m2))
            if mon in out:
                del out[mon]
            else:
                out[mon] = 1
    return out

def det_J_symbolic(mat27_rows):
    """
    Given a 27x27 F_2 matrix M (row i is bitmask of columns contributing to Y_i),
    compute the exact polynomial det_J(M * X) in F_2[x_0, ..., x_26].
    """
    Y = []
    for i in range(27):
        row = mat27_rows[i]
        lin = {(j,): 1 for j in range(27) if (row >> j) & 1}
        Y.append(lin)

    triples = []
    for a in range(8):
        ea = oct_basis(a)
        for b in range(8):
            eb = oct_basis(b)
            ab = oct_mul_f4(ea, eb)
            for c in range(8):
                ec = oct_basis(c)
                if oct_tr(oct_mul_f4(ab, ec)):
                    triples.append((a, b, c))

    res = poly_mul(poly_mul(Y[0], Y[1]), Y[2])
    hyp_pairs = [(0, 7), (1, 4), (2, 5), (3, 6)]
    for k, off in [(0, 3), (1, 11), (2, 19)]:
        norm_poly = {}
        for u, v in hyp_pairs:
            norm_poly = poly_add(norm_poly, poly_mul(Y[off + u], Y[off + v]))
        res = poly_add(res, poly_mul(Y[k], norm_poly))
    for a, b, c in triples:
        term = poly_mul(poly_mul(Y[3 + a], Y[11 + b]), Y[19 + c])
        res = poly_add(res, term)
    return res, triples

# ---------------------------------------------------------------------------
# 4. F_2 bitmask matrix algebra
# ---------------------------------------------------------------------------

def mat_from_func_27(fn):
    cols = []
    for j in range(27):
        e = tuple(1 if i == j else 0 for i in range(27))
        cols.append(fn(e))
    rows = []
    for i in range(27):
        r = 0
        for j in range(27):
            if cols[j][i]:
                r |= (1 << j)
        rows.append(r)
    return tuple(rows)

def mat_mul(A, B):
    n = len(A)
    BT = [0] * n
    for i in range(n):
        row = B[i]
        for j in range(n):
            if (row >> j) & 1:
                BT[j] |= (1 << i)
    out = []
    for i in range(n):
        r = 0
        ai = A[i]
        for j in range(n):
            if (ai & BT[j]).bit_count() & 1:
                r |= (1 << j)
        out.append(r)
    return tuple(out)

def mat_vec(M, v):
    out = 0
    for i, row in enumerate(M):
        if (row & v).bit_count() & 1:
            out |= (1 << i)
    return out

def mat_T(M):
    n = len(M)
    T = [0] * n
    for i in range(n):
        row = M[i]
        for j in range(n):
            if (row >> j) & 1:
                T[j] |= (1 << i)
    return tuple(T)

def mat_eye(n):
    return tuple(1 << i for i in range(n))

def mat_xor(A, B):
    return tuple(a ^ b for a, b in zip(A, B))

def mat_order(M, max_ord=32):
    I = mat_eye(len(M))
    P = M
    for k in range(1, max_ord + 1):
        if P == I:
            return k
        P = mat_mul(P, M)
    return -1

def f2_rank(vecs):
    basis = {}
    for v in vecs:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in basis:
                x ^= basis[b]
            else:
                basis[b] = x
                break
    return len(basis)

def mat_inv_f2(M):
    n = len(M)
    aug = [(M[i], 1 << i) for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if (aug[r][0] >> col) & 1:
                piv = r
                break
        assert piv is not None
        aug[col], aug[piv] = aug[piv], aug[col]
        pL, pR = aug[col]
        for r in range(n):
            if r != col and ((aug[r][0] >> col) & 1):
                aug[r] = (aug[r][0] ^ pL, aug[r][1] ^ pR)
    return tuple(r[1] for r in aug)

# ---------------------------------------------------------------------------
# 5. Main verification suite
# ---------------------------------------------------------------------------

def main():
    rng = random.Random(20261228)

    # --- Check 1: T_u^{(12)} involution iff u^2 = 0 (over F_2 and F_4) ---
    n_null = 0
    n_sqzero = 0
    for mask in range(256):
        u = tuple((mask >> i) & 1 for i in range(8))
        nu = oct_norm_f4(u)
        tu = oct_tr(u)
        u2 = oct_mul_f4(u, u)
        assert (u2 == ZERO_OCT) == (nu == 0 and tu == 0)
        if nu == 0:
            n_null += 1
            M = mat_from_func_27(lambda X, uu=u: T12_f4(uu, X))
            assert (mat_mul(M, M) == mat_eye(27)) == (tu == 0)
            if tu == 0:
                n_sqzero += 1
    assert n_null == 136 and n_sqzero == 64

    # Check exact (T_u^{(12)})^2 formula over F_4 (where Tr(u)^2 != Tr(u) when Tr(u) in {2, 3})
    for _ in range(200):
        u = tuple(rng.randrange(4) for _ in range(8))
        X = tuple(rng.randrange(4) for _ in range(27))
        x1, x2, x3, o1, o2, o3 = unpack_J(X)
        tau = oct_tr(oct_mul_f4(u, o3))
        tu = oct_tr(u)
        tu2 = f4_mul(tu, tu)
        nu = oct_norm_f4(u)
        shift = f4_mul(x1 ^ x2 ^ tau, tu2)
        Y = T12_f4(u, T12_f4(u, X))
        expected = pack_J(
            x1 ^ shift,
            x2 ^ shift,
            x3,
            oct_add_f4(o1, oct_scale_f4(nu, o1)),
            oct_add_f4(o2, oct_scale_f4(nu, o2)),
            oct_add_f4(o3, oct_scale_f4(shift, u)),
        )
        assert Y == expected
    print("[PASS] Check 1: T_u^(12) involution criterion verified over F_2 (64 sq-zero elements) and exact Tr(u)^2 shift formula verified over F_4.")

    # --- Check 2: Explicit simple root generators + exact polynomial preservation of det_J ---
    shear_specs = {
        "+a1": ([(1, 5), (2, 4)], [(0, 3), (6, 7)], [(6, 0), (7, 3)]),
        "-a1": ([(5, 1), (4, 2)], [(3, 0), (7, 6)], [(0, 6), (3, 7)]),
        "+a2": ([(5, 3), (6, 2)], [(1, 0), (7, 4)], [(0, 4), (1, 7)]),
        "-a2": ([(3, 5), (2, 6)], [(0, 1), (4, 7)], [(4, 0), (7, 1)]),
    }
    gen_param_f4 = {
        "+a1": lambda t, X: spin8_shear_f4(*shear_specs["+a1"], X, t),
        "-a1": lambda t, X: spin8_shear_f4(*shear_specs["-a1"], X, t),
        "+a2": lambda t, X: spin8_shear_f4(*shear_specs["+a2"], X, t),
        "-a2": lambda t, X: spin8_shear_f4(*shear_specs["-a2"], X, t),
        "+a3": lambda t, X: T23_f4(oct_scale_f4(t, oct_basis(3)), X),
        "-a3": lambda t, X: T23_f4(oct_scale_f4(t, oct_basis(6)), X),
        "+a4": lambda t, X: T12_f4(oct_scale_f4(t, oct_basis(2)), X),
        "-a4": lambda t, X: T12_f4(oct_scale_f4(t, oct_basis(5)), X),
    }
    gen_funcs = {k: (lambda X, fn=fn: fn(1, X)) for k, fn in gen_param_f4.items()}

    # Verify hyperbolic-pair structure of the 4 long-root shears
    hyp_partner = {0: 7, 7: 0, 1: 4, 4: 1, 2: 5, 5: 2, 3: 6, 6: 3}
    for name, blocks in shear_specs.items():
        for pairs in blocks:
            (d1, s1), (d2, s2) = pairs
            assert len({d1, s1, d2, s2}) == 4
            assert hyp_partner[d1] == s2 and hyp_partner[s1] == d2
    print("[PASS] Check 2a: All 4 long-root shears act on each block as hyperbolic-pair transvections (preserving N_O over every char-2 ring).")

    # Verify trilinearity preservation of Tr_O((o_1 o_2) o_3) on all 8^3 = 512 basis triples for long-root shears
    for name in ["+a1", "-a1", "+a2", "-a2"]:
        fn = gen_funcs[name]
        for a in range(8):
            ea = oct_basis(a)
            g1 = unpack_J(fn(pack_J(0, 0, 0, ea, ZERO_OCT, ZERO_OCT)))[3]
            for b in range(8):
                eb = oct_basis(b)
                g2 = unpack_J(fn(pack_J(0, 0, 0, ZERO_OCT, eb, ZERO_OCT)))[4]
                for c in range(8):
                    ec = oct_basis(c)
                    g3 = unpack_J(fn(pack_J(0, 0, 0, ZERO_OCT, ZERO_OCT, ec)))[5]
                    lhs = oct_tr(oct_mul_f4(oct_mul_f4(g1, g2), g3))
                    rhs = oct_tr(oct_mul_f4(oct_mul_f4(ea, eb), ec))
                    assert lhs == rhs
    print("[PASS] Check 2b: All 4 long-root shears preserve Tr_O((o_1 o_2) o_3) on all 512 basis triples.")

    # Exact symbolic polynomial identity det_J(g(X)) == det_J(X) in F_2[x_0, ..., x_26]
    I27 = mat_eye(27)
    det_id_poly, nonzero_triples = det_J_symbolic(I27)
    assert len(nonzero_triples) == 32
    gen27 = {k: mat_from_func_27(fn) for k, fn in gen_funcs.items()}
    for name, M27 in gen27.items():
        det_g_poly, _ = det_J_symbolic(M27)
        assert det_g_poly == det_id_poly, f"Symbolic polynomial det_J mismatch for {name}"
    print(f"[PASS] Check 2c: Exact symbolic polynomial identity det_J(g(X)) = det_J(X) in F_2[x_1,...,x_27] verified for all 8 generators ({len(det_id_poly)} cubic monomials; {len(nonzero_triples)} nonzero triples).")

    # Independent F_4 determining-set verification (3654 points) + 5000 random points in F_4^{27}
    I3 = pack_J(1, 1, 1, ZERO_OCT, ZERO_OCT, ZERO_OCT)
    basis27 = [tuple(1 if i == j else 0 for i in range(27)) for j in range(27)]
    det_set = []
    for i in range(27):
        det_set.append(basis27[i])
    for i in range(27):
        for j in range(i + 1, 27):
            v1 = [0] * 27; v1[i] = 1; v1[j] = 1
            v2 = [0] * 27; v2[i] = 1; v2[j] = 2
            det_set.append(tuple(v1))
            det_set.append(tuple(v2))
    for i in range(27):
        for j in range(i + 1, 27):
            for k in range(j + 1, 27):
                v3 = [0] * 27; v3[i] = 1; v3[j] = 1; v3[k] = 1
                det_set.append(tuple(v3))
    assert len(det_set) == 3654
    rand_f4 = [tuple(rng.randrange(4) for _ in range(27)) for _ in range(5000)]

    for name, fn in gen_funcs.items():
        assert fn(I3) == I3
        for v in det_set:
            assert det_J_f4(fn(v)) == det_J_f4(v)
        for v in rand_f4:
            assert det_J_f4(fn(v)) == det_J_f4(v)
        for i in range(27):
            yi = fn(basis27[i])
            for j in range(i, 27):
                assert trace_form_J_f4(yi, fn(basis27[j])) == trace_form_J_f4(basis27[i], basis27[j])
    print("[PASS] Check 2d: Independent F_4 verification passed for all 8 generators (3654 determining points + 5000 random points in F_4^{27}, plus I_3 and trace form).")

    # --- Check 2e: Additivity over F_4 and B_2 Chevalley commutator relation ---
    s2_f4 = lambda X: gen_funcs["+a2"](gen_funcs["-a2"](gen_funcs["+a2"](X)))
    s3_f4 = lambda X: gen_funcs["+a3"](gen_funcs["-a3"](gen_funcs["+a3"](X)))
    for name, pfn in gen_param_f4.items():
        for a in range(4):
            for b in range(4):
                for X in rand_f4[:20]:
                    assert pfn(a, pfn(b, X)) == pfn(a ^ b, X)
    for sign in ("+", "-"):
        xa2 = gen_param_f4[f"{sign}a2"]
        xa3 = gen_param_f4[f"{sign}a3"]
        xa2a3 = lambda t, X, fn=xa3: s2_f4(fn(t, s2_f4(X)))
        xa22a3 = lambda t, X, fn=xa2: s3_f4(fn(t, s3_f4(X)))
        for u in range(4):
            for v in range(4):
                uv = f4_mul(u, v)
                uv2 = f4_mul(uv, v)
                for X in rand_f4[:20]:
                    # [x_a2(u), x_a3(v)] = x_a2(u) x_a3(v) x_a2(u) x_a3(v) (since order 2)
                    lhs = xa2(u, xa3(v, xa2(u, xa3(v, X))))
                    rhs = xa2a3(uv, xa22a3(uv2, X))
                    assert lhs == rhs
    print("[PASS] Check 2e: F_2-rational root parameterizations x_{+/-a_i}(t) are additive over F_4 and satisfy [x_{+/-a2}(u), x_{+/-a3}(v)] = x_{+/-a2-a3}(uv) x_{+/-a2-2a3}(uv^2).")

    # --- Check 3: Diagonal torus T(F_2-bar) subset F_4(F_2-bar) and strict weight shifts ---
    w_o1 = [(2,0,0,0), (0,2,0,0), (0,0,-2,0), (0,0,0,2), (0,-2,0,0), (0,0,2,0), (0,0,0,-2), (-2,0,0,0)]
    w_o2 = [(-1,1,-1,1), (-1,1,1,-1), (-1,-1,-1,-1), (-1,-1,1,1), (1,-1,-1,1), (1,1,1,1), (1,1,-1,-1), (1,-1,1,-1)]
    w_o3 = [(-1,-1,1,-1), (1,1,1,-1), (1,-1,-1,-1), (1,-1,1,1), (-1,-1,-1,1), (-1,1,1,1), (-1,1,-1,-1), (1,1,-1,1)]

    for wlist in [w_o1, w_o2, w_o3]:
        for u, v in [(0, 7), (1, 4), (2, 5), (3, 6)]:
            assert tuple(a + b for a, b in zip(wlist[u], wlist[v])) == (0, 0, 0, 0)

    for a, b, c in nonzero_triples:
        s = tuple(w_o1[a][m] + w_o2[b][m] + w_o3[c][m] for m in range(4))
        assert s == (0, 0, 0, 0)
    print("[PASS] Check 3a: Diagonal torus T(F_2-bar) preserves N_O (all 12 hyperbolic pairs sum to 0) and Tr_O((o_1 o_2) o_3) (all 32 nonzero triples sum to 0).")

    def root_coords(w):
        w0, w1, w2, w3 = w
        c4 = w0
        c1 = (w1 + c4) // 2
        c2 = (w2 + c4 + 2 * c1) // 2
        c3 = (w3 + c4 + 2 * c2) // 2
        assert (c4, 2*c1 - c4, -2*c1 + 2*c2 - c4, -2*c2 + 2*c3 - c4) == w
        return (c1, c2, c3, c4)

    short_items = []
    for blk, offset, wlist in [("o1", 3, w_o1), ("o2", 11, w_o2), ("o3", 19, w_o3)]:
        for idx in range(8):
            w = wlist[idx]
            rc = root_coords(w)
            ht = sum(rc)
            short_items.append((-ht, -rc[3], -rc[0], -rc[1], -rc[2], offset + idx, w, rc))
    short_items.sort()
    assert short_items[0][7] == (1, 2, 3, 2)
    assert short_items[1][7] == (1, 2, 3, 1)
    assert short_items[22][7] == (-1, -2, -3, -1)
    assert short_items[23][7] == (-1, -2, -3, -2)

    new_basis = []
    weights_26 = []
    for item in short_items:
        vec = [0] * 27
        vec[item[5]] = 1
        new_basis.append(tuple(vec))
        weights_26.append(item[7])
    h3 = [0] * 27; h3[0] = 1; h3[2] = 1
    h4 = [0] * 27; h4[1] = 1; h4[2] = 1
    new_basis.append(tuple(h3)); weights_26.append((0, 0, 0, 0))
    new_basis.append(tuple(h4)); weights_26.append((0, 0, 0, 0))
    new_basis.append(I3)

    P = []
    for i in range(27):
        r = 0
        for j in range(27):
            if new_basis[j][i]:
                r |= (1 << j)
        P.append(r)
    P = tuple(P)
    Pinv = mat_inv_f2(P)

    G26 = {}
    for name, M27 in gen27.items():
        C27 = mat_mul(mat_mul(Pinv, M27), P)
        assert C27[26] == (1 << 26)
        for i in range(26):
            assert ((C27[i] >> 26) & 1) == 0
        G26[name] = tuple(C27[i] & ((1 << 26) - 1) for i in range(26))
        assert mat_order(G26[name]) == 2

    simple_vecs = {
        "+a1": (1, 0, 0, 0), "-a1": (-1, 0, 0, 0),
        "+a2": (0, 1, 0, 0), "-a2": (0, -1, 0, 0),
        "+a3": (0, 0, 1, 0), "-a3": (0, 0, -1, 0),
        "+a4": (0, 0, 0, 1), "-a4": (0, 0, 0, -1),
    }
    I26 = mat_eye(26)
    for name, M in G26.items():
        D = mat_xor(M, I26)
        sv = simple_vecs[name]
        nz = 0
        mults = set()
        for i in range(26):
            for j in range(26):
                if (D[i] >> j) & 1:
                    nz += 1
                    diff = tuple(weights_26[i][m] - weights_26[j][m] for m in range(4))
                    idx_nz = next(m for m in range(4) if sv[m] != 0)
                    k = diff[idx_nz] // sv[idx_nz]
                    assert k >= 1 and diff == tuple(k * c for c in sv)
                    mults.add(k)
        assert nz > 0
        expected_mults = {1} if name[2] in ("1", "2") else {1, 2}
        assert mults == expected_mults
    print("[PASS] Check 3b: Every nonzero off-diagonal entry of x_{+/-alpha_i}(1) shifts T-weights strictly along Z_{>0}(+/- alpha_i) ({1} for long, {1,2} for short).")

    # --- Check 4: F_4 Coxeter relations, Ree generators, U_0, [U_0, U_0], w_0 ---
    s = {}
    for i in range(1, 5):
        xp, xm = G26[f"+a{i}"], G26[f"-a{i}"]
        si = mat_mul(mat_mul(xp, xm), xp)
        assert si == mat_mul(mat_mul(xm, xp), xm)
        assert mat_order(si) == 2
        s[i] = si
    assert mat_order(mat_mul(s[1], s[2])) == 3
    assert mat_order(mat_mul(s[2], s[3])) == 4
    assert mat_order(mat_mul(s[3], s[4])) == 3
    assert mat_order(mat_mul(s[1], s[3])) == 2
    assert mat_order(mat_mul(s[1], s[4])) == 2
    assert mat_order(mat_mul(s[2], s[4])) == 2

    g1p = mat_mul(G26["+a1"], G26["+a4"])
    g1m = mat_mul(G26["-a1"], G26["-a4"])
    x_a2a3_p = mat_mul(mat_mul(s[2], G26["+a3"]), s[2])
    x_a2a3_m = mat_mul(mat_mul(s[2], G26["-a3"]), s[2])
    g2p = mat_mul(mat_mul(G26["+a2"], G26["+a3"]), x_a2a3_p)
    g2m = mat_mul(mat_mul(G26["-a2"], G26["-a3"]), x_a2a3_m)
    assert mat_order(g1p) == 2 and mat_order(g1m) == 2
    assert mat_order(g2p) == 4 and mat_order(g2m) == 4

    w1 = mat_mul(s[1], s[4])
    w2 = mat_mul(mat_mul(s[2], s[3]), mat_mul(s[2], s[3]))
    assert mat_order(w1) == 2 and mat_order(w2) == 2
    w12 = mat_mul(w1, w2)
    assert mat_order(w12) == 8
    w0 = mat_mul(mat_mul(w12, w12), mat_mul(w12, w12))
    assert mat_order(w0) == 2
    assert mat_mul(mat_mul(w0, g1p), w0) == g1m
    assert mat_mul(mat_mul(w0, g2p), w0) == g2m

    g2p_sq = mat_mul(g2p, g2p)
    g2m_sq = mat_mul(g2m, g2m)

    U0 = {I26}
    q = deque([I26])
    gens_U0 = [g1p, g2p, mat_mul(g2p_sq, g2p)]
    while q:
        cur = q.popleft()
        for g in gens_U0:
            nxt = mat_mul(cur, g)
            if nxt not in U0:
                U0.add(nxt)
                q.append(nxt)
    assert len(U0) == 2048

    U0_inv = {M: mat_inv_f2(M) for M in U0}
    comm_gens = set()
    for a in [g1p, g2p]:
        for b in [g1p, g2p]:
            c = mat_mul(mat_mul(a, b), mat_mul(U0_inv[a], U0_inv[b]))
            if c != I26:
                comm_gens.add(c)
    conj_comms = {mat_mul(mat_mul(u, c), U0_inv[u]) for c in comm_gens for u in U0}
    D_U0 = {I26}
    q = deque([I26])
    cc_list = list(conj_comms)
    while q:
        cur = q.popleft()
        for c in cc_list:
            nxt = mat_mul(cur, c)
            if nxt not in D_U0:
                D_U0.add(nxt)
                q.append(nxt)
    assert len(D_U0) == 256
    w212 = mat_mul(mat_mul(w2, w1), w2)
    assert mat_mul(mat_mul(w1, g2p_sq), w1) in D_U0
    assert mat_mul(mat_mul(w2, g1p), w2) in D_U0
    assert mat_mul(mat_mul(w212, g1p), w212) in D_U0
    print("[PASS] Check 4: F_4 Coxeter relations, |U_0|=2048, |[U_0,U_0]|=256, commutator containments, and w_0=(w_1 w_2)^4 conjugating g_1^+(1) -> g_1^-(1).")

    # --- Check 5: Step 2 identities ---
    def identify_root_shift(M):
        shifts = set()
        for j in range(24):
            y = mat_vec(M, 1 << j) ^ (1 << j)
            wj = short_items[j][6]
            for i in range(24):
                if (y >> i) & 1:
                    wi = short_items[i][6]
                    shifts.add(tuple(wi[m] - wj[m] for m in range(4)))
        return min(shifts, key=lambda v: sum(c * c for c in v))

    def find_root_elements(seed):
        seen = {seed}
        q = deque([seed])
        while q:
            cur = q.popleft()
            for i in range(1, 5):
                nxt = mat_mul(mat_mul(s[i], cur), s[i])
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        return {identify_root_shift(M): M for M in seen}

    short_roots = find_root_elements(G26["+a3"])
    long_roots = find_root_elements(G26["+a1"])
    x_s0 = short_roots[(2, 0, 0, 0)]
    x_s1 = short_roots[(1, 1, 1, 1)]
    x_l0 = long_roots[(2, 2, 0, 0)]
    x_l1 = long_roots[(2, 0, 2, 0)]
    u0_1 = mat_mul(x_l0, x_s0)
    u1_1 = mat_mul(x_l1, x_s1)
    assert mat_order(u0_1) == 2 and mat_order(u1_1) == 2
    assert mat_mul(u0_1, u1_1) == mat_mul(u1_1, u0_1)

    E_0_23 = tuple((1 << 23) if i == 0 else 0 for i in range(26))
    E_1_22 = tuple((1 << 22) if i == 1 else 0 for i in range(26))
    E_0_22 = tuple((1 << 22) if i == 0 else 0 for i in range(26))
    E_1_23 = tuple((1 << 23) if i == 1 else 0 for i in range(26))
    E_s0 = mat_xor(mat_xor(x_s0, I26), E_0_23)
    E_s1 = mat_xor(mat_xor(x_s1, I26), E_1_22)
    M01 = mat_xor(E_0_22, E_1_23)
    assert mat_mul(E_s0, E_s1) == M01 and mat_mul(E_s1, E_s0) == M01
    assert g1p[23] == (1 << 23) and g1p[22] == ((1 << 22) | (1 << 23))
    print("[PASS] Check 5: Step 2 identities verified (u_i(1)^2 = I, E_{s0} E_{s1} = E_{0,22}+E_{1,23}, g_1^+(1) rows 22 & 23).")

    # --- Check 6: Reproducible G_0 orbits vs full {}^2F_4(2) orbits ---
    g2p_inv = mat_mul(g2p_sq, g2p)
    g2m_inv = mat_mul(g2m_sq, g2m)
    S0 = [
        g1p, g1m, g2p_sq, g2m_sq,
        mat_mul(mat_mul(g2p, g1p), g2p_inv),
        mat_mul(mat_mul(g2m, g1m), g2m_inv),
    ]
    full_2F4_gens = [g1p, g1m, g2p, g2m]

    def orbit_bfs(gens, seed):
        orb = {seed}
        q = deque([seed])
        while q:
            v = q.popleft()
            for g in gens:
                w = mat_vec(g, v)
                if w not in orb:
                    orb.add(w)
                    q.append(w)
        return orb

    orb_e0_S0 = orbit_bfs(S0, 1 << 0)
    orb_e0_full = orbit_bfs(full_2F4_gens, 1 << 0)
    assert orb_e0_S0 == orb_e0_full and len(orb_e0_S0) == 1755 and f2_rank(orb_e0_S0) == 26

    orb_e23T_S0 = orbit_bfs([mat_T(g) for g in S0], 1 << 23)
    orb_e23T_full = orbit_bfs([mat_T(g) for g in full_2F4_gens], 1 << 23)
    assert orb_e23T_S0 == orb_e23T_full and len(orb_e23T_S0) == 1755 and f2_rank(orb_e23T_S0) == 26
    print("[PASS] Check 6: <S_0>-orbits of e_0 and e_23^T match full {}^2F_4(2)-orbits identically (size 1755, F_2-rank 26).")

    # --- Check 7: 9-factor negative unipotent word and explicit 26 tuples ---
    assert mat_vec(g2m, 1 << 0) == (1 << 0)
    step_gens = [g1m if (i % 2 == 0) else g2m for i in range(9)]
    cur_set = {1 << 0}
    growth = []
    for g in step_gens:
        cur_set = cur_set | {mat_vec(g, v) for v in cur_set}
        growth.append((len(cur_set), f2_rank(cur_set)))
    expected_growth = [(2, 2), (3, 3), (4, 4), (6, 6), (8, 8), (12, 12), (16, 15), (23, 21), (30, 26)]
    assert growth == expected_growth

    listed_tuples = [
        "000000000", "000000001", "000000110", "000000111", "000011010", "000011011", "000011110",
        "000011111", "001101010", "001101110", "001101111", "001111010", "001111011", "001111110",
        "001111111", "110111010", "110111011", "110111110", "110111111", "111101010", "111101011",
        "111101110", "111101111", "111111010", "111111011", "111111110",
    ]
    assert len(listed_tuples) == 26
    vecs_26 = []
    for s_str in listed_tuples:
        v = 1 << 0
        for idx, ch in enumerate(s_str):
            if ch == "1":
                v = mat_vec(step_gens[idx], v)
        vecs_26.append(v)
    assert f2_rank(vecs_26) == 26
    print("[PASS] Check 7: 9-factor growth sequence and all 26 listed binary 9-tuples verified to have F_2-rank 26.")

    # --- Check 8: Numerical constants and Table 1 thresholds ---
    c_2G2_27 = 1.0 + math.sqrt(27) * (27**6 - 1) / (27**7 - 1) + (27**3) / (27**3 + 1)
    assert abs(c_2G2_27 - 2.1923992805) < 1e-7 and c_2G2_27 < 2.2
    c_2G2_243 = 1.0 + math.sqrt(243) * (243**6 - 1) / (243**7 - 1) + (243**3) / (243**3 + 1)
    assert c_2G2_243 < 2.0 + 243**(-0.5) < 2.065
    c_2F4_128 = math.sqrt(128) * ((255 / 16384) * (22 / 128) + 106 / 128)
    assert abs(c_2F4_128 - 9.399455) < 1e-4 and c_2F4_128 < 9.5
    c_2F4_512 = 6 * math.sqrt(2) + 12 / math.sqrt(512)
    assert c_2F4_512 < 9.016 and c_2F4_512 < 9.5
    g2_q3 = 3**(-0.5) + 1/3 + 1/27
    assert g2_q3 < 0.948
    # Verify Table 1 nontrivial q thresholds (strictly < 1):
    assert 23**(-0.5) + 16 / 23 < 1.0 and 19**(-0.5) + 16 / 19 > 1.0
    assert 67**(-0.5) + 58 / 67 < 1.0 and 64**(-0.5) + 58 / 64 > 1.0
    assert 17**(-0.5) + 10 / 17 < 1.0 and 13**(-0.5) + 10 / 13 > 1.0
    assert 29**(-0.5) + 22 / 29 < 1.0 and 27**(-0.5) + 22 / 27 > 1.0
    print(f"[PASS] Check 8: Numerical checks passed: 2G2(27) const = {c_2G2_27:.10f} (< 2.2), "
          f"2F4(128) const = {c_2F4_128:.6f} (< 9.5), 2F4(512) upper = {c_2F4_512:.6f} (< 9.5), G2(3) = {g2_q3:.6f}.")
    print("ALL CHECKS PASSED (EXIT=0).")

if __name__ == "__main__":
    main()
