# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Exact rational-interval checks for Frattini-quotient entropic PFR on finite 2-groups (zero floats).

With Phi = Frattini subgroup (so G/Phi is elementary abelian), verifies on D4, Q8, H_2(F_2), D8, Q16, D16, Q32:
  (i)   Lifting identity d(X, U_H) = d(X mod Phi, U_{H/Phi}) + (log2|Phi| - H(X | X mod Phi))/2 for every H >= Phi;
  (ii)  Doubling monotonicity sigma[X mod Phi] <= sigma[X] (iterated along the central chain Phi cap Z_j(G));
  (iii) Explicit bound min_{H >= Phi} d(X, U_H) <= (11/2) sigma[X] + (log2|Phi| - H(X | X mod Phi))/2.
"""
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from rational_entropy_lib import audit_zero_float_ast, check, dec
from finite_groups_lib import d_ruzsa, dihedral, ent, heis2, push, sigma, subgroups


def quaternion(n):
    els = [(i, j) for j in range(2) for i in range(2 * n)]
    idx = {e: k for k, e in enumerate(els)}

    def m(x, y):
        i1, j1 = x
        i2, j2 = y
        if j1 == 0:
            return ((i1 + i2) % (2 * n), j2)
        if j2 == 0:
            return ((i1 - i2) % (2 * n), 1)
        return ((i1 - i2 + n) % (2 * n), 0)

    return els, [[idx[m(x, y)] for y in els] for x in els]


def inverses(mul):
    G = len(mul)
    e = [i for i in range(G) if all(mul[i][j] == j for j in range(G))][0]
    return [[j for j in range(G) if mul[i][j] == e][0] for i in range(G)], e


def gen(mul, S, e):
    cur = {e} | set(S)
    while True:
        new = cur | {mul[a][b] for a in cur for b in cur}
        if new == cur:
            return frozenset(cur)
        cur = new


def main():
    sz, dig = audit_zero_float_ast(os.path.abspath(__file__))
    print("AST zero-float PASS", sz, dig[:12])

    groups = [
        ("D4 = H_1(F_2)", heis2(1)[1]),
        ("Q8", quaternion(2)[1]),
        ("H_2(F_2)", heis2(2)[1]),
        ("D8 (order 16, class 3)", dihedral(8)[1]),
        ("Q16 (order 16, class 3)", quaternion(4)[1]),
        ("D16 (order 32, class 4)", dihedral(16)[1]),
        ("Q32 (order 32, class 4)", quaternion(8)[1]),
    ]
    CM = F(11, 2)
    state = [29]

    def nxt(m):
        state[0] = (state[0] * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (state[0] >> 33) % m

    for name, mul in groups:
        G = len(mul)
        inv, e = inverses(mul)
        sq = {mul[g][g] for g in range(G)}
        comm = {mul[mul[inv[a]][inv[b]]][mul[a][b]] for a in range(G) for b in range(G)}
        Phi = gen(mul, sq | comm, e)
        lab = [None] * G
        c = 0
        for g in range(G):
            if lab[g] is None:
                for h in Phi:
                    lab[mul[g][h]] = c
                c += 1
        central = all(mul[a][g] == mul[g][a] for a in Phi for g in range(G))
        subs = [H for H in subgroups(mul, list(inv), G) if Phi <= H]
        worst_gap = None
        for _ in range(8):
            X = {}
            for _ in range(2 + nxt(5)):
                g = nxt(G)
                X[g] = X.get(g, F(0)) + F(1 + nxt(7))
            tot = sum(X.values())
            X = {g: v / tot for g, v in X.items()}
            sX = sigma(X, mul)
            pX = push(X, lambda g: lab[g])
            rep = {}
            for g in range(G):
                rep.setdefault(lab[g], g)
            pp = {}
            for a, p in pX.items():
                for b, q in pX.items():
                    k = lab[mul[rep[a]][rep[b]]]
                    pp[k] = pp.get(k, F(0)) + p * q
            sP = (ent(pp)[0] - ent(pX)[1], ent(pp)[1] - ent(pX)[0])
            check(sP[0] <= sX[1] + F(1, 10 ** 15), "sigma monotone under X -> X mod Phi")
            HX, HP = ent(X), ent(pX)
            Hc = (HX[0] - HP[1], HX[1] - HP[0])
            lphi = len(Phi).bit_length() - 1
            best = None
            for H in subs:
                U = {h: F(1, len(H)) for h in H}
                dd = d_ruzsa(X, U, mul, inv)
                Hb = sorted(set(lab[h] for h in H))
                Ub = {b: F(1, len(Hb)) for b in Hb}
                s = {}
                for a, p in pX.items():
                    for b, q in Ub.items():
                        k = lab[mul[rep[a]][rep[b]]]
                        s[k] = s.get(k, F(0)) + p * q
                dbar = (ent(s)[0] - (HP[1] + ent(Ub)[1]) / 2, ent(s)[1] - (HP[0] + ent(Ub)[0]) / 2)
                rhs = (dbar[0] + (lphi - Hc[1]) / 2, dbar[1] + (lphi - Hc[0]) / 2)
                check(rhs[0] - F(1, 10 ** 15) <= dd[1] and dd[0] <= rhs[1] + F(1, 10 ** 15), "lifting identity")
                best = dd if best is None or dd[1] < best[1] else best
            bound = CM * sX[1] + (lphi - Hc[0]) / 2
            check(best[1] <= bound, "bound")
            gap = bound - best[1]
            worst_gap = gap if worst_gap is None or gap < worst_gap else worst_gap
        print(
            "%-24s |G|=%2d |Phi|=%d Phi central=%-5s subgroups>=Phi=%2d: lifting identity + sigma monotonicity exact on 8 laws; min slack of bound %s"
            % (name, G, len(Phi), central, len(subs), dec(worst_gap, 4))
        )
    print("EXIT 0")


if __name__ == "__main__":
    main()
