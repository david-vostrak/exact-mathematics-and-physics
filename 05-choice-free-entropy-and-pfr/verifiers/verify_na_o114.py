# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Exact rational-interval verification of the non-abelian fibre-doubling inequality (zero floats).

For a law X on a finite group G, normal subgroup N, and projection pi : G -> G/N:
  sigma = H(X1 X2) - H(X),  sigma_pi = H(pi X1 pi X2) - H(pi X),  fib = H(X1 Y1 | Q1) - H(X1 | Q1),
  dR = H(X2^-1 Y1 X2 | Q1, Q2) - H(Y1 | Q1) = I(X2^-1 Y1 X2 : X2 | Q1, Q2).
Checks:
  (i)  fib <= 2(sigma - sigma_pi) + dR on 132 exact laws across 11 non-abelian quotients;
  (ii) dR = 0 identically when N is central;
  (iii) S4/V4 uniform law on 4 elements attains fib = 2(sigma - sigma_pi) exactly (all entropies dyadic).
"""
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from rational_entropy_lib import H_iv, audit_zero_float_ast, check, dec_ceil, dec_floor
from finite_groups_lib import coset_map, setups


def ent(d):
    return H_iv([v for v in d.values() if v > 0])


def acc(d, k, v):
    d[k] = d.get(k, F(0)) + v


def exact_quantities(w, mul, pi, inv):
    G = len(w)
    supp = [i for i in range(G) if w[i] > 0]
    qw = {}
    for i in supp:
        acc(qw, pi[i], w[i])
    fib = {a: {i: w[i] / qa for i in supp if pi[i] == a} for a, qa in qw.items()}
    s12 = {}
    for i in supp:
        for j in supp:
            acc(s12, mul[i][j], w[i] * w[j])
    rep = {}
    for i in range(G):
        rep.setdefault(pi[i], i)
    q12 = {}
    for a, x in qw.items():
        for b, y in qw.items():
            acc(q12, pi[mul[rep[a]][rep[b]]], x * y)
    HX, HS, HQ, HQS = ent({i: w[i] for i in supp}), ent(s12), ent(qw), ent(q12)
    sig = (HS[0] - HX[1], HS[1] - HX[0])
    sigq = (HQS[0] - HQ[1], HQS[1] - HQ[0])
    fb = (F(0), F(0))
    dR = (F(0), F(0))
    for a, qa in qw.items():
        r = {}
        for x, px in fib[a].items():
            for y, py in fib[a].items():
                acc(r, mul[x][y], px * py)
        hr, hf = ent(r), ent(fib[a])
        fb = (fb[0] + qa * (hr[0] - hf[1]), fb[1] + qa * (hr[1] - hf[0]))
        for b, qb in qw.items():
            c = {}
            for y, py in fib[a].items():
                for x, px in fib[b].items():
                    acc(c, mul[mul[inv[x]][y]][x], py * px)
            hc = ent(c)
            dR = (dR[0] + qa * qb * (hc[0] - hf[1]), dR[1] + qa * qb * (hc[1] - hf[0]))
    return sig, sigq, fb, dR


def inv_table(mul):
    G = len(mul)
    e = [i for i in range(G) if all(mul[i][j] == j for j in range(G))][0]
    return [[j for j in range(G) if mul[i][j] == e][0] for i in range(G)]


def is_central(mul, N):
    return all(mul[n][g] == mul[g][n] for n in N for g in range(len(mul)))


def main():
    sz, dig = audit_zero_float_ast(os.path.abspath(__file__))
    print("AST zero-float PASS", sz, dig[:12])
    state = [20261210]

    def nxt(m):
        state[0] = (state[0] * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (state[0] >> 33) % m

    total = 0
    for name, els, mul, N, central in setups():
        check(is_central(mul, N) == central, "centrality flag")
        pi = coset_map(els, mul, N)
        inv = inv_table(mul)
        G = len(els)
        worst_plain = None
        for _ in range(12):
            k = 2 + nxt(4)
            S = []
            while len(S) < k:
                c = nxt(G)
                S = S + [c] if c not in S else S
            wts = [1 + nxt(8) for _ in S]
            tot = sum(wts)
            w = [F(0)] * G
            for i, x in zip(S, wts):
                w[i] = F(x, tot)
            sig, sigq, fb, dR = exact_quantities(w, mul, pi, inv)
            slack_def = 2 * (sig[0] - sigq[1]) + dR[0] - fb[1]
            check(slack_def >= -F(1, 10 ** 20), "defect inequality violated at %s" % name)
            if central:
                check(
                    dR[1] - dR[0] < F(1, 10 ** 20)
                    and dR[0] <= F(1, 10 ** 20)
                    and dR[1] >= -F(1, 10 ** 20),
                    "dR must vanish for central N",
                )
            plain = 2 * (sig[0] - sigq[1]) - fb[1]
            worst_plain = plain if worst_plain is None or plain < worst_plain else worst_plain
            total += 1
        print(
            "%-18s central=%s 12 exact laws: defect inequality OK; min plain slack 2(sig-sigpi)-fib >= %s"
            % (name, central, dec_floor(worst_plain, 6))
        )
    name, els, mul, N, central = [s for s in setups() if s[0] == "S4/V4"][0]
    pi = coset_map(els, mul, N)
    inv = inv_table(mul)
    w = [F(0)] * 24
    for i in (2, 4, 8, 13):
        w[i] = F(1, 4)
    sig, sigq, fb, dR = exact_quantities(w, mul, pi, inv)
    print("S4/V4 equality witness, support", [els[i] for i in (2, 4, 8, 13)])
    print(
        "  sigma in [%s,%s] sigma_pi in [%s,%s] fib in [%s,%s] dR in [%s,%s]"
        % (
            dec_floor(sig[0]), dec_ceil(sig[1]),
            dec_floor(sigq[0]), dec_ceil(sigq[1]),
            dec_floor(fb[0]), dec_ceil(fb[1]),
            dec_floor(dR[0]), dec_ceil(dR[1]),
        )
    )
    check(sig[0] <= F(3, 2) <= sig[1] and sigq[0] <= 1 <= sigq[1] and fb[0] <= 1 <= fb[1], "equality witness values")
    print("checked laws:", total, "EXIT 0")


if __name__ == "__main__":
    main()
