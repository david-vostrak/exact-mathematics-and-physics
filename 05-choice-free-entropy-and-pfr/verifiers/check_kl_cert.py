# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Stand-alone exact-Fraction checker for split-penalty decrement certificates on F_2^4.

Setting: four independent copies c0 = X1, c1 = X2, c2 = X1~, c3 = X2~ (X_i~ ~ X_i); linear forms are 4-bit masks.
Every row is re-derived from its descriptor after verifying its side conditions (mono, sub, K4m, K4p, K3, K2,
eq h0, ind, symh, symm) and candidate moves (D disjoint, S shared, B entropic BSG).
Verifies exact identity sum lam*margin + sum y*row + sum z*eq + delta*k == 0 with lam >= 0, sum lam = 1, y >= 0, delta > 0.
"""
import hashlib
import itertools
import json
import sys
from fractions import Fraction as Fr


def main():
    D = json.load(open(sys.argv[1], encoding="utf-8"))
    model, eta, delta = D["model"], Fr(D["eta"]), Fr(D["delta"])
    assert model in ("two_sym", "one_sym", "one_asym")
    NF = 2 if model == "two_sym" else 1

    def span(vs):
        s = {0}
        for v in vs:
            s |= {x ^ v for x in s}
        return frozenset(s)

    subs = set()
    for r in range(5):
        for vecs in itertools.combinations(range(1, 16), r):
            subs.add(span(vecs))
    subs = sorted(subs, key=lambda S: (len(S), sorted(S)))
    assert len(subs) == 67
    Z = frozenset({0})

    def J(*xs):
        vs = []
        for x in xs:
            vs += list(x) if isinstance(x, frozenset) else [x]
        return span(vs)

    def sp(S):
        m = 0
        for v in S:
            m |= v
        return m

    def key(S):
        return tuple(sorted(S))

    def lin(*terms):
        out = {}
        for c, d in terms:
            for k, v in d.items():
                out[k] = out.get(k, 0) + Fr(c) * v
        return {k: v for k, v in out.items() if v != 0}

    def h(S):
        return {("h", key(S)): Fr(1)}

    def hc(E, a):
        return lin((1, h(J(E, a))), (-1, h(E)))

    def m(f, E, a):
        assert a not in E
        assert 0 <= f < NF
        return {("m", f, key(E), key(J(E, a))): Fr(1)}

    def Lc(f):
        return {("L", f): Fr(1)}

    def perm(v, p):
        o = 0
        for i in range(4):
            if (v >> i) & 1:
                o |= 1 << p[i]
        return o

    PERMS = ([2, 1, 0, 3], [0, 3, 2, 1])

    def row(desc):
        t = desc[0]
        if t == "mono":
            E, Fv = subs[desc[1]], subs[desc[2]]
            assert E <= Fv
            return lin((1, h(Fv)), (-1, h(E)))
        if t == "sub":
            A, B = subs[desc[1]], subs[desc[2]]
            return lin((1, h(A)), (1, h(B)), (-1, h(J(A, B))), (-1, h(A & B)))
        f, E, a = desc[1], subs[desc[2]], desc[3]
        if t == "K4m":
            return m(f, E, a)
        if t == "K4p":
            return lin((1, m(f, E, a)), (1, hc(E, a)), (-1, Lc(f)))
        if t == "K3":
            b = desc[4]
            assert b not in J(E, a)
            E2 = J(E, b)
            return lin((1, m(f, E, a)), (1, hc(E, a)), (-1, hc(E2, a)), (-1, m(f, E2, a)))
        if t == "K2":
            b, S1, S2, S3 = desc[4:8]
            assert S1 & S2 == 0 and S1 & S3 == 0 and S2 & S3 == 0 and S1 | S2 | S3 == 15 and S1 and S2
            assert a & ~S1 == 0 and b & ~S2 == 0 and b not in E and (a ^ b) not in E
            assert J(*[frozenset(v for v in E if v & ~blk == 0) for blk in (S1, S2, S3)]) == E
            return lin((1, m(f, E, a)), (-1, m(f, E, a ^ b)))
        raise AssertionError("unknown row " + t)

    def eq(desc):
        t = desc[0]
        if t == "h0":
            return h(Z)
        if t == "ind":
            A, B = subs[desc[1]], subs[desc[2]]
            assert A != Z and B != Z and sp(A) & sp(B) == 0
            return lin((1, h(J(A, B))), (-1, h(A)), (-1, h(B)))
        p = PERMS[desc[1]]
        if t == "symh":
            S = subs[desc[2]]
            return lin((1, h(S)), (-1, h(frozenset(perm(v, p) for v in S))))
        if t == "symm":
            f, E, Fv = desc[2], subs[desc[3]], subs[desc[4]]
            assert E < Fv and len(Fv) == 2 * len(E)
            a = min(Fv - E)
            E2 = frozenset(perm(v, p) for v in E)
            return lin((1, m(f, E, a)), (-1, m(f, E2, perm(a, p))))
        raise AssertionError("unknown eq " + t)

    def pen(slot, E, a):
        f = slot if NF == 2 else 0
        if model == "one_asym":
            return m(f, E, a) if slot == 0 else lin((1, m(f, E, a)), (1, hc(E, a)), (-1, Lc(f)))
        return lin((1, m(f, E, a)), (Fr(1, 2), hc(E, a)), (Fr(-1, 2), Lc(f)))

    k = lin((1, h(span([3]))), (Fr(-1, 2), h(span([1]))), (Fr(-1, 2), h(span([2]))))
    base = lin((1, k), (eta, pen(0, Z, 1)), (eta, pen(1, Z, 2)))

    def cand(lab):
        t, a, e1, b, e2 = lab
        E1, E2 = subs[e1], subs[e2]
        if t == "D":
            assert a not in E1 and b not in E2 and (a | sp(E1)) & (b | sp(E2)) == 0
            E12 = J(E1, E2)
            d = lin((1, hc(E12, a ^ b)), (Fr(-1, 2), hc(E1, a)), (Fr(-1, 2), hc(E2, b)))
            P1, P2 = (E1, a), (E2, b)
        elif t == "S":
            assert E1 == E2 and a not in E1 and b not in E1
            n1 = bin(a & 5).count("1") + bin(b & 5).count("1")
            n2 = bin(a & 10).count("1") + bin(b & 10).count("1")
            assert n1 <= 2 and n2 <= 2 and n1 + n2 > 0
            w = [0, 1, 5][n1] | [0, 2, 10][n2]
            d = lin((1, h(span([w]))), (Fr(-1, 2), h(span([a]))), (Fr(-1, 2), h(span([b]))))
            for v in (a, b):
                d = lin((1, d), (Fr(1, 2), h(span([v]))), (Fr(1, 2), h(E1)), (Fr(-1, 2), h(J(E1, v))))
            P1, P2 = (E1, a), (E1, b)
        elif t == "B":
            assert E1 == E2 and a != b
            T3 = a ^ b
            C = J(E1, T3)
            assert T3 not in E1 and a not in C and b not in C
            I12 = lin((1, h(J(E1, a))), (1, h(J(E1, b))), (-1, h(J(E1, a, b))), (-1, h(E1)))
            d = lin((3, I12), (2, hc(E1, T3)), (-1, hc(E1, a)), (-1, hc(E1, b)))
            P1, P2 = (C, a), (C, b)
        else:
            raise AssertionError(t)
        return lin((1, d), (eta, pen(0, *P1)), (eta, pen(1, *P2)), (-1, base))

    tot = {}
    lam_sum = Fr(0)
    for lab, v in D["candidates"]:
        v = Fr(v)
        assert v >= 0
        lam_sum += v
        tot = lin((1, tot), (v, cand(tuple(lab))))
    for desc, v in D["rows"]:
        v = Fr(v)
        assert v >= 0
        tot = lin((1, tot), (v, row(tuple(desc))))
    for desc, v in D["eqs"]:
        tot = lin((1, tot), (Fr(v), eq(tuple(desc))))
    tot = lin((1, tot), (delta, k))
    assert lam_sum == 1, lam_sum
    assert delta > 0
    assert not tot, ("identity fails", list(tot.items())[:5])
    sha = hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest()[:12]
    print(
        "PASS model=%s eta=%s delta=%s (%.6g) candidates=%d rows=%d eqs=%d cert_sha12=%s"
        % (model, eta, delta, float(delta), len(D["candidates"]), len(D["rows"]), len(D["eqs"]), sha)
    )


if __name__ == "__main__":
    main()
