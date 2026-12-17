# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Stand-alone exact-Fraction checker for an F_p split-penalty case-(b) witness.

Enumerates the complete template at the stored parameters (p, types, model, eta, dD, dB) without orbit reduction:
mono, pairwise submodularity, disjoint-block independence, type-preserving copy symmetry, K4m, K4p, K3, K2,
and every D, S, B candidate move.
PASS: every row holds, k = 1, and every candidate margin >= 0, so no decrement certificate exists at this eta.
"""
import hashlib
import itertools
import json
import sys
from fractions import Fraction as Fr


def main():
    D = json.load(open(sys.argv[1], encoding="utf-8"))
    p, types, model, eta, dD, dB = D["p"], D["types"], D["model"], Fr(D["eta"]), D["dD"], D["dB"]
    assert model in ("one_sym", "two_sym")
    n = len(types)
    NF = 2 if model == "two_sym" else 1
    X = {k: Fr(v) for k, v in D["x"].items()}
    vecs = list(itertools.product(range(p), repeat=n))
    Z0 = vecs[0]
    add = lambda u, v: tuple((a + b) % p for a, b in zip(u, v))
    mul = lambda c, v: tuple((c * a) % p for a in v)

    def close(S, v):
        out = set(S)
        for c in range(1, p):
            cv = mul(c, v)
            out |= {add(x, cv) for x in S}
        return frozenset(out)

    def span(vs_):
        S = frozenset([Z0])
        changed = True
        while changed:
            changed = False
            for v in vs_:
                if v not in S:
                    S = close(S, v)
                    changed = True
            vs_ = list(S)
        return S

    subs = {frozenset([Z0])}
    fr = [frozenset([Z0])]
    while fr:
        nx = []
        for S in fr:
            for v in vecs[1:]:
                if v not in S:
                    T = close(S, v)
                    if T not in subs:
                        subs.add(T)
                        nx.append(T)
        fr = nx
    def exact_log_p(n, base):
        assert n >= 1 and base >= 2
        d = 0
        m = n
        while m > 1:
            assert m % base == 0, (n, base)
            m //= base
            d += 1
        assert base ** d == n
        return d

    subs = sorted(subs, key=lambda S: (len(S), sorted(S)))
    dim = {S: exact_log_p(len(S), p) for S in subs}
    sv = lambda v: "".join(map(str, v))
    nm = lambda S: ";".join(sv(v) for v in sorted(S))
    Z = frozenset([Z0])

    def J(S, *vs_):
        T = S
        for v in vs_:
            if v not in T:
                T = close(T, v)
        return T

    def JS(A, B):
        return J(A, *B)

    def vsup(v):
        return sum(1 << i for i, a in enumerate(v) if a)

    def sp(S):
        m = 0
        for v in S:
            m |= vsup(v)
        return m

    def H(S):
        return X.get("h:" + nm(S), Fr(0))

    def Hc(E, a):
        return H(J(E, a)) - H(E)

    def M(f, E, a):
        rep = min(add(a, e) for e in E)
        return X.get("m:%d:%s:%s" % (f, nm(E), sv(rep)), Fr(0))

    def Lv(f):
        return X.get("L:%d" % f, Fr(0))

    def pv(v, q):
        out = [0] * n
        for i in range(n):
            out[q[i]] = v[i]
        return tuple(out)

    cnt = {}

    def need(c, name):
        cnt[name] = cnt.get(name, 0) + 1
        assert c, name

    need(H(Z) == 0, "h0")
    for E in subs:
        for v in vecs[1:]:
            if v not in E:
                need(H(J(E, v)) >= H(E), "mono")
    for i, A in enumerate(subs):
        for B in subs[i + 1 :]:
            need(H(A) + H(B) >= H(JS(A, B)) + H(A & B), "sub")
            if A != Z and B != Z and not sp(A) & sp(B):
                need(H(JS(A, B)) == H(A) + H(B), "ind")
    perms = [q for q in itertools.permutations(range(n)) if all(types[q[i]] == types[i] for i in range(n))]
    covers = []
    for E in subs:
        seen = set()
        for a in vecs[1:]:
            if a in E:
                continue
            rep = min(add(a, e) for e in E)
            if rep not in seen:
                seen.add(rep)
                covers.append((E, rep))
    for q in perms:
        for S in subs:
            need(H(S) == H(frozenset(pv(v, q) for v in S)), "symh")
        for f in range(NF):
            for (E, a) in covers:
                need(M(f, E, a) == M(f, frozenset(pv(v, q) for v in E), pv(a, q)), "symm")
    for f in range(NF):
        for (E, a) in covers:
            need(M(f, E, a) >= 0, "K4m")
            need(M(f, E, a) + Hc(E, a) - Lv(f) >= 0, "K4p")
            Fa = J(E, a)
            for b in vecs[1:]:
                if b in Fa:
                    continue
                E2 = J(E, b)
                need(M(f, E, a) + Hc(E, a) - Hc(E2, a) - M(f, E2, a) >= 0, "K3")
        full = (1 << n) - 1
        for parts in itertools.product(range(3), repeat=n):
            blk = [sum(1 << q for q in range(n) if parts[q] == t) for t in range(3)]
            if not blk[0] or not blk[1]:
                continue
            for E in subs:
                if span([v for v in E if any(vsup(v) & ~bb & full == 0 for bb in blk)]) != E:
                    continue
                for a in vecs[1:]:
                    if vsup(a) & ~blk[0] or a in E:
                        continue
                    for b in vecs[1:]:
                        if vsup(b) & ~blk[1] or b in E or add(a, b) in E:
                            continue
                        need(M(f, E, a) >= M(f, E, add(a, b)), "K2")

    def pen(slot, E, a):
        f = slot if NF == 2 else 0
        return M(f, E, a) + (Hc(E, a) - Lv(f)) / 2

    e0 = tuple(1 if i == 0 else 0 for i in range(n))
    e1 = tuple(1 if i == 1 else 0 for i in range(n))
    k = H(span([add(e0, mul(p - 1, e1))])) - H(span([e0])) / 2 - H(span([e1])) / 2
    need(k == 1, "k")
    bp = pen(0, Z, e0) + pen(1, Z, e1)
    st = {"min": None, "pen_nonneg": True}

    def cand(d, P1, P2, name):
        pp = pen(0, *P1) + pen(1, *P2) - bp
        mg = d + eta * pp - k
        st["pen_nonneg"] = st["pen_nonneg"] and pp >= 0
        st["min"] = mg if st["min"] is None or mg < st["min"] else st["min"]
        need(mg >= 0, name)

    bucket = {}
    for E1 in subs:
        if dim[E1] > dD:
            continue
        for a in vecs[1:]:
            if a not in E1:
                bucket.setdefault(vsup(a) | sp(E1), []).append((a, E1))
    for s1 in bucket:
        for s2 in bucket:
            if s1 & s2:
                continue
            for (a, E1) in bucket[s1]:
                for (b, E2) in bucket[s2]:
                    if dim[E1] + dim[E2] > dD:
                        continue
                    d = Hc(JS(E1, E2), add(a, mul(p - 1, b))) - Hc(E1, a) / 2 - Hc(E2, b) / 2
                    cand(d, (E1, a), (E2, b), "D")
    pos = {t: [q for q in range(n) if types[q] == t] for t in (1, 2)}
    for a in vecs[1:]:
        for b in vecs[1:]:
            w = [0] * n
            ok = True
            for t in (1, 2):
                cs = [a[q] for q in pos[t] if a[q]] + [(-b[q]) % p for q in pos[t] if b[q]]
                if len(cs) > len(pos[t]):
                    ok = False
                    break
                for q, c in zip(pos[t], cs):
                    w[q] = c
            if ok:
                cand(H(span([tuple(w)])) - H(span([a])) / 2 - H(span([b])) / 2, (Z, a), (Z, b), "S")
    for T1 in vecs[1:]:
        for T2 in vecs[1:]:
            Zs = add(T1, T2)
            if Zs == Z0:
                continue
            for E in subs:
                if dim[E] > dB or Zs in E:
                    continue
                C = J(E, Zs)
                if T1 in C or T2 in C:
                    continue
                I12 = H(J(E, T1)) + H(J(E, T2)) - H(J(E, T1, T2)) - H(E)
                cand(3 * I12 + 2 * Hc(E, Zs) - Hc(E, T1) - Hc(E, T2), (C, T1), (C, T2), "B")
    print(
        "PASS p=%d types=%s model=%s eta=%s dD=%d dB=%d min_margin=%s penalty_parts_nonneg=%s counts=%s sha12=%s"
        % (
            p,
            "".join(map(str, types)),
            model,
            eta,
            dD,
            dB,
            st["min"],
            st["pen_nonneg"],
            json.dumps(cnt, sort_keys=True),
            hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest()[:12],
        )
    )


if __name__ == "__main__":
    main()
