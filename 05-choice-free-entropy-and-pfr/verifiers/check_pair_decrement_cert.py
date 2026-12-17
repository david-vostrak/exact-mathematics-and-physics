# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Stand-alone exact-Fraction checker for pair-decrement dual LP certificates on F_2^4.

Checks, from the JSON certificate alone and in exact Fraction arithmetic:
  (1) the subspace table is the 67 subspaces of F_2^4 (closed under XOR, distinct);
  (2) every stored row equals the row re-derived here from its semantic label
      (monotone, submodular, zero, disjoint-copy independence, law symmetry, normalisation, candidate, cap);
  (3) dual feasibility y >= 0, A^T y >= c column-wise for the unperturbed objective c = (0,...,0, 1, -1);
  (4) b.y == t_bound < 1, yielding decrement constant c = 1 - t_bound > 0.
"""
import json
import sys
from fractions import Fraction as F


def main():
    D = json.load(open(sys.argv[1], encoding="utf-8"))
    eta = F(D["eta"])
    subs = [frozenset(S) for S in D["subspaces"]]
    assert len(subs) == 67 and len(set(subs)) == 67
    for S in subs:
        assert 0 in S and all((a ^ b) in S for a in S for b in S) and all(0 <= v < 16 for v in S)
    idx = {S: i for i, S in enumerate(subs)}
    NV = 67
    TP, TM = 67, 68
    NCOL = 69
    assert D["n_columns"] == NCOL

    def span(vs):
        out = {0}
        for v in vs:
            out |= {x ^ v for x in out}
        return frozenset(out)

    def J(S, *vs):
        return idx[span(list(S) + list(vs))]

    def sup(S):
        m = 0
        for v in S:
            m |= v
        return m

    X1M, X2M = 1 | 4, 2 | 8

    def low(v, mask):
        y = v & mask
        return y & -y

    def addc(d, i, x):
        d[i] = d.get(i, F(0)) + x

    def penalty(d, v, C, mask):
        y = low(v, mask)
        assert y
        addc(d, idx[span([v])], eta / 2)
        addc(d, idx[C], eta / 2)
        addc(d, J(C, v), -eta / 2)
        addc(d, idx[span([v])], eta / 2)
        addc(d, idx[span([y])], -eta / 2)

    def cand_row(margin):
        row = {i: -x for i, x in margin.items() if x}
        row[TP] = F(1)
        row[TM] = F(-1)
        return row, F(0)

    def derive(lab):
        kind = lab[0]
        if kind == "disjoint":
            v1, E1, v2, E2 = lab[1], frozenset(lab[2]), lab[3], frozenset(lab[4])
            assert (v1 | sup(E1)) & (v2 | sup(E2)) == 0 and v1 & X1M and v2 & X2M and v1 not in E1 and v2 not in E2
            E12 = span(list(E1) + list(E2))
            mg = {}
            addc(mg, J(E12, v1 ^ v2), 1)
            addc(mg, idx[E12], -1)
            addc(mg, J(E1, v1), F(-1, 2))
            addc(mg, idx[E1], F(1, 2))
            addc(mg, J(E2, v2), F(-1, 2))
            addc(mg, idx[E2], F(1, 2))
            penalty(mg, v1, E1, X1M)
            penalty(mg, v2, E2, X2M)
            return cand_row(mg)
        if kind == "shared":
            a, b, S, w = lab[1], lab[2], frozenset(lab[3]), lab[4]
            assert a & X1M and b & X2M and a not in S and b not in S
            n1 = bin(a & X1M).count("1") + bin(b & X1M).count("1")
            n2 = bin(a & X2M).count("1") + bin(b & X2M).count("1")
            assert n1 <= 2 and n2 <= 2 and w == [0, 1, 5][n1] | [0, 2, 10][n2] and w != 0
            mg = {}
            addc(mg, idx[span([w])], 1)
            addc(mg, idx[span([a])], F(-1, 2))
            addc(mg, idx[span([b])], F(-1, 2))
            for v in (a, b):
                addc(mg, idx[span([v])], F(1, 2))
                addc(mg, idx[S], F(1, 2))
                addc(mg, J(S, v), F(-1, 2))
            penalty(mg, a, S, X1M)
            penalty(mg, b, S, X2M)
            return cand_row(mg)
        if kind == "bsg":
            T1, T2, T3, E = lab[1], lab[2], lab[3], frozenset(lab[4])
            assert T3 == T1 ^ T2 and T1 != T2 and T1 & X1M and T2 & X2M and T3 not in E
            C = span(list(E) + [T3])
            assert T1 not in C and T2 not in C
            mg = {}
            addc(mg, J(E, T1), 3)
            addc(mg, J(E, T2), 3)
            addc(mg, J(E, T1, T2), -3)
            addc(mg, idx[E], -3)
            addc(mg, J(E, T3), 2)
            addc(mg, idx[E], -2)
            addc(mg, J(E, T1), -1)
            addc(mg, idx[E], 1)
            addc(mg, J(E, T2), -1)
            addc(mg, idx[E], 1)
            penalty(mg, T1, C, X1M)
            penalty(mg, T2, C, X2M)
            return cand_row(mg)
        if kind == "cap":
            return {TP: F(1), TM: F(-1)}, F(10)
        raise ValueError(kind)

    def perm(v, p):
        o = 0
        for i in range(4):
            if (v >> i) & 1:
                o |= 1 << p[i]
        return o

    def valid_le(row, rhs):
        if rhs != 0:
            return False
        pos = [i for i, x in row.items() if x > 0]
        neg = [i for i, x in row.items() if x < 0]
        if len(row) == 2 and row[pos[0]] == 1 and row[neg[0]] == -1:
            return subs[pos[0]] < subs[neg[0]]
        if len(row) == 4 and all(row[i] == 1 for i in pos) and all(row[i] == -1 for i in neg) and len(pos) == 2:
            A, Bs = subs[neg[0]], subs[neg[1]]
            return {subs[pos[0]], subs[pos[1]]} == {A & Bs, span(list(A) + list(Bs))}
        return False

    def valid_eq(row, rhs):
        if row == {0: F(1)} and rhs == 0:
            return True
        if len(row) == 2 and rhs == 0:
            (i, x), (j, z) = sorted(row.items())
            if x == -z and abs(x) == 1:
                for p in ([2, 1, 0, 3], [0, 3, 2, 1]):
                    if frozenset(perm(v, p) for v in subs[i]) == subs[j]:
                        return True
        if len(row) == 3 and rhs == 0:
            pos = [i for i, x in row.items() if x == 1]
            neg = [i for i, x in row.items() if x == -1]
            if len(pos) == 1 and len(neg) == 2:
                A, Bs = subs[neg[0]], subs[neg[1]]
                return sup(A) & sup(Bs) == 0 and subs[pos[0]] == span(list(A) + list(Bs))
        if rhs == 1 and row == {idx[span([3])]: F(1), idx[span([1])]: F(-1, 2), idx[span([2])]: F(-1, 2)}:
            return True
        return False

    cvec = [F(x) for x in D["objective"]]
    assert cvec == [F(0)] * NV + [F(1), F(-1)], "objective must be unperturbed (0,...,0,1,-1)"
    tot = [F(0)] * NCOL
    by = F(0)
    kinds = {}
    for R in D["rows"]:
        lab = R["label"]
        y = F(R["y"])
        rhs = F(R["rhs"])
        row = {int(k): F(v) for k, v in R["coeffs"].items()}
        assert y >= 0
        if lab[0] == "le":
            assert valid_le(row, rhs), ("bad le row", lab)
        elif lab[0] in ("eq+", "eq-"):
            base = row if lab[0] == "eq+" else {i: -x for i, x in row.items()}
            brhs = rhs if lab[0] == "eq+" else -rhs
            assert valid_eq(base, brhs), ("bad eq row", lab, base, brhs)
        else:
            drow, drhs = derive(lab)
            drow = {i: x for i, x in drow.items() if x}
            assert drow == row and drhs == rhs, ("candidate row mismatch", lab)
        kinds[lab[0]] = kinds.get(lab[0], 0) + 1
        for j, x in row.items():
            tot[j] += y * x
        by += y * rhs
    assert all(tot[j] >= cvec[j] for j in range(NCOL)), "dual infeasible"
    assert by == F(D["t_bound"]) and by < 1
    print(
        "PASS eta=%s t_bound=%s decrement c=%s rows=%d kinds=%s"
        % (D["eta"], by, 1 - by, len(D["rows"]), json.dumps(kinds, sort_keys=True))
    )


if __name__ == "__main__":
    main()
