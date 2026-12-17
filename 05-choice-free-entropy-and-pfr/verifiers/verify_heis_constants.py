# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Exact rational-interval witnesses on the Heisenberg 2-groups D4 = H_1(F_2) and H_2(F_2) (zero floats):

(1) The additive 1/2-bit constant among subgroups containing the centre Z is sharp: a section subgroup S
    of a totally singular line/plane has sigma = 0 and min_H d(U_S, U_H) = 0, while min_{H >= Z} d(U_S, U_H) = 1/2.
(2) Lower bound for the best linear constant on D4: the two-point law X = 0.89 g + 0.11 g z (g of order 4)
    has min_H d(X, U_H) / sigma[X] >= 1.17.
"""
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from rational_entropy_lib import audit_zero_float_ast, check, dec_ceil, dec_floor
from finite_groups_lib import d_ruzsa, heis2, sigma, subgroups


def main():
    sz, dig = audit_zero_float_ast(os.path.abspath(__file__))
    print("AST zero-float PASS", sz, dig[:12])
    for n in (1, 2):
        els, mul, inv, pi, beta = heis2(n)
        subs = subgroups(mul, inv, len(els))
        Zs = frozenset(i for i, e in enumerate(els) if e[0] == 0)
        S = [els.index((0, 0)), els.index((1, 0))]
        X = {g: F(1, 2) for g in S}
        s = sigma(X, mul)
        dall = min((d_ruzsa(X, {h: F(1, len(H)) for h in H}, mul, inv) for H in subs), key=lambda v: v[1])
        dz = min((d_ruzsa(X, {h: F(1, len(H)) for h in H}, mul, inv) for H in subs if Zs <= H), key=lambda v: v[1])
        check(s[1] < F(1, 10 ** 20) and dall[1] < F(1, 10 ** 20) and dz[0] <= F(1, 2) <= dz[1], "section-subgroup witness")
        print(
            "H_%d: X uniform on {(0,0),(e0,0)} (singular line lift): sigma <= %s, min_H d <= %s, min_{H>=Z} d in [%s, %s]"
            % (n, dec_ceil(s[1], 6), dec_ceil(dall[1], 6), dec_floor(dz[0], 9), dec_ceil(dz[1], 9))
        )
    els, mul, inv, pi, beta = heis2(1)
    subs = subgroups(mul, inv, len(els))
    g, gz = els.index((3, 0)), els.index((3, 1))
    X = {g: F(89, 100), gz: F(11, 100)}
    s = sigma(X, mul)
    dmin = min((d_ruzsa(X, {h: F(1, len(H)) for h in H}, mul, inv) for H in subs), key=lambda v: v[0])
    ratio_lo = dmin[0] / s[1]
    check(ratio_lo > F(117, 100), "ratio > 1.17")
    print(
        "D4: X = 0.89 g + 0.11 gz (g of order 4): sigma in [%s, %s], min_H d in [%s, %s], ratio >= %s"
        % (dec_floor(s[0], 6), dec_ceil(s[1], 6), dec_floor(dmin[0], 6), dec_ceil(dmin[1], 6), dec_floor(ratio_lo, 6))
    )
    print("EXIT 0")


if __name__ == "__main__":
    main()
