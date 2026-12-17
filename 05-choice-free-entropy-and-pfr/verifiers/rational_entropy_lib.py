# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
"""Elementary exact rational-interval logarithm and entropy helpers (stdlib only, zero floats).

Uses the textbook Taylor series ln((1+y)/(1-y)) = 2 * sum_{k>=0} y^{2k+1}/(2k+1) on |y| <= 1/3
after scaling positive rationals into [1, 2], with an explicit geometric tail bound.
"""
import ast
import hashlib
from fractions import Fraction as F

_LN2_CACHE = None


def check(cond, msg="verification failure"):
    if not cond:
        raise RuntimeError("VERIFICATION FAILURE: " + str(msg))


def audit_zero_float_ast(path):
    """Static AST check confirming a Python verifier uses zero floating-point literals or float calls."""
    with open(path, "rb") as fh:
        raw = fh.read()
    tree = ast.parse(raw.decode("utf-8"), filename=path)
    banned_imports = {"math", "cmath", "numpy", "scipy", "random", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise RuntimeError("Zero-float AST audit failed on constant %r in %s" % (node.value, path))
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    raise RuntimeError("Zero-float AST audit failed on import %s in %s" % (alias.name, path))
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_imports:
                raise RuntimeError("Zero-float AST audit failed on from-import %s in %s" % (node.module, path))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            raise RuntimeError("Zero-float AST audit failed on call %s in %s" % (node.func.id, path))
    return len(raw), hashlib.sha256(raw).hexdigest()


def _atanh2_pos(y, terms=45):
    """For 0 <= y <= 1/3, return exact rational interval [lo, hi] containing ln((1+y)/(1-y))."""
    if y == 0:
        return F(0), F(0)
    s = F(0)
    p = y
    y2 = y * y
    for k in range(terms):
        s += p / (2 * k + 1)
        p *= y2
    rem = p / ((2 * terms + 1) * (1 - y2))
    return 2 * s, 2 * (s + rem)


def ln2_iv(terms=45):
    global _LN2_CACHE
    if _LN2_CACHE is None:
        _LN2_CACHE = _atanh2_pos(F(1, 3), terms)
    return _LN2_CACHE


def ln_iv(x, terms=40):
    """Return exact rational interval [lo, hi] containing ln(x) for positive rational x."""
    x = F(x)
    check(x > 0, "ln_iv requires x > 0")
    if x == 1:
        return F(0), F(0)
    if x < 1:
        lo, hi = ln_iv(F(1) / x, terms)
        return -hi, -lo
    k = max(0, x.numerator.bit_length() - x.denominator.bit_length() - 1)
    x = x / (1 << k)
    while x >= 2:
        x /= 2
        k += 1
    while x < 1:
        x *= 2
        k -= 1
    # Quantize x into an enclosing dyadic bracket [xl, xh] at 2^-160 to prevent denominator blowup.
    q = 1 << 160
    num_q = x.numerator * q
    xl = F(num_q // x.denominator, q)
    xh = xl if num_q % x.denominator == 0 else F(num_q // x.denominator + 1, q)
    l_lo, _ = _atanh2_pos((xl - 1) / (xl + 1), terms)
    _, l_hi = _atanh2_pos((xh - 1) / (xh + 1), terms)
    l2_lo, l2_hi = ln2_iv()
    return l_lo + k * l2_lo, l_hi + k * l2_hi


def log2_iv(num, den=1, terms=40):
    """Return exact rational interval [lo, hi] containing log2(num / den) for num, den > 0."""
    x = F(num, den)
    check(x > 0, "log2_iv requires positive ratio")
    if x == 1:
        return F(0), F(0)
    if x < 1:
        lo, hi = log2_iv(x.denominator, x.numerator, terms)
        return -hi, -lo
    # Exact dyadic shortcut:
    if (x.numerator & (x.numerator - 1)) == 0 and (x.denominator & (x.denominator - 1)) == 0:
        val = F(x.numerator.bit_length() - x.denominator.bit_length())
        return val, val
    ln_lo, ln_hi = ln_iv(x, terms)
    l2_lo, l2_hi = ln2_iv()
    return ln_lo / l2_hi, ln_hi / l2_lo


def H_iv(vals):
    """Return exact rational interval [lo, hi] for Shannon entropy (in bits) of a probability list."""
    lo, hi = F(0), F(0)
    for v in vals:
        if v > 0:
            v = F(v)
            l_lo, l_hi = log2_iv(v.denominator, v.numerator)
            lo += v * l_lo
            hi += v * l_hi
    return lo, hi


def H_nats_iv(vals):
    """Return exact rational interval [lo, hi] for Shannon entropy (in nats) of a probability list."""
    lo, hi = F(0), F(0)
    for v in vals:
        if v > 0:
            v = F(v)
            l_lo, l_hi = ln_iv(F(1) / v)
            lo += v * l_lo
            hi += v * l_hi
    return lo, hi


def dec(x, d=9):
    """Format an exact Fraction to d decimal digits (truncating toward zero; use dec_floor/dec_ceil for outward bounds)."""
    x = F(x)
    s = "-" if x < 0 else ""
    x = abs(x)
    ip = x.numerator // x.denominator
    frac_part = ((x - ip) * (10 ** d))
    fd = frac_part.numerator // frac_part.denominator
    return s + str(ip) + "." + str(fd).rjust(d, "0")


def dec_floor(x, d=9):
    """Format an exact Fraction as a d-digit outward lower bound (exact floor toward -infinity, zero floats)."""
    x = F(x)
    scale = 10 ** d
    if x >= 0:
        q = (x.numerator * scale) // x.denominator
        return str(q // scale) + "." + str(q % scale).rjust(d, "0")
    ax = -x
    q = (ax.numerator * scale + ax.denominator - 1) // ax.denominator
    return "-" + str(q // scale) + "." + str(q % scale).rjust(d, "0")


def dec_ceil(x, d=9):
    """Format an exact Fraction as a d-digit outward upper bound (exact ceiling toward +infinity, zero floats)."""
    x = F(x)
    scale = 10 ** d
    if x >= 0:
        q = (x.numerator * scale + x.denominator - 1) // x.denominator
        return str(q // scale) + "." + str(q % scale).rjust(d, "0")
    ax = -x
    q = (ax.numerator * scale) // ax.denominator
    return "-" + str(q // scale) + "." + str(q % scale).rjust(d, "0")
