#!/usr/bin/env python3
"""
Rigorous pure-integer outward-rounded interval verification for Theorem 1.5
(Uniqueness of the One-Sided Poisson Minimizer for C_*) in:
  David Vostrak,
  "Uniform Conditional Entropy Amplification on the Integers and Sharp
   Small-Entropy Skellam Limits" (2026).

This script uses ONLY Python standard-library exact integer arithmetic
(no floating-point arithmetic in any verification step). Every real quantity x
is represented by an integer pair (lo, hi) at fixed-point scale S = 2**64
satisfying lo / S <= x <= hi / S.

Verified claims:
  1. Step 1 (one-sided Poisson root bracket & upper bound at t = 1/2):
       s_lo = 419348389849 / 858993459200 in (0.488185777618, 0.488185777620)
       s_hi =   8386967797 /  17179869184 in (0.488185777618, 0.488185777620)
       g'(s_lo) < 0 < g'(s_hi), and g(1/2) < 1.275,
     where g(t) = H(P_t) - (1/2) ln(t).
  2. Step 3 (compact triangle T = {a >= b >= 0 : 16/25 <= a + b <= 16}):
       Adaptive quadtree subdivision of [0, 16]^2 certifying
         Psi(a, b) = H(P_a - P'_b) - (1/2) ln(a + b) >= 1.275 > g(s)
       for every (a, b) in T.
"""

from fractions import Fraction
import sys

SHIFT = 64
S = 1 << SHIFT  # 2**64

EXP_TERMS = 80    # Taylor truncation for exp(x) on [0, 16]
ATANH_TERMS = 15  # Odd-power truncation for atanh(w) on [0, 3 - 2*sqrt(2)]
LN2_TERMS = 28    # Odd-power truncation for ln(2) = 2 * atanh(1/3)
POIS_MAX_K = 64   # Poisson pmf truncation index for Step 3
ROOT_MAX_K = 20   # Poisson series truncation index for Step 1 g'(t)
HALF_MAX_K = 15   # Poisson series truncation index for Step 1 g(1/2)


# ---------------------------------------------------------------------------
# Basic outward-rounded fixed-point interval arithmetic at scale S = 2**64
# ---------------------------------------------------------------------------

def div_floor(a: int, b: int) -> int:
    assert b > 0
    return a // b


def div_ceil(a: int, b: int) -> int:
    assert b > 0
    return (a + b - 1) // b


def iv_from_frac(num: int, den: int) -> tuple[int, int]:
    """Exact outward bracket for num / den (den > 0)."""
    assert den > 0
    return (div_floor(num * S, den), div_ceil(num * S, den))


def iv_from_int(n: int) -> tuple[int, int]:
    v = n * S
    return (v, v)


def iv_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def iv_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - y[1], x[1] - y[0])


def iv_mul_nonneg(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    assert x[0] >= 0 and y[0] >= 0
    return (div_floor(x[0] * y[0], S), div_ceil(x[1] * y[1], S))


def iv_div_pos(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    """Outward bracket for x / y with x >= 0 and y > 0."""
    assert x[0] >= 0 and y[0] > 0
    return (div_floor(x[0] * S, y[1]), div_ceil(x[1] * S, y[0]))


# ---------------------------------------------------------------------------
# Transcendental primitives: ln(2), ln(u), exp(x), exp(-x)
# ---------------------------------------------------------------------------

def compute_ln2_iv() -> tuple[int, int]:
    """
    Outward bracket for ln(2) = 2 * sum_{j=0}^{infty} 1 / ((2j+1) * 3^(2j+1)).
    Tail after K terms is <= 2 / ((2K+1) * 3^(2K+1)) * (9/8) < 3 / ((2K+1) * 3^(2K+1)).
    """
    lo = 0
    hi = 0
    pow3 = 3
    for j in range(LN2_TERMS):
        den = (2 * j + 1) * pow3
        lo += div_floor(2 * S, den)
        hi += div_ceil(2 * S, den)
        pow3 *= 9
    tail_den = (2 * LN2_TERMS + 1) * pow3
    hi += div_ceil(3 * S, tail_den)
    assert lo <= hi
    return (lo, hi)


LN2_LO, LN2_HI = compute_ln2_iv()


def atanh_nonneg_exact_rat(num: int, den: int) -> tuple[int, int]:
    """
    Outward bracket for atanh(w) where w = num / den satisfies 0 <= w < 1/5.
    Since w^2 < 1/25, tail after M terms satisfies
      0 <= sum_{j >= M} w^(2j+1)/(2j+1) <= w^(2M+1) / ((2M+1)*(1 - 1/25))
                                        < 2 * w^(2M+1) / (2M+1).
    """
    assert 0 <= num and den > 0 and 5 * num < den
    if num == 0:
        return (0, 0)
    # Represent w^(2j+1) in outward fixed point at scale S
    w_lo, w_hi = iv_from_frac(num, den)
    w2_lo, w2_hi = iv_mul_nonneg((w_lo, w_hi), (w_lo, w_hi))

    p_lo, p_hi = w_lo, w_hi
    s_lo = 0
    s_hi = 0
    for j in range(ATANH_TERMS):
        odd = 2 * j + 1
        s_lo += div_floor(p_lo, odd)
        s_hi += div_ceil(p_hi, odd)
        p_lo = div_floor(p_lo * w2_lo, S)
        p_hi = div_ceil(p_hi * w2_hi, S)
    # Now p_hi / S >= w^(2*ATANH_TERMS + 1)
    tail_hi = div_ceil(2 * p_hi, 2 * ATANH_TERMS + 1)
    s_hi += tail_hi
    assert s_lo <= s_hi
    return (s_lo, s_hi)


def ln_exact_rat(p: int, q: int) -> tuple[int, int]:
    """
    Outward bracket for ln(p / q) for arbitrary positive integers p, q > 0.
    Binary range reduction finds unique integer k such that m = (p/q) * 2^(-k)
    satisfies 1/2 <= m^2 <= 2, i.e., m in [1/sqrt(2), sqrt(2)].
    Then z = (m - 1) / (m + 1) satisfies |z| <= 3 - 2*sqrt(2) < 1/5,
    and ln(p/q) = k * ln(2) + 2 * atanh(z).
    """
    assert p > 0 and q > 0
    k = 0
    pp, qq = p, q
    # Want qq^2 <= 2 * pp^2 <= 4 * qq^2  <=>  1/2 <= (pp/qq)^2 <= 2.
    while 2 * pp * pp > 4 * qq * qq:
        qq <<= 1
        k += 1
    while 2 * pp * pp < qq * qq:
        pp <<= 1
        k -= 1
    assert qq * qq <= 2 * pp * pp <= 4 * qq * qq

    if pp >= qq:
        a_lo, a_hi = atanh_nonneg_exact_rat(pp - qq, pp + qq)
        lnm_lo, lnm_hi = 2 * a_lo, 2 * a_hi
    else:
        a_lo, a_hi = atanh_nonneg_exact_rat(qq - pp, pp + qq)
        lnm_lo, lnm_hi = -2 * a_hi, -2 * a_lo

    if k >= 0:
        return (k * LN2_LO + lnm_lo, k * LN2_HI + lnm_hi)
    else:
        return (k * LN2_HI + lnm_lo, k * LN2_LO + lnm_hi)


def ln_iv(u_iv: tuple[int, int]) -> tuple[int, int]:
    """Outward bracket for ln(u) given positive fixed-point bracket u_iv."""
    u_lo, u_hi = u_iv
    assert u_lo > 0 and u_lo <= u_hi
    lo = ln_exact_rat(u_lo, S)[0]
    hi = ln_exact_rat(u_hi, S)[1]
    assert lo <= hi
    return (lo, hi)


def exp_nonneg_iv(x_iv: tuple[int, int]) -> tuple[int, int]:
    """
    Outward bracket for exp(x) for x in [0, 16].
    Since x <= 16 and EXP_TERMS = 80, the ratio x / (EXP_TERMS + 2) <= 16/82 < 1/5,
    so the Taylor remainder after term N = EXP_TERMS is bounded by
      0 <= sum_{k >= N+1} x^k / k! <= (x^(N+1)/(N+1)!) / (1 - 16/82) < 2 * x^(N+1)/(N+1)!.
    """
    x_lo, x_hi = x_iv
    assert 0 <= x_lo <= x_hi <= 16 * S
    t_lo = S
    t_hi = S
    sum_lo = S
    sum_hi = S
    for k in range(1, EXP_TERMS + 1):
        t_lo = div_floor(t_lo * x_lo, k * S)
        t_hi = div_ceil(t_hi * x_hi, k * S)
        sum_lo += t_lo
        sum_hi += t_hi
    # Term N+1 upper bound for remainder
    t_next_hi = div_ceil(t_hi * x_hi, (EXP_TERMS + 1) * S)
    sum_hi += 2 * t_next_hi
    assert sum_lo <= sum_hi
    return (sum_lo, sum_hi)


def exp_neg_nonneg_iv(x_iv: tuple[int, int]) -> tuple[int, int]:
    """Outward bracket for exp(-x) = 1 / exp(x) for x in [0, 16]."""
    return iv_div_pos((S, S), exp_nonneg_iv(x_iv))


# ---------------------------------------------------------------------------
# Step 1 verification: root bracket for s and g(1/2) < 1.275
# ---------------------------------------------------------------------------

def verify_step1_root_and_half() -> None:
    """
    Verify:
      (a) s_lo = 419348389849 / 858993459200, s_hi = 8386967797 / 17179869184
          lie strictly inside (0.488185777618, 0.488185777620);
      (b) g'(s_lo) < 0 < g'(s_hi), where g'(t) = E[ln(P_t + 1)] - ln(t) - 1/(2t);
      (c) g(1/2) = 1/2 + ln(2) + e^(-1/2) * sum_{k>=0} ln(k!) / (2^k k!) < 1.275.
    """
    s_lo = Fraction(419348389849, 858993459200)
    s_hi = Fraction(8386967797, 17179869184)
    assert Fraction(488185777618, 10**12) < s_lo < s_hi < Fraction(488185777620, 10**12)

    def g_prime_iv(t: Fraction) -> tuple[int, int]:
        assert Fraction(0) < t <= Fraction(16, 25)
        t_iv = iv_from_frac(t.numerator, t.denominator)
        em_iv = exp_neg_nonneg_iv(t_iv)

        # sum_{k=0}^{K} (t^k / k!) * ln(k + 1)
        # Tail for k >= K+1: using ln(k+1) <= k and t <= 16/25 < 1,
        #   sum_{k >= K+1} (t^k / k!) * k = t * sum_{j >= K} t^j / j!
        #                                <= 2 * t^(K+1) / K! = 2 * (K+1) * t^(K+1) / (K+1)!.
        pow_iv = (S, S)  # t^k / k!
        ser_lo = 0
        ser_hi = 0
        for k in range(0, ROOT_MAX_K + 1):
            if k > 0:
                pow_iv = (
                    div_floor(pow_iv[0] * t_iv[0], k * S),
                    div_ceil(pow_iv[1] * t_iv[1], k * S),
                )
            lnk_iv = ln_exact_rat(k + 1, 1)
            term_iv = iv_mul_nonneg(pow_iv, lnk_iv)
            ser_lo += term_iv[0]
            ser_hi += term_iv[1]
        # Next power t^(K+1) / (K+1)!
        next_pow_hi = div_ceil(pow_iv[1] * t_iv[1], (ROOT_MAX_K + 1) * S)
        ser_hi += 2 * (ROOT_MAX_K + 1) * next_pow_hi

        expect_iv = iv_mul_nonneg(em_iv, (ser_lo, ser_hi))
        lnt_iv = ln_exact_rat(t.numerator, t.denominator)
        inv2t_iv = iv_from_frac(t.denominator, 2 * t.numerator)
        return iv_sub(iv_sub(expect_iv, lnt_iv), inv2t_iv)

    gp_lo = g_prime_iv(s_lo)
    gp_hi = g_prime_iv(s_hi)
    assert gp_lo[1] < 0, f"Expected g'(s_lo) < 0, got hi={gp_lo[1]}"
    assert gp_hi[0] > 0, f"Expected g'(s_hi) > 0, got lo={gp_hi[0]}"

    # Upper bound on g(1/2) = 1/2 + ln(2) + e^(-1/2) * sum_{k>=2} ln(k!) / (2^k k!)
    # Note ln(k!) = sum_{j=2}^k ln(j). For tail k >= K+1, ln(k!) <= k*(k-1),
    # so sum_{k >= K+1} k(k-1) / (2^k k!) = (1/4) * sum_{j >= K-1} 1/(2^j j!)
    # <= (1/4) * 2 / (2^(K-1) * (K-1)!) = 1 / (2^K * (K-1)!).
    half_iv = iv_from_frac(1, 2)
    em_half_iv = exp_neg_nonneg_iv(half_iv)
    ln_fact_hi = 0
    ser_hi = 0
    fact = 1
    pow2 = 1
    for k in range(1, HALF_MAX_K + 1):
        fact *= k
        pow2 *= 2
        if k >= 2:
            ln_fact_hi += ln_exact_rat(k, 1)[1]
            # (ln(k!)) / (2^k * k!)
            ser_hi += div_ceil(ln_fact_hi, pow2 * fact)
    # Tail bound: 1 / (2^K * (K-1)!) where K = HALF_MAX_K
    fact_km1 = fact // HALF_MAX_K
    ser_hi += div_ceil(S, pow2 * fact_km1)

    g_half_hi = (
        iv_from_frac(1, 2)[1]
        + LN2_HI
        + div_ceil(em_half_iv[1] * ser_hi, S)
    )
    thresh_lo = iv_from_frac(1275, 1000)[0]
    assert g_half_hi < thresh_lo, (
        f"Expected g(1/2) < 1.275, got g_half_hi={g_half_hi} vs {thresh_lo}"
    )

    # Rigorous enclosure for C_* = g(s):
    # By convexity on (0, 16/25] with s in (s_lo, s_hi) and g'(s_lo) < 0,
    #   g(s_lo) + g'(s_lo) * (s_hi - s_lo) <= g(s) <= g(s_lo).
    def g_val_iv(t: Fraction) -> tuple[int, int]:
        assert Fraction(0) < t <= Fraction(16, 25)
        t_iv = iv_from_frac(t.numerator, t.denominator)
        em_iv = exp_neg_nonneg_iv(t_iv)
        lnt_iv = ln_exact_rat(t.numerator, t.denominator)
        # g(t) = t - (t + 1/2) ln(t) + e^(-t) * sum_{k>=2} (t^k / k!) ln(k!)
        pow_iv = (S, S)
        ln_fact_lo = 0
        ln_fact_hi = 0
        ser_lo = 0
        ser_hi = 0
        for k in range(1, ROOT_MAX_K + 1):
            pow_iv = (
                div_floor(pow_iv[0] * t_iv[0], k * S),
                div_ceil(pow_iv[1] * t_iv[1], k * S),
            )
            if k >= 2:
                lnk = ln_exact_rat(k, 1)
                ln_fact_lo += lnk[0]
                ln_fact_hi += lnk[1]
                term_iv = iv_mul_nonneg(pow_iv, (ln_fact_lo, ln_fact_hi))
                ser_lo += term_iv[0]
                ser_hi += term_iv[1]
        # Tail for k >= K+1: ln(k!) <= k(k-1), so
        #   sum_{k>=K+1} (t^k/k!) k(k-1) = t^2 sum_{j>=K-1} t^j/j!
        #                                <= 2 * t^(K+1) / (K-1)!
        #                                = 2 * K * (K+1) * t^(K+1) / (K+1)!.
        next_pow_hi = div_ceil(pow_iv[1] * t_iv[1], (ROOT_MAX_K + 1) * S)
        ser_hi += 2 * ROOT_MAX_K * (ROOT_MAX_K + 1) * next_pow_hi
        tail_term = iv_mul_nonneg(em_iv, (ser_lo, ser_hi))
        # -(t + 1/2) * ln(t) = (t + 1/2) * (-ln(t)), both positive since t < 1
        neg_lnt = (-lnt_iv[1], -lnt_iv[0])
        assert neg_lnt[0] > 0
        tp_half = iv_add(t_iv, iv_from_frac(1, 2))
        prod_iv = iv_mul_nonneg(tp_half, neg_lnt)
        return iv_add(iv_add(t_iv, prod_iv), tail_term)

    g_slo_iv = g_val_iv(s_lo)
    width_hi = iv_from_frac((s_hi - s_lo).numerator, (s_hi - s_lo).denominator)[1]
    # gp_lo[0] <= g'(s_lo) < 0, so g'(s_lo) * (s_hi - s_lo) >= gp_lo[0] * width_hi / S
    drop_lo = div_floor(gp_lo[0] * width_hi, S)  # negative integer
    c_star_lo = g_slo_iv[0] + drop_lo
    c_star_hi = g_slo_iv[1]
    assert iv_from_frac(12741689, 10**7)[1] < c_star_lo
    assert c_star_hi < iv_from_frac(12741691, 10**7)[0]

    print("Step 1 verified:")
    print(f"  s_lo = {s_lo.numerator}/{s_lo.denominator} -> g'(s_lo) <= {gp_lo[1]} / 2^64 < 0")
    print(f"  s_hi = {s_hi.numerator}/{s_hi.denominator} -> g'(s_hi) >= {gp_hi[0]} / 2^64 > 0")
    print(f"  g(1/2) <= {g_half_hi} / 2^64 < {thresh_lo} / 2^64 <= 1.275")
    print(f"  C_* = g(s) in [{c_star_lo}, {c_star_hi}] / 2^64 subset (1.2741689, 1.2741691)")


# ---------------------------------------------------------------------------
# Step 3 verification: outward fixed-point quadtree on T
# ---------------------------------------------------------------------------

def poisson_pmf_lower(lam: Fraction) -> list[int]:
    """
    Return integer list [p_0, ..., p_K] with K = POIS_MAX_K such that
    0 <= p_k / S <= P(Pois(lam) = k) for every k = 0, ..., K.
    """
    if lam == 0:
        out = [0] * (POIS_MAX_K + 1)
        out[0] = S
        return out
    lam_iv = iv_from_frac(lam.numerator, lam.denominator)
    em_lo = exp_neg_nonneg_iv(lam_iv)[0]
    out = [0] * (POIS_MAX_K + 1)
    # Compute lower bound for e^(-lam) * lam^k / k! iteratively
    cur = em_lo
    out[0] = cur
    for k in range(1, POIS_MAX_K + 1):
        cur = div_floor(cur * lam_iv[0], k * S)
        out[k] = cur
    return out


def skellam_entropy_lower(a0: Fraction, b0: Fraction) -> int:
    """
    Return integer H_lo such that H_lo / S <= H(P_{a0} - P'_{b0}).
    Uses exact downward-rounded Poisson pmfs, discrete convolution to obtain
    certified lower masses u_n <= p_n (0 <= u_n <= S), and the monotonicity
    identity
      H(p) = -1 + sum_n p_n (1 - ln p_n) >= -1 + sum_{u_n > 0} u_n (1 - ln u_n),
    since x -> x(1 - ln x) is strictly increasing on [0, 1] and sum p_n = 1.
    """
    pa = poisson_pmf_lower(a0)
    pb = poisson_pmf_lower(b0)
    # Trim trailing zeros for speed
    while len(pa) > 1 and pa[-1] == 0:
        pa.pop()
    while len(pb) > 1 and pb[-1] == 0:
        pb.pop()
    na = len(pa)
    nb = len(pb)
    # Convolution for difference n = i - j in [-(nb-1), na-1], shifted by nb-1
    conv = [0] * (na + nb - 1)
    offset = nb - 1
    for i, ai in enumerate(pa):
        if ai == 0:
            continue
        base = i + offset
        for j, bj in enumerate(pb):
            if bj == 0:
                continue
            conv[base - j] += div_floor(ai * bj, S)

    total = -S  # -1 at scale S
    for u in conv:
        if u <= 0:
            continue
        assert u <= S
        ln_u_hi = ln_exact_rat(u, S)[1]
        # Since u <= S, ln(u/S) <= 0, so 1 - ln(u/S) >= 1.
        # Guard against 1-ulp overshoot above 0 when u == S:
        if ln_u_hi > 0:
            ln_u_hi = 0
        factor_lo = S - ln_u_hi
        assert factor_lo >= S
        total += div_floor(u * factor_lo, S)
    return total


def verify_step3_quadtree() -> None:
    """
    Adaptive quadtree subdivision of [0, 16]^2 certifying
      Psi(a, b) = H(P_a - P'_b) - (1/2) ln(a + b) >= 1.275
    on the compact triangle T = {a >= b >= 0 : 16/25 <= a + b <= 16}.

    Any square Q = [a0, a1] x [b0, b1] disjoint from T (exact rational check:
    a1 < b0, or a1 + b1 < 16/25, or a0 + b0 > 16) is discarded.
    Every square intersecting T is accepted ONLY if the rectangle lower bound
      H_lo(P_{a0} - P'_{b0}) - (1/2) ln_hi(a1 + b1) >= 1.275
    holds on ALL of Q (including any portion crossing a = b or a + b = 16/25);
    otherwise Q is subdivided into four congruent subsquares.
    """
    t_min = Fraction(16, 25)
    t_max = Fraction(16, 1)
    thresh_hi = iv_from_frac(1275, 1000)[1]  # require lower bound >= ceil(1.275 * S)

    stack: list[tuple[Fraction, Fraction, Fraction, Fraction, int]] = [
        (Fraction(0), Fraction(16), Fraction(0), Fraction(16), 0)
    ]
    accepted = 0
    discarded = 0
    max_depth = 0
    min_margin_ulps: int | None = None

    while stack:
        a0, a1, b0, b1, depth = stack.pop()
        if a1 < b0 or (a1 + b1) < t_min or (a0 + b0) > t_max:
            discarded += 1
            continue

        h_lo = skellam_entropy_lower(a0, b0)
        s_top = a1 + b1
        ln_top_hi = ln_exact_rat(s_top.numerator, s_top.denominator)[1]
        # Upper bound for (1/2) ln(a1 + b1): ceil(ln_top_hi / 2)
        half_ln_hi = div_ceil(ln_top_hi, 2)
        psi_lo = h_lo - half_ln_hi

        if psi_lo >= thresh_hi:
            accepted += 1
            if depth > max_depth:
                max_depth = depth
            margin = psi_lo - thresh_hi
            if min_margin_ulps is None or margin < min_margin_ulps:
                min_margin_ulps = margin
        else:
            assert depth < 18, f"Quadtree exceeded depth limit at [{a0},{a1}]x[{b0},{b1}]"
            am = (a0 + a1) / 2
            bm = (b0 + b1) / 2
            nd = depth + 1
            stack.append((a0, am, b0, bm, nd))
            stack.append((am, a1, b0, bm, nd))
            stack.append((a0, am, bm, b1, nd))
            stack.append((am, a1, bm, b1, nd))

    assert accepted > 0 and min_margin_ulps is not None and min_margin_ulps >= 0
    print("Step 3 verified:")
    print(f"  Accepted squares : {accepted}")
    print(f"  Discarded squares: {discarded}")
    print(f"  Maximum depth    : {max_depth} (smallest side = 16 / 2^{max_depth})")
    print(f"  Min margin above 1.275: {min_margin_ulps} / 2^64")


def main() -> int:
    verify_step1_root_and_half()
    verify_step3_quadtree()
    print("ALL CHECKS PASSED (EXIT=0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
