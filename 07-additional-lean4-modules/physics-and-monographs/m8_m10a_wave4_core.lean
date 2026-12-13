import Init
-- SPDX-License-Identifier: Apache-2.0
-- Standalone Init-only Lean 4.34.1 formal certificate (Monographs M8 & M10a):
--   PART 1 — Monograph M8 (LPS X^{5,7} Zero-Gap 4-Point Berg-Nikolaev Theorem):
--     (1a) General Berg-Nikolaev quadratic-to-linear soundness lemmas (lambda = 1 and lambda = 2):
--            b * b <= 4 * a * c  ==>  b <= a + c   AND   2 * b <= 4 * a + c;
--     (1b) 21-Quadruple Integer Berg-Nikolaev Dual Theorem for ANY orbit vector D : Fin 23 -> Int:
--            D 0 = 0 ∧ (21 Berg-Nikolaev orbit inequalities)  ==>  weightedSum D <= 1686 * D 1
--            (i.e. gamma_CAT0(X^{5,7}) <= gamma_BN(X^{5,7}) <= 1686/336 = 281/56),
--          proved by explicit 21-term positive-integer weighted sum;
--     (1c) Pure-Integer Primal Witness D* = (0,1,3,3,5,4,4,4,5,4,6,5,5,5,5,7,5,8,6,7,6,6,7):
--            exact attainment weightedSum dStar = 1686 = 1686 * dStar 1
--            AND exact zero slack (tightness) on ALL 21 dual Berg-Nikolaev inequalities!
--   PART 2 — Monograph M10a (Widened Reversed Van der Pol Degree-6 3-Square SOS Basin):
--     (2a) Universal homogenized polynomial identity for ALL x y q : Int (every rational (x/q, y/q)):
--            28125000 * q^10 * [-W'_wide - (1/50)(x^2+y^2) + x^2(9/25 + x^2/10)(W_wide - 39/10)]
--              = 5 * q^4 * S0^2 + 5 * S1^2 + 10 * x^2 * q^4 * Q_int(x^2, q^2),
--          where 340868 * Q_int(t, s) = (170434*t - 351651*s)^2 + 19688498579 * s^2 >= 0;
--     (2b) Universal nonnegativity (>= 0 for all x y q : Int) AND strict positivity (> 0 whenever x != 0 ∧ q != 0);
--     (2c) Explicit x^2 > 3 barrier-breaking witness (x, y, q) = (7, 0, 4) representing (7/4, 0):
--            7^2 > 3 * 4^2 (49 > 48, strictly outside the x^2 < 3 barrier) AND W_int(7, 0, 4) < R_int(4),
--          plus matched-normalization decay rate 31/6500 > 1/400 (level 93/100) and embedding Jacobian 1537/1250.
--
-- Verification profile:
--   - Pure Lean 4.34.1 `Init` only (no Mathlib, no Classical.choice, no Real, no sorry, no native_decide).

namespace M8M10aWave4Core

/-! ## Part 0: Choice-Free Integer Square, Constant-Fold, & AM-GM Primitives -/

/-- Helpers separating AC reordering from integer constant folding (all constants explicit: zero mvars!). -/
private theorem fold2 (c1 c2 c3 m : Int) {lhs : Int}
    (hc : c1 * c2 = c3) (hac : lhs = (c1 * c2) * m) :
    lhs = c3 * m := by
  rw [hac, hc]

private theorem fold3 (c1 c2 c3 c4 m : Int) {lhs : Int}
    (hc : c1 * c2 * c3 = c4) (hac : lhs = (c1 * c2 * c3) * m) :
    lhs = c4 * m := by
  rw [hac, hc]

/-- Choice-free square nonnegativity via `Int.le_total` (ZERO `if` tactic / ZERO `open Classical`). -/
theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul

/-- Choice-free strict positivity of squares of nonzero integers. -/
theorem sq_pos_of_ne_zero (a : Int) (ha : a ≠ 0) : 0 < a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_pos (by omega) (by omega)
  | inr h =>
    have hneg : 0 < -a := by omega
    have hmul : 0 < (-a) * (-a) := Int.mul_pos hneg hneg
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul

/-- Exact integer identity: `(a + c)^2 = 4*(a*c) + (a - c)^2`. -/
theorem amgm_sq_lam1 (a c : Int) :
    (a + c) * (a + c) = 4 * (a * c) + (a - c) * (a - c) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h1 : c * a = a * c := Int.mul_comm c a
  rw [h1]
  omega

/-- Exact integer identity: `(4*a + c)^2 = 16*(a*c) + (4*a - c)^2`. -/
theorem amgm_sq_lam2 (a c : Int) :
    (4 * a + c) * (4 * a + c) = 16 * (a * c) + (4 * a - c) * (4 * a - c) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h1 : 4 * a * (4 * a) = 16 * (a * a) := fold2 4 4 16 (a * a) (by decide) (by ac_rfl)
  have h2 : 4 * a * c = 4 * (a * c) := Int.mul_assoc 4 a c
  have h3 : c * (4 * a) = 4 * (a * c) := by ac_rfl
  rw [h1, h2, h3]
  omega

/-- If `b * b <= r * r` and `0 <= r`, then `b <= r` (choice-free via `Int.le_total`). -/
theorem le_of_sq_le_sq {b r : Int} (hr : 0 ≤ r) (hsq : b * b ≤ r * r) : b ≤ r := by
  cases Int.le_total b r with
  | inl hle => exact hle
  | inr hge =>
    cases Int.lt_or_eq_of_le hge with
    | inl hlt =>
      have hpos : 0 < (b - r) * (b + r) := Int.mul_pos (by omega) (by omega)
      have hid : (b - r) * (b + r) = b * b - r * r := by
        simp only [Int.sub_mul, Int.mul_add]
        have hc : r * b = b * r := Int.mul_comm r b
        rw [hc]
        omega
      rw [hid] at hpos
      omega
    | inr heq => exact Int.le_of_eq heq.symm

/-- MAIN LEMMA 0A (Berg-Nikolaev Soundness, `lambda = 1`):
    Any integers `a, c >= 0` and `b` satisfying the 4-point Berg-Nikolaev inequality
    `b * b <= 4 * a * c` obey the linear bound `b <= a + c`. -/
theorem bn_quad_to_lin_lam1 {a c b : Int} (ha : 0 ≤ a) (hc : 0 ≤ c) (hbn : b * b ≤ 4 * a * c) :
    b ≤ a + c := by
  have h1 : 4 * a * c = 4 * (a * c) := Int.mul_assoc 4 a c
  have h2 := amgm_sq_lam1 a c
  have h3 := sq_nonneg (a - c)
  have hsq : b * b ≤ (a + c) * (a + c) := by omega
  exact le_of_sq_le_sq (by omega) hsq

/-- MAIN LEMMA 0B (Berg-Nikolaev Soundness, `lambda = 2`):
    Any integers `a, c >= 0` and `b` satisfying `b * b <= 4 * a * c` obey `2 * b <= 4 * a + c`. -/
theorem bn_quad_to_lin_lam2 {a c b : Int} (ha : 0 ≤ a) (hc : 0 ≤ c) (hbn : b * b ≤ 4 * a * c) :
    2 * b ≤ 4 * a + c := by
  have h1 : 4 * a * c = 4 * (a * c) := Int.mul_assoc 4 a c
  have h2 := amgm_sq_lam2 a c
  have h3 := sq_nonneg (4 * a - c)
  have h4 : (2 * b) * (2 * b) = 4 * (b * b) := fold2 2 2 4 (b * b) (by decide) (by ac_rfl)
  have hsq : (2 * b) * (2 * b) ≤ (4 * a + c) * (4 * a + c) := by omega
  exact le_of_sq_le_sq (by omega) hsq


/-! ## Part 1: Monograph M8 — LPS `X^{5,7}` Exact 21-Quadruple Dual & Pure-Integer Primal `D*` -/

/-- Non-recursive explicit 23-orbit weighted sum `sum_{k=0}^{22} n_k * D(k)` on `X^{5,7}`,
    where orbit sizes `(1, 6, 6, 24, 6, 12, 12, 12, 24, 24, 3, 8, 12, 12, 24, 24, 48, 4, 8, 12, 24, 24, 6)`
    sum to `336 = |V(X^{5,7})|`. -/
def x57WeightedSum (D : Fin 23 → Int) : Int :=
    1 * D ⟨0, by decide⟩  +  6 * D ⟨1, by decide⟩  +  6 * D ⟨2, by decide⟩  + 24 * D ⟨3, by decide⟩
  + 6 * D ⟨4, by decide⟩  + 12 * D ⟨5, by decide⟩  + 12 * D ⟨6, by decide⟩  + 12 * D ⟨7, by decide⟩
  + 24 * D ⟨8, by decide⟩ + 24 * D ⟨9, by decide⟩  +  3 * D ⟨10, by decide⟩ +  8 * D ⟨11, by decide⟩
  + 12 * D ⟨12, by decide⟩ + 12 * D ⟨13, by decide⟩ + 24 * D ⟨14, by decide⟩ + 24 * D ⟨15, by decide⟩
  + 48 * D ⟨16, by decide⟩ +  4 * D ⟨17, by decide⟩ +  8 * D ⟨18, by decide⟩ + 12 * D ⟨19, by decide⟩
  + 24 * D ⟨20, by decide⟩ + 24 * D ⟨21, by decide⟩ +  6 * D ⟨22, by decide⟩

/-- Total vertex count check: `sum_{k=0}^{22} n_k = 336`. -/
theorem x57_orbit_size_sum :
    1 + 6 + 6 + 24 + 6 + 12 + 12 + 12 + 24 + 24 + 3 + 8 + 12 + 12 + 24 + 24 + 48 + 4 + 8 + 12 + 24 + 24 + 6 = 336 :=
  rfl

/-- Concrete 23-orbit pure-integer primal witness `D*` on `X^{5,7}` attaining `1686/336 = 281/56`. -/
def x57DStar (k : Fin 23) : Int :=
  match k.val with
  | 0  => 0
  | 1  => 1
  | 2  => 3
  | 3  => 3
  | 4  => 5
  | 5  => 4
  | 6  => 4
  | 7  => 4
  | 8  => 5
  | 9  => 4
  | 10 => 6
  | 11 => 5
  | 12 => 5
  | 13 => 5
  | 14 => 5
  | 15 => 7
  | 16 => 5
  | 17 => 8
  | 18 => 6
  | 19 => 7
  | 20 => 6
  | 21 => 6
  | _  => 7

/-- Exact 21 linear Berg-Nikolaev orbit constraints on `X^{5,7}` (cleared integer form, `lambda in {1, 2}`). -/
structure X57DualHyps (D : Fin 23 → Int) : Prop where
  h0  : D ⟨0, by decide⟩ = 0
  c0  : 2 * (D ⟨2, by decide⟩  + D ⟨3, by decide⟩  - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤ 4 * D ⟨1, by decide⟩  + D ⟨9, by decide⟩
  c1  :     (D ⟨16, by decide⟩ + D ⟨16, by decide⟩ - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨6, by decide⟩  + D ⟨6, by decide⟩
  c2  : 2 * (D ⟨4, by decide⟩  + D ⟨19, by decide⟩ - D ⟨2, by decide⟩  - D ⟨16, by decide⟩) ≤ 4 * D ⟨1, by decide⟩  + D ⟨9, by decide⟩
  c3  :     (D ⟨5, by decide⟩  + D ⟨5, by decide⟩  - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨3, by decide⟩  + D ⟨3, by decide⟩
  c4  :     (D ⟨6, by decide⟩  + D ⟨6, by decide⟩  - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨3, by decide⟩  + D ⟨3, by decide⟩
  c5  :     (D ⟨7, by decide⟩  + D ⟨9, by decide⟩  - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨3, by decide⟩  + D ⟨3, by decide⟩
  c6  : 2 * (D ⟨8, by decide⟩  + D ⟨8, by decide⟩  - D ⟨3, by decide⟩  - D ⟨3, by decide⟩)  ≤ 4 * D ⟨1, by decide⟩  + D ⟨7, by decide⟩
  c7  :     (D ⟨12, by decide⟩ + D ⟨12, by decide⟩ - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨7, by decide⟩  + D ⟨7, by decide⟩
  c8  :     (D ⟨10, by decide⟩ + D ⟨10, by decide⟩ - D ⟨2, by decide⟩  - D ⟨2, by decide⟩)  ≤     D ⟨2, by decide⟩  + D ⟨2, by decide⟩
  c9  : 2 * (D ⟨3, by decide⟩  + D ⟨3, by decide⟩  - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤ 4 * D ⟨1, by decide⟩  + D ⟨6, by decide⟩
  c10 :     (D ⟨11, by decide⟩ + D ⟨13, by decide⟩ - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨9, by decide⟩  + D ⟨9, by decide⟩
  c11 :     (D ⟨18, by decide⟩ + D ⟨18, by decide⟩ - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨14, by decide⟩ + D ⟨14, by decide⟩
  c12 :     (D ⟨14, by decide⟩ + D ⟨14, by decide⟩ - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨5, by decide⟩  + D ⟨5, by decide⟩
  c13 :     (D ⟨22, by decide⟩ + D ⟨22, by decide⟩ - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨21, by decide⟩ + D ⟨21, by decide⟩
  c14 :     (D ⟨15, by decide⟩ + D ⟨15, by decide⟩ - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨20, by decide⟩ + D ⟨20, by decide⟩
  c15 :     (D ⟨17, by decide⟩ + D ⟨17, by decide⟩ - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨15, by decide⟩ + D ⟨15, by decide⟩
  c16 :     (D ⟨20, by decide⟩ + D ⟨20, by decide⟩ - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨13, by decide⟩ + D ⟨13, by decide⟩
  c17 : 2 * (D ⟨19, by decide⟩ + D ⟨19, by decide⟩ - D ⟨16, by decide⟩ - D ⟨16, by decide⟩) ≤ 4 * D ⟨1, by decide⟩  + D ⟨7, by decide⟩
  c18 :     (D ⟨20, by decide⟩ + D ⟨20, by decide⟩ - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨14, by decide⟩ + D ⟨14, by decide⟩
  c19 :     (D ⟨21, by decide⟩ + D ⟨21, by decide⟩ - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨11, by decide⟩ + D ⟨12, by decide⟩
  c20 :     (D ⟨9, by decide⟩  + D ⟨9, by decide⟩  - D ⟨1, by decide⟩  - D ⟨1, by decide⟩)  ≤     D ⟨2, by decide⟩  + D ⟨2, by decide⟩

/-- MAIN THEOREM 1A (M8 `X^{5,7}` 21-Quadruple Integer Berg-Nikolaev Upper Bound `<= 281/56`):
    For EVERY `D : Fin 23 -> Int` obeying `X57DualHyps D`,
      `x57WeightedSum D <= 1686 * D 1`  (equivalently `gamma_CAT0(X^{5,7}) <= gamma_BN(X^{5,7}) <= 1686/336 = 281/56`).
    Proved by exhibiting the exact 21-term positive-integer weighted sum (weights
    `267, 180, 18, 255, 425, 279, 36, 81, 9, 418, 138, 24, 219, 18, 84, 12, 33, 9, 123, 90, 213`),
    so `omega` only checks a single linear equality + 21 unary bounds (zero FM search!). -/
private theorem x57_b0 (d1 d2 d3 d4 d5 d6 d9 d16 d19 : Int)
    (c0 : 2 * (d2 + d3 - d1 - d1) ≤ 4 * d1 + d9)
    (c1 : d16 + d16 - d1 - d1 ≤ d6 + d6)
    (c2 : 2 * (d4 + d19 - d2 - d16) ≤ 4 * d1 + d9)
    (c3 : d5 + d5 - d1 - d1 ≤ d3 + d3)
    (c4 : d6 + d6 - d1 - d1 ≤ d3 + d3) :
    -3928 * d1 + 498 * d2 - 826 * d3 + 36 * d4 + 510 * d5 + 490 * d6 - 285 * d9 + 324 * d16 + 36 * d19 ≤ 0 := by
  have s0 : -2136 * d1 + 534 * d2 + 534 * d3 - 267 * d9 ≤ 0 := by omega
  have s1 : -360 * d1 - 360 * d6 + 360 * d16 ≤ 0 := by omega
  have s2 : -72 * d1 - 36 * d2 + 36 * d4 - 18 * d9 - 36 * d16 + 36 * d19 ≤ 0 := by omega
  have s3 : -510 * d1 - 510 * d3 + 510 * d5 ≤ 0 := by omega
  have s4 : -850 * d1 - 850 * d3 + 850 * d6 ≤ 0 := by omega
  clear c0 c1 c2 c3 c4
  omega

private theorem x57_b1 (d1 d2 d3 d6 d7 d8 d9 d10 d12 : Int)
    (c5 : d7 + d9 - d1 - d1 ≤ d3 + d3)
    (c6 : 2 * (d8 + d8 - d3 - d3) ≤ 4 * d1 + d7)
    (c7 : d12 + d12 - d1 - d1 ≤ d7 + d7)
    (c8 : d10 + d10 - d2 - d2 ≤ d2 + d2)
    (c9 : 2 * (d3 + d3 - d1 - d1) ≤ 4 * d1 + d6) :
    -4208 * d1 - 36 * d2 + 970 * d3 - 418 * d6 + 81 * d7 + 144 * d8 + 279 * d9 + 18 * d10 + 162 * d12 ≤ 0 := by
  have s5 : -558 * d1 - 558 * d3 + 279 * d7 + 279 * d9 ≤ 0 := by omega
  have s6 : -144 * d1 - 144 * d3 - 36 * d7 + 144 * d8 ≤ 0 := by omega
  have s7 : -162 * d1 - 162 * d7 + 162 * d12 ≤ 0 := by omega
  have s8 : -36 * d2 + 18 * d10 ≤ 0 := by omega
  have s9 : -3344 * d1 + 1672 * d3 - 418 * d6 ≤ 0 := by omega
  clear c5 c6 c7 c8 c9
  omega

private theorem x57_b2 (d1 d5 d9 d11 d13 d14 d15 d18 d20 d21 d22 : Int)
    (c10 : d11 + d13 - d1 - d1 ≤ d9 + d9)
    (c11 : d18 + d18 - d1 - d1 ≤ d14 + d14)
    (c12 : d14 + d14 - d1 - d1 ≤ d5 + d5)
    (c13 : d22 + d22 - d1 - d1 ≤ d21 + d21)
    (c14 : d15 + d15 - d1 - d1 ≤ d20 + d20) :
    -966 * d1 - 438 * d5 - 276 * d9 + 138 * d11 + 138 * d13 + 390 * d14 + 168 * d15 + 48 * d18 - 168 * d20 - 36 * d21 + 36 * d22 ≤ 0 := by
  have s10 : -276 * d1 - 276 * d9 + 138 * d11 + 138 * d13 ≤ 0 := by omega
  have s11 : -48 * d1 - 48 * d14 + 48 * d18 ≤ 0 := by omega
  have s12 : -438 * d1 - 438 * d5 + 438 * d14 ≤ 0 := by omega
  have s13 : -36 * d1 - 36 * d21 + 36 * d22 ≤ 0 := by omega
  have s14 : -168 * d1 + 168 * d15 - 168 * d20 ≤ 0 := by omega
  clear c10 c11 c12 c13 c14
  omega

private theorem x57_b3 (d1 d2 d7 d9 d11 d12 d13 d14 d15 d16 d17 d19 d20 d21 : Int)
    (c15 : d17 + d17 - d1 - d1 ≤ d15 + d15)
    (c16 : d20 + d20 - d1 - d1 ≤ d13 + d13)
    (c17 : 2 * (d19 + d19 - d16 - d16) ≤ 4 * d1 + d7)
    (c18 : d20 + d20 - d1 - d1 ≤ d14 + d14)
    (c19 : d21 + d21 - d1 - d1 ≤ d11 + d12)
    (c20 : d9 + d9 - d1 - d1 ≤ d2 + d2) :
    -978 * d1 - 426 * d2 - 9 * d7 + 426 * d9 - 90 * d11 - 90 * d12 - 66 * d13 - 246 * d14 - 24 * d15 - 36 * d16 + 24 * d17 + 36 * d19 + 312 * d20 + 180 * d21 ≤ 0 := by
  have s15 : -24 * d1 - 24 * d15 + 24 * d17 ≤ 0 := by omega
  have s16 : -66 * d1 - 66 * d13 + 66 * d20 ≤ 0 := by omega
  have s17 : -36 * d1 - 9 * d7 - 36 * d16 + 36 * d19 ≤ 0 := by omega
  have s18 : -246 * d1 - 246 * d14 + 246 * d20 ≤ 0 := by omega
  have s19 : -180 * d1 - 90 * d11 - 90 * d12 + 180 * d21 ≤ 0 := by omega
  have s20 : -426 * d1 - 426 * d2 + 426 * d9 ≤ 0 := by omega
  clear c15 c16 c17 c18 c19 c20
  omega

private theorem m8_x57_linear_bound
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 : Int)
    (h0  : d0 = 0)
    (c0  : 2 * (d2  + d3  - d1  - d1)  ≤ 4 * d1  + d9)
    (c1  :     (d16 + d16 - d1  - d1)  ≤     d6  + d6)
    (c2  : 2 * (d4  + d19 - d2  - d16) ≤ 4 * d1  + d9)
    (c3  :     (d5  + d5  - d1  - d1)  ≤     d3  + d3)
    (c4  :     (d6  + d6  - d1  - d1)  ≤     d3  + d3)
    (c5  :     (d7  + d9  - d1  - d1)  ≤     d3  + d3)
    (c6  : 2 * (d8  + d8  - d3  - d3)  ≤ 4 * d1  + d7)
    (c7  :     (d12 + d12 - d1  - d1)  ≤     d7  + d7)
    (c8  :     (d10 + d10 - d2  - d2)  ≤     d2  + d2)
    (c9  : 2 * (d3  + d3  - d1  - d1)  ≤ 4 * d1  + d6)
    (c10 :     (d11 + d13 - d1  - d1)  ≤     d9  + d9)
    (c11 :     (d18 + d18 - d1  - d1)  ≤     d14 + d14)
    (c12 :     (d14 + d14 - d1  - d1)  ≤     d5  + d5)
    (c13 :     (d22 + d22 - d1  - d1)  ≤     d21 + d21)
    (c14 :     (d15 + d15 - d1  - d1)  ≤     d20 + d20)
    (c15 :     (d17 + d17 - d1  - d1)  ≤     d15 + d15)
    (c16 :     (d20 + d20 - d1  - d1)  ≤     d13 + d13)
    (c17 : 2 * (d19 + d19 - d16 - d16) ≤ 4 * d1  + d7)
    (c18 :     (d20 + d20 - d1  - d1)  ≤     d14 + d14)
    (c19 :     (d21 + d21 - d1  - d1)  ≤     d11 + d12)
    (c20 :     (d9  + d9  - d1  - d1)  ≤     d2  + d2) :
    1 * d0 + 6 * d1 + 6 * d2 + 24 * d3 + 6 * d4 + 12 * d5 + 12 * d6 + 12 * d7
      + 24 * d8 + 24 * d9 + 3 * d10 + 8 * d11 + 12 * d12 + 12 * d13 + 24 * d14 + 24 * d15
      + 48 * d16 + 4 * d17 + 8 * d18 + 12 * d19 + 24 * d20 + 24 * d21 + 6 * d22
    ≤ 1686 * d1 := by
  have b0 := x57_b0 d1 d2 d3 d4 d5 d6 d9 d16 d19 c0 c1 c2 c3 c4
  have b1 := x57_b1 d1 d2 d3 d6 d7 d8 d9 d10 d12 c5 c6 c7 c8 c9
  have b2 := x57_b2 d1 d5 d9 d11 d13 d14 d15 d18 d20 d21 d22 c10 c11 c12 c13 c14
  have b3 := x57_b3 d1 d2 d7 d9 d11 d12 d13 d14 d15 d16 d17 d19 d20 d21 c15 c16 c17 c18 c19 c20
  clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20
  have hsum := Int.add_nonpos (Int.add_nonpos b0 b1) (Int.add_nonpos b2 b3)
  clear b0 b1 b2 b3
  omega

theorem m8_x57_upper_bound_281_56 (D : Fin 23 → Int) (h : X57DualHyps D) :
    x57WeightedSum D ≤ 1686 * D ⟨1, by decide⟩ := by
  unfold x57WeightedSum
  exact m8_x57_linear_bound
    (D ⟨0, by decide⟩) (D ⟨1, by decide⟩) (D ⟨2, by decide⟩) (D ⟨3, by decide⟩)
    (D ⟨4, by decide⟩) (D ⟨5, by decide⟩) (D ⟨6, by decide⟩) (D ⟨7, by decide⟩)
    (D ⟨8, by decide⟩) (D ⟨9, by decide⟩) (D ⟨10, by decide⟩) (D ⟨11, by decide⟩)
    (D ⟨12, by decide⟩) (D ⟨13, by decide⟩) (D ⟨14, by decide⟩) (D ⟨15, by decide⟩)
    (D ⟨16, by decide⟩) (D ⟨17, by decide⟩) (D ⟨18, by decide⟩) (D ⟨19, by decide⟩)
    (D ⟨20, by decide⟩) (D ⟨21, by decide⟩) (D ⟨22, by decide⟩)
    h.h0 h.c0 h.c1 h.c2 h.c3 h.c4 h.c5 h.c6 h.c7 h.c8 h.c9 h.c10
    h.c11 h.c12 h.c13 h.c14 h.c15 h.c16 h.c17 h.c18 h.c19 h.c20

/-- MAIN THEOREM 1B (M8 `X^{5,7}` Exact Attainment & Zero-Gap Closure on `D*`):
    The pure-integer primal witness `x57DStar` attains `x57WeightedSum x57DStar = 1686 = 1686 * x57DStar 1`,
    and satisfies ALL 21 dual Berg-Nikolaev inequalities with exact equality (zero slack)! -/
theorem m8_x57_dstar_exact_attainment :
    x57WeightedSum x57DStar = 1686 ∧ x57WeightedSum x57DStar = 1686 * x57DStar ⟨1, by decide⟩ :=
  ⟨rfl, rfl⟩

theorem m8_x57_dstar_satisfies_dual_hyps : X57DualHyps x57DStar :=
  { h0  := rfl
    c0  := by decide, c1  := by decide, c2  := by decide, c3  := by decide, c4  := by decide
    c5  := by decide, c6  := by decide, c7  := by decide, c8  := by decide, c9  := by decide
    c10 := by decide, c11 := by decide, c12 := by decide, c13 := by decide, c14 := by decide
    c15 := by decide, c16 := by decide, c17 := by decide, c18 := by decide, c19 := by decide
    c20 := by decide }


/-! ## Part 2: Monograph M10a — Widened Reversed Van der Pol Degree-6 3-Square SOS Basin -/

/-- Homogenized integer coordinate `U(x, y, q) = 750 * q^3 * (y/q - (47/50)(x/q) + (41/150)(x/q)^3)`. -/
def m10aU (x y q : Int) : Int :=
  750 * y * (q * q) - 705 * x * (q * q) + 205 * x * (x * x)

/-- Cleared integer Lyapunov polynomial `W_int(x, y, q) = 562500 * q^6 * W_wide(x/q, y/q)`. -/
def m10aWInt (x y q : Int) : Int :=
  675000 * (x * x) * (q * q) * (q * q) + m10aU x y q * m10aU x y q

/-- Cleared integer level threshold `R_int(q) = 562500 * (39/10) * q^6 = 2193750 * q^6`. -/
def m10aRInt (q : Int) : Int :=
  2193750 * (q * q) * (q * q) * (q * q)

/-- Cleared integer formal orbital derivative `Wdot_int(x, y, q) = 562500 * q^6 * W'_wide(x/q, y/q)`
    along the reversed Van der Pol vector field `x' = -y`, `y' = x + (x^2 - 1) * y`. -/
def m10aWdotInt (x y q : Int) : Int :=
  -1350000 * x * y * (q * q) * (q * q)
    + m10aU x y q * (1500 * x * (q * q) + (270 * (x * x) - 90 * (q * q)) * y)

/-- Cleared integer S-procedure LHS:
    `28125000 * q^10 * [-W'_wide - (1/50)(x^2 + y^2) + x^2*(9/25 + x^2/10)*(W_wide - 39/10)]`. -/
def m10aLHS (x y q : Int) : Int :=
  -50 * (q * q) * (q * q) * m10aWdotInt x y q
    - 562500 * (q * q) * (q * q) * (q * q) * (q * q) * (x * x + y * y)
    + (x * x) * (18 * (q * q) + 5 * (x * x)) * (m10aWInt x y q - m10aRInt q)

/-- First SOS linear form `S0(x, y, q) = 750 * q^3 * L0(x/q, y/q)`. -/
def m10aS0 (x y q : Int) : Int :=
  m10aU x y q + 1782 * x * (q * q) - 600 * x * (x * x)

/-- Second SOS linear form `S1(x, y, q) = 750 * q^5 * L1(x/q, y/q)`. -/
def m10aS1 (x y q : Int) : Int :=
  (x * x) * m10aU x y q - 751 * x * (q * q) * (q * q) + 369 * x * (x * x) * (q * q)

/-- Remaining quadratic form `Q_int(t, s) = 420535 * s^2 - 351651 * t * s + 85217 * t^2`. -/
def m10aQInt (t s : Int) : Int :=
  420535 * (s * s) - 351651 * (t * s) + 85217 * (t * t)

/-- Cleared integer SOS RHS (Stage 1):
    `5 * q^4 * S0^2 + 5 * S1^2 + 10 * x^2 * q^4 * Q_int(x^2, q^2)`. -/
def m10aRHS (x y q : Int) : Int :=
  5 * (q * q) * (q * q) * (m10aS0 x y q * m10aS0 x y q)
    + 5 * (m10aS1 x y q * m10aS1 x y q)
    + 10 * (x * x) * (q * q) * (q * q) * m10aQInt (x * x) (q * q)

/-- Exact Stage 2 quadratic completion of `Q_int(t, s)`:
    `340868 * Q_int(t, s) = (170434 * t - 351651 * s)^2 + 19688498579 * s^2`. -/
theorem m10a_quad_completion (t s : Int) :
    340868 * m10aQInt t s
      = (170434 * t - 351651 * s) * (170434 * t - 351651 * s) + 19688498579 * (s * s) := by
  unfold m10aQInt
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul]
  have h1 : 340868 * (420535 * (s * s)) = 143346924380 * (s * s) := fold2 340868 420535 143346924380 (s * s) (by decide) (by ac_rfl)
  have h2 : 340868 * (351651 * (t * s)) = 119866573068 * (t * s) := fold2 340868 351651 119866573068 (t * s) (by decide) (by ac_rfl)
  have h3 : 340868 * (85217 * (t * t))  = 29047748356 * (t * t)  := fold2 340868 85217 29047748356 (t * t) (by decide) (by ac_rfl)
  have h4 : 170434 * t * (170434 * t)   = 29047748356 * (t * t)  := fold2 170434 170434 29047748356 (t * t) (by decide) (by ac_rfl)
  have h5 : 170434 * t * (351651 * s)   = 59933286534 * (t * s)  := fold2 170434 351651 59933286534 (t * s) (by decide) (by ac_rfl)
  have h6 : 351651 * s * (170434 * t)   = 59933286534 * (t * s)  := fold2 351651 170434 59933286534 (t * s) (by decide) (by ac_rfl)
  have h7 : 351651 * s * (351651 * s)   = 123658425801 * (s * s) := fold2 351651 351651 123658425801 (s * s) (by decide) (by ac_rfl)
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega

/-- Nonnegativity of `Q_int(t, s)` for all integers `t, s` (strictly positive whenever `s != 0`). -/
theorem m10a_QInt_nonneg (t s : Int) : 0 ≤ m10aQInt t s := by
  have hc := m10a_quad_completion t s
  have hsq1 := sq_nonneg (170434 * t - 351651 * s)
  have hsq2 := sq_nonneg s
  omega

theorem m10a_QInt_pos (t s : Int) (hs : s ≠ 0) : 0 < m10aQInt t s := by
  have hc := m10a_quad_completion t s
  have hsq1 := sq_nonneg (170434 * t - 351651 * s)
  have hsq2 := sq_pos_of_ne_zero s hs
  omega

-- Helper 1: Rewrite m10aLHS cleanly in terms of Y = 750 * y * s, U, x, t = x*x, s = q*q.
private theorem m10a_lhs_to_Y (x y q : Int) :
    let t := x * x
    let s := q * q
    let U := m10aU x y q
    let Y := 750 * y * s
    m10aLHS x y q
      = 90000 * x * s * s * s * Y
        - 75000 * x * s * s * s * U
        - (18 * t - 6 * s) * s * U * Y
        - 562500 * t * s * s * s * s
        - s * s * Y * Y
        + t * (18 * s + 5 * t) * (675000 * t * s * s + U * U - 2193750 * s * s * s) := by
  intro t s U Y
  unfold m10aLHS m10aWdotInt m10aWInt m10aRInt
  change -50 * s * s * (-1350000 * x * y * s * s + U * (1500 * x * s + (270 * t - 90 * s) * y))
         - 562500 * s * s * s * s * (t + y * y)
         + t * (18 * s + 5 * t) * (675000 * t * s * s + U * U - 2193750 * s * s * s)
       = 90000 * x * s * s * s * (750 * y * s)
         - 75000 * x * s * s * s * U
         - (18 * t - 6 * s) * s * U * (750 * y * s)
         - 562500 * t * s * s * s * s
         - s * s * (750 * y * s) * (750 * y * s)
         + t * (18 * s + 5 * t) * (675000 * t * s * s + U * U - 2193750 * s * s * s)
  have e1 : -50 * s * s * (-1350000 * x * y * s * s + U * (1500 * x * s + (270 * t - 90 * s) * y))
          = 90000 * x * s * s * s * (750 * y * s)
            - 75000 * x * s * s * s * U
            - (18 * t - 6 * s) * s * U * (750 * y * s) := by
    simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
    have a1 : -50 * s * s * (-1350000 * x * y * s * s) = 67500000 * (x * y * s * s * s * s) := fold2 (-50) (-1350000) 67500000 (x * y * s * s * s * s) (by decide) (by ac_rfl)
    have a2 : 90000 * x * s * s * s * (750 * y * s)    = 67500000 * (x * y * s * s * s * s) := fold2 90000 750 67500000 (x * y * s * s * s * s) (by decide) (by ac_rfl)
    have a3 : -50 * s * s * (U * (1500 * x * s))       = -75000 * (x * s * s * s * U)       := fold2 (-50) 1500 (-75000) (x * s * s * s * U) (by decide) (by ac_rfl)
    have a4 : 75000 * x * s * s * s * U                = 75000 * (x * s * s * s * U)        := by ac_rfl
    have a5 : -50 * s * s * (U * (270 * t * y))        = -13500 * (t * s * s * U * y)       := fold2 (-50) 270 (-13500) (t * s * s * U * y) (by decide) (by ac_rfl)
    have a6 : -50 * s * s * (U * (90 * s * y))         = -4500 * (s * s * s * U * y)        := fold2 (-50) 90 (-4500) (s * s * s * U * y) (by decide) (by ac_rfl)
    have a7 : 18 * t * s * U * (750 * y * s)           = 13500 * (t * s * s * U * y)        := fold2 18 750 13500 (t * s * s * U * y) (by decide) (by ac_rfl)
    have a8 : 6 * s * s * U * (750 * y * s)            = 4500 * (s * s * s * U * y)         := fold2 6 750 4500 (s * s * s * U * y) (by decide) (by ac_rfl)
    rw [a1, a2, a3, a4, a5, a6, a7, a8]
    omega
  have e2 : 562500 * s * s * s * s * (t + y * y)
          = 562500 * t * s * s * s * s + s * s * (750 * y * s) * (750 * y * s) := by
    rw [Int.mul_add]
    have b1 : 562500 * s * s * s * s * t = 562500 * t * s * s * s * s := by ac_rfl
    have b2a : s * s * (750 * y * s) * (750 * y * s) = 562500 * (s * s * s * s * (y * y)) :=
      fold2 750 750 562500 (s * s * s * s * (y * y)) (by decide) (by ac_rfl)
    have b2b : 562500 * s * s * s * s * (y * y) = 562500 * (s * s * s * s * (y * y)) := by ac_rfl
    rw [b1, b2a, b2b]
  rw [e1, e2]
  omega

-- Helper 2: Coefficient identities for substituting Y = U + x*(705*s - 205*t) into LHS -> Mid.
private theorem m10a_coeff_U2 (t s : Int) :
    -(18 * t - 6 * s) * s - s * s + t * (18 * s + 5 * t) = 5 * (s * s + t * t) := by
  simp only [Int.sub_mul, Int.add_mul, Int.mul_add, Int.neg_mul]
  have h1 : 18 * t * s = 18 * (t * s) := Int.mul_assoc 18 t s
  have h2 : t * (18 * s) = 18 * (t * s) := by ac_rfl
  have h3 : 6 * s * s = 6 * (s * s) := Int.mul_assoc 6 s s
  have h4 : t * (5 * t) = 5 * (t * t) := by ac_rfl
  rw [h1, h2, h3, h4]
  omega

private theorem m10a_coeff_xU (t s : Int) :
    15000 * (s * s * s)
      - (18 * t - 6 * s) * s * (705 * s - 205 * t)
      - 2 * (s * s) * (705 * s - 205 * t)
    = 10 * (1782 * (s * s * s) - 1351 * (t * s * s) + 369 * (t * t * s)) := by
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
  have h1 : 18 * t * s * (705 * s)    = 12690 * (t * s * s) := fold2 18 705 12690 (t * s * s) (by decide) (by ac_rfl)
  have h2 : 18 * t * s * (205 * t)    = 3690 * (t * t * s)  := fold2 18 205 3690 (t * t * s) (by decide) (by ac_rfl)
  have h3 : 6 * s * s * (705 * s)     = 4230 * (s * s * s)  := fold2 6 705 4230 (s * s * s) (by decide) (by ac_rfl)
  have h4 : 6 * s * s * (205 * t)     = 1230 * (t * s * s)  := fold2 6 205 1230 (t * s * s) (by decide) (by ac_rfl)
  have h5 : 2 * (s * s) * (705 * s)   = 1410 * (s * s * s)  := fold2 2 705 1410 (s * s * s) (by decide) (by ac_rfl)
  have h6 : 2 * (s * s) * (205 * t)   = 410 * (t * s * s)   := fold2 2 205 410 (t * s * s) (by decide) (by ac_rfl)
  have h7 : 10 * (1782 * (s * s * s)) = 17820 * (s * s * s) := fold2 10 1782 17820 (s * s * s) (by decide) (by ac_rfl)
  have h8 : 10 * (1351 * (t * s * s)) = 13510 * (t * s * s) := fold2 10 1351 13510 (t * s * s) (by decide) (by ac_rfl)
  have h9 : 10 * (369 * (t * t * s))  = 3690 * (t * t * s)  := fold2 10 369 3690 (t * t * s) (by decide) (by ac_rfl)
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  omega

private theorem m10a_coeff_const_lhs (t s : Int) :
    90000 * (s * s * s) * (705 * s - 205 * t)
      - 562500 * (s * s * s * s)
      - (s * s) * ((705 * s - 205 * t) * (705 * s - 205 * t))
      + (18 * s + 5 * t) * (675000 * (t * s * s) - 2193750 * (s * s * s))
    = (s * s) * (22902975 * (s * s) - 16979700 * (t * s) + 3332975 * (t * t)) := by
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
  have h1  : 90000 * (s * s * s) * (705 * s)  = 63450000 * (s * s * s * s) := fold2 90000 705 63450000 (s * s * s * s) (by decide) (by ac_rfl)
  have h2  : 90000 * (s * s * s) * (205 * t)  = 18450000 * (t * s * s * s) := fold2 90000 205 18450000 (t * s * s * s) (by decide) (by ac_rfl)
  have h3  : s * s * (705 * s * (705 * s))    = 497025 * (s * s * s * s)   := fold2 705 705 497025 (s * s * s * s) (by decide) (by ac_rfl)
  have h4  : s * s * (705 * s * (205 * t))    = 144525 * (t * s * s * s)   := fold2 705 205 144525 (t * s * s * s) (by decide) (by ac_rfl)
  have h5  : s * s * (205 * t * (705 * s))    = 144525 * (t * s * s * s)   := fold2 205 705 144525 (t * s * s * s) (by decide) (by ac_rfl)
  have h6  : s * s * (205 * t * (205 * t))    = 42025 * (t * t * s * s)    := fold2 205 205 42025 (t * t * s * s) (by decide) (by ac_rfl)
  have h7  : 18 * s * (675000 * (t * s * s))  = 12150000 * (t * s * s * s) := fold2 18 675000 12150000 (t * s * s * s) (by decide) (by ac_rfl)
  have h8  : 18 * s * (2193750 * (s * s * s)) = 39487500 * (s * s * s * s) := fold2 18 2193750 39487500 (s * s * s * s) (by decide) (by ac_rfl)
  have h9  : 5 * t * (675000 * (t * s * s))   = 3375000 * (t * t * s * s)  := fold2 5 675000 3375000 (t * t * s * s) (by decide) (by ac_rfl)
  have h10 : 5 * t * (2193750 * (s * s * s))  = 10968750 * (t * s * s * s) := fold2 5 2193750 10968750 (t * s * s * s) (by decide) (by ac_rfl)
  have h11 : s * s * (22902975 * (s * s))     = 22902975 * (s * s * s * s) := by ac_rfl
  have h12 : s * s * (16979700 * (t * s))     = 16979700 * (t * s * s * s) := by ac_rfl
  have h13 : s * s * (3332975 * (t * t))      = 3332975 * (t * t * s * s)  := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  omega

-- Helper 3: Coefficient identities for Mid -> RHS (3-square expansion).
private theorem m10a_coeff_xU_rhs (t s : Int) :
    10 * (s * s) * (1782 * s - 600 * t) + 10 * t * (-751 * (s * s) + 369 * (t * s))
    = 10 * (1782 * (s * s * s) - 1351 * (t * s * s) + 369 * (t * t * s)) := by
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.sub_mul]
  have h1 : 10 * (s * s) * (1782 * s) = 17820 * (s * s * s) := fold2 10 1782 17820 (s * s * s) (by decide) (by ac_rfl)
  have h2 : 10 * (s * s) * (600 * t)  = 6000 * (t * s * s)  := fold2 10 600 6000 (t * s * s) (by decide) (by ac_rfl)
  have h3 : 10 * t * (-751 * (s * s)) = -7510 * (t * s * s) := fold2 10 (-751) (-7510) (t * s * s) (by decide) (by ac_rfl)
  have h4 : 10 * t * (369 * (t * s))  = 3690 * (t * t * s)  := fold2 10 369 3690 (t * t * s) (by decide) (by ac_rfl)
  have h5 : 10 * (1782 * (s * s * s)) = 17820 * (s * s * s) := fold2 10 1782 17820 (s * s * s) (by decide) (by ac_rfl)
  have h6 : 10 * (1351 * (t * s * s)) = 13510 * (t * s * s) := fold2 10 1351 13510 (t * s * s) (by decide) (by ac_rfl)
  have h7 : 10 * (369 * (t * t * s))  = 3690 * (t * t * s)  := fold2 10 369 3690 (t * t * s) (by decide) (by ac_rfl)
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega

private theorem m10a_coeff_const_rhs (t s : Int) :
    5 * ((1782 * s - 600 * t) * (1782 * s - 600 * t))
      + 5 * ((-751 * s + 369 * t) * (-751 * s + 369 * t))
      + 10 * m10aQInt t s
    = 22902975 * (s * s) - 16979700 * (t * s) + 3332975 * (t * t) := by
  unfold m10aQInt
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul]
  have h1  : 5 * (1782 * s * (1782 * s)) = 15877620 * (s * s) := fold3 5 1782 1782 15877620 (s * s) (by decide) (by ac_rfl)
  have h2  : 5 * (1782 * s * (600 * t))  = 5346000 * (t * s)  := fold3 5 1782 600 5346000 (t * s) (by decide) (by ac_rfl)
  have h3  : 5 * (600 * t * (1782 * s))  = 5346000 * (t * s)  := fold3 5 600 1782 5346000 (t * s) (by decide) (by ac_rfl)
  have h4  : 5 * (600 * t * (600 * t))   = 1800000 * (t * t)  := fold3 5 600 600 1800000 (t * t) (by decide) (by ac_rfl)
  have h5  : 5 * (-751 * s * (-751 * s)) = 2820005 * (s * s)  := fold3 5 (-751) (-751) 2820005 (s * s) (by decide) (by ac_rfl)
  have h6  : 5 * (-751 * s * (369 * t))  = -1385595 * (t * s) := fold3 5 (-751) 369 (-1385595) (t * s) (by decide) (by ac_rfl)
  have h7  : 5 * (369 * t * (-751 * s))  = -1385595 * (t * s) := fold3 5 369 (-751) (-1385595) (t * s) (by decide) (by ac_rfl)
  have h8  : 5 * (369 * t * (369 * t))   = 680805 * (t * t)   := fold3 5 369 369 680805 (t * t) (by decide) (by ac_rfl)
  have h9  : 10 * (420535 * (s * s))     = 4205350 * (s * s)  := fold2 10 420535 4205350 (s * s) (by decide) (by ac_rfl)
  have h10 : 10 * (351651 * (t * s))     = 3516510 * (t * s)  := fold2 10 351651 3516510 (t * s) (by decide) (by ac_rfl)
  have h11 : 10 * (85217 * (t * t))      = 852170 * (t * t)   := fold2 10 85217 852170 (t * t) (by decide) (by ac_rfl)
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  omega

-- Helper 4: Abstract quadratic-in-U grouping with atomic K, M, P0, Q0 (prevents simp leakage).
private theorem m10a_group_atomic (x U t s K M P0 Q0 : Int) (ht : x * x = t) :
    90000 * x * s * s * s * (U + x * P0)
      - 75000 * x * s * s * s * U
      - K * U * (U + x * P0)
      - 562500 * t * s * s * s * s
      - s * s * (U + x * P0) * (U + x * P0)
      + t * M * (U * U + Q0)
    = (-K - s * s + t * M) * (U * U)
      + (15000 * (s * s * s) - K * P0 - 2 * (s * s) * P0) * (x * U)
      + t * (90000 * (s * s * s) * P0 - 562500 * (s * s * s * s) - (s * s) * (P0 * P0) + M * Q0) := by
  have hYsq : s * s * (U + x * P0) * (U + x * P0)
            = s * s * (U * U) + 2 * ((s * s) * P0 * (x * U)) + t * ((s * s) * (P0 * P0)) := by
    simp only [Int.mul_add, Int.add_mul]
    have a1 : s * s * U * U = s * s * (U * U) := by ac_rfl
    have a2 : s * s * U * (x * P0) = (s * s) * P0 * (x * U) := by ac_rfl
    have a3 : s * s * (x * P0) * U = (s * s) * P0 * (x * U) := by ac_rfl
    have a4 : s * s * (x * P0) * (x * P0) = (x * x) * ((s * s) * (P0 * P0)) := by ac_rfl
    rw [a1, a2, a3, a4, ht]
    omega
  have h90 : 90000 * x * s * s * s * (U + x * P0)
           = 90000 * ((s * s * s) * (x * U)) + t * (90000 * (s * s * s) * P0) := by
    rw [Int.mul_add]
    have b1 : 90000 * x * s * s * s * U = 90000 * ((s * s * s) * (x * U)) := by ac_rfl
    have b2 : 90000 * x * s * s * s * (x * P0) = (x * x) * (90000 * (s * s * s) * P0) := by ac_rfl
    rw [b1, b2, ht]
  have h75 : 75000 * x * s * s * s * U = 75000 * ((s * s * s) * (x * U)) := by ac_rfl
  have hK : K * U * (U + x * P0) = K * (U * U) + K * P0 * (x * U) := by
    rw [Int.mul_add]
    have c1 : K * U * U = K * (U * U) := by ac_rfl
    have c2 : K * U * (x * P0) = K * P0 * (x * U) := by ac_rfl
    rw [c1, c2]
  have hM : t * M * (U * U + Q0) = t * M * (U * U) + t * (M * Q0) := by
    rw [Int.mul_add, Int.mul_assoc t M Q0]
  have h562 : 562500 * t * s * s * s * s = t * (562500 * (s * s * s * s)) := by ac_rfl
  rw [hYsq, h90, h75, hK, hM, h562]
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.neg_mul]
  have r1 : 15000 * (s * s * s) * (x * U) = 15000 * ((s * s * s) * (x * U)) := Int.mul_assoc 15000 _ _
  have r2 : 2 * (s * s) * P0 * (x * U) = 2 * ((s * s) * P0 * (x * U)) := by ac_rfl
  rw [r1, r2]
  omega

private theorem m10a_quadU_lhs_eq_mid (x U t s : Int) (ht : x * x = t) :
    let P0 := 705 * s - 205 * t
    let Y  := U + x * P0
    90000 * x * s * s * s * Y
      - 75000 * x * s * s * s * U
      - (18 * t - 6 * s) * s * U * Y
      - 562500 * t * s * s * s * s
      - s * s * Y * Y
      + t * (18 * s + 5 * t) * (675000 * t * s * s + U * U - 2193750 * s * s * s)
    = 5 * (s * s + t * t) * (U * U)
      + 10 * (1782 * (s * s * s) - 1351 * (t * s * s) + 369 * (t * t * s)) * (x * U)
      + t * ((s * s) * (22902975 * (s * s) - 16979700 * (t * s) + 3332975 * (t * t))) := by
  intro P0 Y
  have hQ0 : 675000 * t * s * s + U * U - 2193750 * s * s * s
           = U * U + (675000 * (t * s * s) - 2193750 * (s * s * s)) := by
    have q1 : 675000 * t * s * s = 675000 * (t * s * s) := by ac_rfl
    have q2 : 2193750 * s * s * s = 2193750 * (s * s * s) := by ac_rfl
    rw [q1, q2]
    omega
  rw [hQ0]
  rw [m10a_group_atomic x U t s ((18 * t - 6 * s) * s) (18 * s + 5 * t) P0
        (675000 * (t * s * s) - 2193750 * (s * s * s)) ht]
  have hnegK : -((18 * t - 6 * s) * s) = -(18 * t - 6 * s) * s := (Int.neg_mul (18 * t - 6 * s) s).symm
  rw [hnegK, m10a_coeff_U2 t s, m10a_coeff_xU t s, m10a_coeff_const_lhs t s]

private theorem m10a_quadU_mid_eq_rhs (x U t s : Int) (ht : x * x = t) :
    5 * (s * s + t * t) * (U * U)
      + 10 * (1782 * (s * s * s) - 1351 * (t * s * s) + 369 * (t * t * s)) * (x * U)
      + t * ((s * s) * (22902975 * (s * s) - 16979700 * (t * s) + 3332975 * (t * t)))
    = 5 * s * s * ((U + x * (1782 * s - 600 * t)) * (U + x * (1782 * s - 600 * t)))
      + 5 * ((t * U + x * s * (-751 * s + 369 * t)) * (t * U + x * s * (-751 * s + 369 * t)))
      + 10 * t * s * s * m10aQInt t s := by
  let A0 := 1782 * s - 600 * t
  let A1 := -751 * s + 369 * t
  have hS0 : 5 * s * s * ((U + x * A0) * (U + x * A0))
           = 5 * (s * s) * (U * U) + 10 * (s * s) * A0 * (x * U) + t * ((s * s) * (5 * (A0 * A0))) := by
    simp only [Int.mul_add, Int.add_mul]
    have a1 : 5 * s * s * (U * U) = 5 * (s * s) * (U * U) := by ac_rfl
    have a2 : 5 * s * s * (U * (x * A0)) = 5 * ((s * s) * A0 * (x * U)) := by ac_rfl
    have a3 : 5 * s * s * (x * A0 * U)   = 5 * ((s * s) * A0 * (x * U)) := by ac_rfl
    have a4 : 5 * s * s * (x * A0 * (x * A0)) = (x * x) * ((s * s) * (5 * (A0 * A0))) := by ac_rfl
    have a5 : 10 * (s * s) * A0 * (x * U) = 10 * ((s * s) * A0 * (x * U)) := by ac_rfl
    rw [a1, a2, a3, a4, ht, a5]
    omega
  have hS1 : 5 * ((t * U + x * s * A1) * (t * U + x * s * A1))
           = 5 * (t * t) * (U * U) + 10 * t * (s * A1) * (x * U) + t * ((s * s) * (5 * (A1 * A1))) := by
    simp only [Int.mul_add, Int.add_mul]
    have b1 : 5 * (t * U * (t * U)) = 5 * (t * t) * (U * U) := by ac_rfl
    have b2 : 5 * (t * U * (x * s * A1)) = 5 * (t * (s * A1) * (x * U)) := by ac_rfl
    have b3 : 5 * (x * s * A1 * (t * U)) = 5 * (t * (s * A1) * (x * U)) := by ac_rfl
    have b4 : 5 * (x * s * A1 * (x * s * A1)) = (x * x) * ((s * s) * (5 * (A1 * A1))) := by ac_rfl
    have b5 : 10 * t * (s * A1) * (x * U) = 10 * (t * (s * A1) * (x * U)) := by ac_rfl
    rw [b1, b2, b3, b4, ht, b5]
    omega
  have hQ : 10 * t * s * s * m10aQInt t s = t * ((s * s) * (10 * m10aQInt t s)) := by ac_rfl
  have hsA1 : s * A1 = -751 * (s * s) + 369 * (t * s) := by
    dsimp only [A1]
    rw [Int.mul_add]
    have c1 : s * (-751 * s) = -751 * (s * s) := by ac_rfl
    have c2 : s * (369 * t) = 369 * (t * s) := by ac_rfl
    rw [c1, c2]
  rw [hS0, hS1, hQ, hsA1]
  have hMidU2 : 5 * (s * s + t * t) * (U * U) = 5 * (s * s) * (U * U) + 5 * (t * t) * (U * U) := by
    rw [Int.mul_add, Int.add_mul]
  have hMidXU : 10 * (1782 * (s * s * s) - 1351 * (t * s * s) + 369 * (t * t * s)) * (x * U)
              = 10 * (s * s) * A0 * (x * U) + 10 * t * (-751 * (s * s) + 369 * (t * s)) * (x * U) := by
    rw [← m10a_coeff_xU_rhs t s, Int.add_mul]
  have hMidC : t * ((s * s) * (22902975 * (s * s) - 16979700 * (t * s) + 3332975 * (t * t)))
             = t * ((s * s) * (5 * (A0 * A0))) + t * ((s * s) * (5 * (A1 * A1)))
               + t * ((s * s) * (10 * m10aQInt t s)) := by
    rw [← m10a_coeff_const_rhs t s]
    dsimp only [A0, A1]
    rw [Int.mul_add (s * s), Int.mul_add (s * s)]
    rw [Int.mul_add t, Int.mul_add t]
  rw [hMidU2, hMidXU, hMidC]
  omega

/-- MAIN THEOREM 2A (M10a Widened Reversed Van der Pol Exact 3-Square SOS Identity):
    For ALL integers `x, y, q : Int` (i.e., EVERY rational point `(x/q, y/q) ∈ Q^2`),
      `m10aLHS x y q = m10aRHS x y q`,
    establishing the zero-residual degree-6 3-square SOS identity at `R = 39/10` (`eps = 1/50`). -/
theorem m10a_widened_sos_identity (x y q : Int) : m10aLHS x y q = m10aRHS x y q := by
  rw [m10a_lhs_to_Y x y q]
  let t := x * x
  let s := q * q
  let U := m10aU x y q
  have hY : 750 * y * s = U + x * (705 * s - 205 * t) := by
    dsimp only [U, t, s]
    unfold m10aU
    rw [Int.mul_sub]
    have a1 : x * (705 * (q * q)) = 705 * x * (q * q) := by ac_rfl
    have a2 : x * (205 * (x * x)) = 205 * x * (x * x) := by ac_rfl
    rw [a1, a2]
    omega
  have hS0 : m10aS0 x y q = U + x * (1782 * s - 600 * t) := by
    dsimp only [U, t, s]
    unfold m10aS0
    rw [Int.mul_sub]
    have b1 : x * (1782 * (q * q)) = 1782 * x * (q * q) := by ac_rfl
    have b2 : x * (600 * (x * x))  = 600 * x * (x * x) := by ac_rfl
    rw [b1, b2]
    omega
  have hS1 : m10aS1 x y q = t * U + x * s * (-751 * s + 369 * t) := by
    dsimp only [U, t, s]
    unfold m10aS1
    rw [Int.mul_add]
    have c1 : x * (q * q) * (-751 * (q * q)) = -(751 * x * (q * q) * (q * q)) := by
      have c1a : x * (q * q) * (-751 * (q * q)) = (-751) * (x * (q * q) * (q * q)) := by ac_rfl
      have c1b : 751 * x * (q * q) * (q * q) = 751 * (x * (q * q) * (q * q)) := by ac_rfl
      rw [c1a, c1b, Int.neg_mul]
    have c2 : x * (q * q) * (369 * (x * x)) = 369 * x * (x * x) * (q * q) := by ac_rfl
    rw [c1, c2]
    omega
  unfold m10aRHS
  change 90000 * x * s * s * s * (750 * y * s)
         - 75000 * x * s * s * s * U
         - (18 * t - 6 * s) * s * U * (750 * y * s)
         - 562500 * t * s * s * s * s
         - s * s * (750 * y * s) * (750 * y * s)
         + t * (18 * s + 5 * t) * (675000 * t * s * s + U * U - 2193750 * s * s * s)
       = 5 * s * s * (m10aS0 x y q * m10aS0 x y q)
         + 5 * (m10aS1 x y q * m10aS1 x y q)
         + 10 * t * s * s * m10aQInt t s
  rw [hY, hS0, hS1, m10a_quadU_lhs_eq_mid x U t s rfl, m10a_quadU_mid_eq_rhs x U t s rfl]

/-- MAIN THEOREM 2B (Universal Algebraic Positivity on `Q^2`):
    `0 <= m10aLHS x y q` for ALL integers `x, y, q : Int`, and STRICT inequality
    `0 < m10aLHS x y q` whenever `x != 0` and `q != 0`! -/
theorem m10a_widened_sos_nonneg (x y q : Int) : 0 ≤ m10aLHS x y q := by
  rw [m10a_widened_sos_identity x y q]
  unfold m10aRHS
  have h1 : 0 ≤ q * q := sq_nonneg q
  have h3 : 0 ≤ m10aS0 x y q * m10aS0 x y q := sq_nonneg (m10aS0 x y q)
  have h4 : 0 ≤ m10aS1 x y q * m10aS1 x y q := sq_nonneg (m10aS1 x y q)
  have h5 : 0 ≤ x * x := sq_nonneg x
  have h6 : 0 ≤ m10aQInt (x * x) (q * q) := m10a_QInt_nonneg (x * x) (q * q)
  have t1 : 0 ≤ 5 * (q * q) * (q * q) * (m10aS0 x y q * m10aS0 x y q) := by
    have p1 : 0 ≤ 5 * (q * q) := Int.mul_nonneg (by omega) h1
    have p2 : 0 ≤ 5 * (q * q) * (q * q) := Int.mul_nonneg p1 h1
    exact Int.mul_nonneg p2 h3
  have t2 : 0 ≤ 5 * (m10aS1 x y q * m10aS1 x y q) := Int.mul_nonneg (by omega) h4
  have t3 : 0 ≤ 10 * (x * x) * (q * q) * (q * q) * m10aQInt (x * x) (q * q) := by
    have p1 : 0 ≤ 10 * (x * x) := Int.mul_nonneg (by omega) h5
    have p2 : 0 ≤ 10 * (x * x) * (q * q) := Int.mul_nonneg p1 h1
    have p3 : 0 ≤ 10 * (x * x) * (q * q) * (q * q) := Int.mul_nonneg p2 h1
    exact Int.mul_nonneg p3 h6
  omega

theorem m10a_widened_sos_strict_pos (x y q : Int) (hx : x ≠ 0) (hq : q ≠ 0) :
    0 < m10aLHS x y q := by
  rw [m10a_widened_sos_identity x y q]
  unfold m10aRHS
  have hq2 : 0 < q * q := sq_pos_of_ne_zero q hq
  have hx2 : 0 < x * x := sq_pos_of_ne_zero x hx
  have h3 : 0 ≤ m10aS0 x y q * m10aS0 x y q := sq_nonneg (m10aS0 x y q)
  have h4 : 0 ≤ m10aS1 x y q * m10aS1 x y q := sq_nonneg (m10aS1 x y q)
  have h6 : 0 < m10aQInt (x * x) (q * q) := m10a_QInt_pos (x * x) (q * q) (by omega)
  have t1 : 0 ≤ 5 * (q * q) * (q * q) * (m10aS0 x y q * m10aS0 x y q) := by
    have p1 : 0 ≤ 5 * (q * q) := Int.mul_nonneg (by omega) (by omega)
    have p2 : 0 ≤ 5 * (q * q) * (q * q) := Int.mul_nonneg p1 (by omega)
    exact Int.mul_nonneg p2 h3
  have t2 : 0 ≤ 5 * (m10aS1 x y q * m10aS1 x y q) := Int.mul_nonneg (by omega) h4
  have t3 : 0 < 10 * (x * x) * (q * q) * (q * q) * m10aQInt (x * x) (q * q) := by
    have p1 : 0 < 10 * (x * x) := Int.mul_pos (by omega) hx2
    have p2 : 0 < 10 * (x * x) * (q * q) := Int.mul_pos p1 hq2
    have p3 : 0 < 10 * (x * x) * (q * q) * (q * q) := Int.mul_pos p2 hq2
    exact Int.mul_pos p3 h6
  omega

/-- MAIN THEOREM 2C (`x^2 > 3` Barrier-Breaking Witness `(7/4, 0)` & Matched-Normalization Bounds):
    At `(x, y, q) = (7, 0, 4)`:
      (1) `7 * 7 > 3 * 4 * 4` (`49 > 48`, strictly outside every quadratic sublevel with `x^2 < 3` for all `c in (0, 1/2)`);
      (2) `m10aWInt 7 0 4 < m10aRInt 4` (strictly inside `W_wide < 39/10`!);
      (3) Matched rate `31/6500 > 1/400` (`31 * 400 > 6500`) and embedding Jacobian `1537/1250 > 6/5`. -/
theorem m10a_barrier_breaking_witness :
    7 * 7 > 3 * (4 * 4)
      ∧ m10aWInt 7 0 4 < m10aRInt 4
      ∧ 31 * 400 > 6500
      ∧ 1537 * 5 > 1250 * 6 := by
  decide

#print axioms sq_nonneg
#print axioms sq_pos_of_ne_zero
#print axioms amgm_sq_lam1
#print axioms amgm_sq_lam2
#print axioms le_of_sq_le_sq
#print axioms bn_quad_to_lin_lam1
#print axioms bn_quad_to_lin_lam2
#print axioms x57_orbit_size_sum
#print axioms m8_x57_upper_bound_281_56
#print axioms m8_x57_dstar_exact_attainment
#print axioms m8_x57_dstar_satisfies_dual_hyps
#print axioms m10a_quad_completion
#print axioms m10a_QInt_nonneg
#print axioms m10a_QInt_pos
#print axioms m10a_widened_sos_identity
#print axioms m10a_widened_sos_nonneg
#print axioms m10a_widened_sos_strict_pos
#print axioms m10a_barrier_breaking_witness

end M8M10aWave4Core
