-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
-- Copyright 2026 David Vostřák
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
--
-- Universal Biregular Generalized Octagon (Ree-Tits GO(q, q^2), q = 2^(2e+1))
-- Closed-Form CAT(0) Sandwich Theorem, O(1/q) Gap Convergence, Sophie Germain
-- Spectral Factorization, Exact Nonlinear Separation Ratios rho > 2 and rho > 20.67,
-- and Exact Asymptotic Limit Identities for ALL Four Feit-Higman Families.
-- Zero Mathlib, Zero Real, Zero Classical.choice, Zero sorry, Zero native_decide.

import UniversalGP.RatCat0Core
import UniversalGP.OrdRingMaster
import UniversalGP.RegularPolygons

set_option linter.unusedSimpArgs false

namespace UniversalGP.ReeTitsAndLimits

open UniversalGP.RatCat0Core
open UniversalGP.OrdRingMaster
open UniversalGP.RegularPolygons

/-! ## Section 1: Exact Embedding `ZSqrt2 → ZOct` and Universal Limit Identities -/

def z2ToOct (x : ZSqrt2.carrier) : ZOct.carrier := ⟨x, ZSqrt2.zero⟩

theorem z2ToOct_add (x y : ZSqrt2.carrier) :
    z2ToOct (ZSqrt2.add x y) = ZOct.add (z2ToOct x) (z2ToOct y) := by
  unfold z2ToOct; dsimp only [ZOct, QuadExt, qeAdd]; congr 1

theorem z2ToOct_mul (x y : ZSqrt2.carrier) :
    z2ToOct (ZSqrt2.mul x y) = ZOct.mul (z2ToOct x) (z2ToOct y) := by
  unfold z2ToOct; dsimp only [ZOct, ZSqrt2, QuadExt, qeMul, qeAdd, qeZero]
  simp only [id, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]

theorem z2ToOct_ofInt (z : Int) : z2ToOct (ZSqrt2.ofInt z) = ZOct.ofInt z := rfl

theorem z2ToOct_nonneg {x : ZSqrt2.carrier} (hx : ZSqrt2.nonneg x) : ZOct.nonneg (z2ToOct x) :=
  Or.inl ⟨hx, ZSqrt2.nonneg_zero⟩

theorem z2ToOct_le {x y : ZSqrt2.carrier} (h : ZSqrt2.le x y) : ZOct.le (z2ToOct x) (z2ToOct y) := by
  unfold OrdRing.le OrdRing.sub at h ⊢
  have heq : ZOct.add (z2ToOct y) (ZOct.neg (z2ToOct x)) = z2ToOct (ZSqrt2.add y (ZSqrt2.neg x)) := by
    unfold z2ToOct; dsimp only [ZOct, QuadExt, qeAdd, qeNeg]; rfl
  rw [heq]; exact z2ToOct_nonneg h

/-- Exact algebraic multiplicative relation `c8_{2j} = c8_2 * c4_j` for `j = 1, 2, 3, 4` in `ZOct`. -/
theorem c8_even_factorization :
    ZOct.mul (c8_table ⟨1, by decide⟩) (z2ToOct (c4_table ⟨0, by decide⟩)) = c8_table ⟨1, by decide⟩ ∧
    ZOct.mul (c8_table ⟨1, by decide⟩) (z2ToOct (c4_table ⟨1, by decide⟩)) = c8_table ⟨3, by decide⟩ ∧
    ZOct.mul (c8_table ⟨1, by decide⟩) (z2ToOct (c4_table ⟨2, by decide⟩)) = c8_table ⟨5, by decide⟩ ∧
    ZOct.mul (c8_table ⟨1, by decide⟩) (z2ToOct (c4_table ⟨3, by decide⟩)) = c8_table ⟨7, by decide⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact universal asymptotic limits `2 * lim_{q->oo} gamma = 2 * lim_{q->oo} rho = c_{m-1} + c_m`
    for ALL four Feit-Higman thick generalized polygon families (`m = 3, 4, 6, 8`)! -/
theorem universal_limit_identities :
    c3_table ⟨1, by decide⟩ + c3_table ⟨2, by decide⟩ = 7 ∧
    ZSqrt2.add (c4_table ⟨2, by decide⟩) (c4_table ⟨3, by decide⟩) = ⟨7, 4⟩ ∧
    ZSqrt3.add (c6_table ⟨4, by decide⟩) (c6_table ⟨5, by decide⟩) = ⟨15, 8⟩ ∧
    ZOct.add (c8_table ⟨6, by decide⟩) (c8_table ⟨7, by decide⟩) = mkOct 15 8 8 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Universal Biregular Generalized Octagon `GO(s, t)` & Ree-Tits `GO(q, q^2)` Sandwich Theorem -/

/-- Exact cleared numerator of `4*(s+1)*S*A_P` in `Z[sqrt(2)]`, where `u = s*t`. -/
def goAP_num (s t : Int) : ZSqrt2.carrier :=
  let u := s * t
  ZSqrt2.add (ZSqrt2.add (ZSqrt2.add
    (ZSqrt2.mul (ZSqrt2.ofInt ((t + 1) * s)) (c4_table ⟨0, by decide⟩))
    (ZSqrt2.mul (ZSqrt2.ofInt ((t + 1) * s * u)) (c4_table ⟨1, by decide⟩)))
    (ZSqrt2.mul (ZSqrt2.ofInt ((t + 1) * s * u ^ 2)) (c4_table ⟨2, by decide⟩)))
    (ZSqrt2.mul (ZSqrt2.ofInt (s * u ^ 3)) (c4_table ⟨3, by decide⟩))

/-- Exact cleared numerator of `4*(t+1)*S*A_L` in `Z[sqrt(2)]`, where `u = s*t`. -/
def goAL_num (s t : Int) : ZSqrt2.carrier :=
  let u := s * t
  ZSqrt2.add (ZSqrt2.add (ZSqrt2.add
    (ZSqrt2.mul (ZSqrt2.ofInt ((s + 1) * t)) (c4_table ⟨0, by decide⟩))
    (ZSqrt2.mul (ZSqrt2.ofInt ((s + 1) * t * u)) (c4_table ⟨1, by decide⟩)))
    (ZSqrt2.mul (ZSqrt2.ofInt ((s + 1) * t * u ^ 2)) (c4_table ⟨2, by decide⟩)))
    (ZSqrt2.mul (ZSqrt2.ofInt (t * u ^ 3)) (c4_table ⟨3, by decide⟩))

/-- Exact closed-form algebraic factorization of `4*(s+1)*(t+1)*S*(A_L - A_P)` in `Z[sqrt(2)]`
    for ALL integers `s, t` (`u = s * t`):
      `(s+1)*AL_num - (t+1)*AP_num = (t - s) * ((u^3 + u^2 + u + 1) + (u^2 + u)*sqrt(2))`! -/
theorem biregGO_AL_sub_AP_factorization (s t : Int) :
    let u := s * t
    ZSqrt2.sub (ZSqrt2.mul (ZSqrt2.ofInt (s + 1)) (goAL_num s t))
               (ZSqrt2.mul (ZSqrt2.ofInt (t + 1)) (goAP_num s t)) =
    ZSqrt2.mul (ZSqrt2.ofInt (t - s)) ⟨u ^ 3 + u ^ 2 + u + 1, u ^ 2 + u⟩ := by
  intro u
  have hdiff1 : (s + 1) * ((s + 1) * t) - (t + 1) * ((t + 1) * s) = (t - s) * (1 - u) := by
    dsimp only [u]
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have e1 : s * (s * t) = s * s * t := by ac_rfl
    have e2 : t * (t * s) = s * (t * t) := by ac_rfl
    have e3 : t * (s * t) = s * (t * t) := by ac_rfl
    have e5 : t * s = s * t := Int.mul_comm t s
    rw [e1, e2, e3, e5]; omega
  have hdiff2 : (s + 1) * t - (t + 1) * s = t - s := by
    rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul, Int.mul_comm t s]; omega
  dsimp only [OrdRing.sub, ZSqrt2, QuadExt, qeAdd, qeNeg, qeMul, qeOfInt, goAL_num, goAP_num, c4_table]
  simp only [id, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one, Int.one_mul]
  congr 1
  · -- Real part in Z:
    have hp2 : u ^ 2 = u * u := by rw [Int.pow_succ, Int.pow_one]
    have hp3 : u ^ 3 = u ^ 2 * u := Int.pow_succ u 2
    have hL :
        (s + 1) * ((s + 1) * t + (s + 1) * t * u * 2 + (s + 1) * t * u ^ 2 * 3 + t * u ^ 3 * 4) +
        -((t + 1) * ((t + 1) * s + (t + 1) * s * u * 2 + (t + 1) * s * u ^ 2 * 3 + s * u ^ 3 * 4)) =
        ((s + 1) * ((s + 1) * t) - (t + 1) * ((t + 1) * s)) * (1 + 2 * u + 3 * u ^ 2) +
        ((s + 1) * t - (t + 1) * s) * (4 * u ^ 3) := by
      rw [Int.mul_add (s + 1), Int.mul_add (s + 1), Int.mul_add (s + 1),
          Int.mul_add (t + 1), Int.mul_add (t + 1), Int.mul_add (t + 1),
          Int.mul_add ((s + 1) * ((s + 1) * t) - (t + 1) * ((t + 1) * s)),
          Int.mul_add ((s + 1) * ((s + 1) * t) - (t + 1) * ((t + 1) * s)),
          Int.mul_one, Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have a1 : (s + 1) * ((s + 1) * t * u * 2) = (s + 1) * ((s + 1) * t) * (2 * u) := by ac_rfl
      have a2 : (s + 1) * ((s + 1) * t * u ^ 2 * 3) = (s + 1) * ((s + 1) * t) * (3 * u ^ 2) := by ac_rfl
      have a3 : (s + 1) * (t * u ^ 3 * 4) = (s + 1) * t * (4 * u ^ 3) := by ac_rfl
      have b1 : (t + 1) * ((t + 1) * s * u * 2) = (t + 1) * ((t + 1) * s) * (2 * u) := by ac_rfl
      have b2 : (t + 1) * ((t + 1) * s * u ^ 2 * 3) = (t + 1) * ((t + 1) * s) * (3 * u ^ 2) := by ac_rfl
      have b3 : (t + 1) * (s * u ^ 3 * 4) = (t + 1) * s * (4 * u ^ 3) := by ac_rfl
      rw [a1, a2, a3, b1, b2, b3]; omega
    rw [hL, hdiff1, hdiff2]
    have hpoly : (t - s) * (1 - u) * (1 + 2 * u + 3 * u ^ 2) + (t - s) * (4 * u ^ 3) =
        (t - s) * (u ^ 3 + u ^ 2 + u + 1) := by
      rw [Int.mul_assoc (t - s), ← Int.mul_add (t - s)]
      congr 1
      rw [Int.sub_mul 1 u, Int.one_mul, Int.mul_add u, Int.mul_add u, Int.mul_one]
      have e1 : u * (2 * u) = 2 * u ^ 2 := by rw [hp2]; ac_rfl
      have e2 : u * (3 * u ^ 2) = 3 * u ^ 3 := by rw [hp3]; ac_rfl
      rw [e1, e2]; omega
    exact hpoly
  · -- sqrt(2) part in Z:
    have hp2 : u ^ 2 = u * u := by rw [Int.pow_succ, Int.pow_one]
    have hp3 : u ^ 3 = u ^ 2 * u := Int.pow_succ u 2
    have hL :
        (s + 1) * ((s + 1) * t * u + (s + 1) * t * u ^ 2 * 2 + t * u ^ 3 * 2) +
        -((t + 1) * ((t + 1) * s * u + (t + 1) * s * u ^ 2 * 2 + s * u ^ 3 * 2)) =
        ((s + 1) * ((s + 1) * t) - (t + 1) * ((t + 1) * s)) * (u + 2 * u ^ 2) +
        ((s + 1) * t - (t + 1) * s) * (2 * u ^ 3) := by
      rw [Int.mul_add (s + 1), Int.mul_add (s + 1),
          Int.mul_add (t + 1), Int.mul_add (t + 1),
          Int.mul_add ((s + 1) * ((s + 1) * t) - (t + 1) * ((t + 1) * s)),
          Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have a1 : (s + 1) * ((s + 1) * t * u) = (s + 1) * ((s + 1) * t) * u := by ac_rfl
      have a2 : (s + 1) * ((s + 1) * t * u ^ 2 * 2) = (s + 1) * ((s + 1) * t) * (2 * u ^ 2) := by ac_rfl
      have a3 : (s + 1) * (t * u ^ 3 * 2) = (s + 1) * t * (2 * u ^ 3) := by ac_rfl
      have b1 : (t + 1) * ((t + 1) * s * u) = (t + 1) * ((t + 1) * s) * u := by ac_rfl
      have b2 : (t + 1) * ((t + 1) * s * u ^ 2 * 2) = (t + 1) * ((t + 1) * s) * (2 * u ^ 2) := by ac_rfl
      have b3 : (t + 1) * (s * u ^ 3 * 2) = (t + 1) * s * (2 * u ^ 3) := by ac_rfl
      rw [a1, a2, a3, b1, b2, b3]; omega
    rw [hL, hdiff1, hdiff2]
    have hpoly : (t - s) * (1 - u) * (u + 2 * u ^ 2) + (t - s) * (2 * u ^ 3) =
        (t - s) * (u ^ 2 + u) := by
      rw [Int.mul_assoc (t - s), ← Int.mul_add (t - s)]
      congr 1
      rw [Int.sub_mul 1 u, Int.one_mul, Int.mul_add u]
      have e1 : u * u = u ^ 2 := hp2.symm
      have e2 : u * (2 * u ^ 2) = 2 * u ^ 3 := by rw [hp3]; ac_rfl
      rw [e1, e2]; omega
    exact hpoly

/-- Positivity of `A_L - A_P` whenever `2 ≤ s ≤ t`. -/
theorem biregGO_AL_ge_AP {s t : Int} (hs : 2 ≤ s) (hst : s ≤ t) :
    ZSqrt2.le (ZSqrt2.mul (ZSqrt2.ofInt (t + 1)) (goAP_num s t))
              (ZSqrt2.mul (ZSqrt2.ofInt (s + 1)) (goAL_num s t)) := by
  unfold OrdRing.le
  rw [biregGO_AL_sub_AP_factorization s t]
  have hu : 0 ≤ s * t := Int.mul_nonneg (by omega) (by omega)
  have hu2 : 0 ≤ (s * t) ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact Int.mul_nonneg hu hu
  have hu3 : 0 ≤ (s * t) ^ 3 := by rw [Int.pow_succ]; exact Int.mul_nonneg hu2 hu
  exact ZSqrt2.nonneg_mul (ZSqrt2.ofInt_nonneg (by omega))
    (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)

/-- Exact closed-form universal `O(1/q)` gap bound for ALL Ree-Tits octagons `GO(q, q^2)` (`q ≥ 2`):
    `4 * q * (A_L - A_P) ≤ 1`, so `gamma_UB(GO(q, q^2)) - gamma_Cone(GO(q, q^2)) ≤ (2 - alpha) / (4*q)`! -/
theorem reeTits_gap_O_inv_q {q : Int} (hq : 2 ≤ q) :
    let s := q
    let t := q ^ 2
    let u := s * t
    let S := 1 + u + u ^ 2 + u ^ 3
    ZSqrt2.le
      (ZSqrt2.mul (ZSqrt2.ofInt q)
        (ZSqrt2.sub (ZSqrt2.mul (ZSqrt2.ofInt (s + 1)) (goAL_num s t))
                    (ZSqrt2.mul (ZSqrt2.ofInt (t + 1)) (goAP_num s t))))
      (ZSqrt2.ofInt ((s + 1) * (t + 1) * S)) := by
  intro s t u S
  rw [biregGO_AL_sub_AP_factorization s t, ← ZSqrt2.mul_assoc, ← ZSqrt2.ofInt_mul]
  -- Since `sqrt(2) < 2`, `⟨u^3 + u^2 + u + 1, u^2 + u⟩ ≤ ofInt (u^3 + 3*u^2 + 3*u + 1)`!
  have hq2 : 4 ≤ q ^ 2 := by
    have : q ^ 2 = q * q := by rw [Int.pow_succ, Int.pow_one]
    rw [this]; exact Int.mul_le_mul hq hq (by decide) (by omega)
  have hqpos : 0 < q := by omega
  have hu_pos : 8 ≤ u := by
    dsimp only [u, s, t]
    exact Int.mul_le_mul hq hq2 (by decide) (by omega)
  have hu2_nn : 0 ≤ u ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact Int.mul_nonneg (by omega) (by omega)
  have hu3_nn : 0 ≤ u ^ 3 := by rw [Int.pow_succ]; exact Int.mul_nonneg hu2_nn (by omega)
  have hsqrt2_lt2 : ZSqrt2.le ⟨u ^ 3 + u ^ 2 + u + 1, u ^ 2 + u⟩
                              (ZSqrt2.ofInt (u ^ 3 + 3 * u ^ 2 + 3 * u + 1)) := by
    unfold OrdRing.le OrdRing.sub
    dsimp only [ZSqrt2, QuadExt, qeNonneg, qeAdd, qeNeg, qeOfInt]
    simp only [id, Int.zero_add, Int.neg_zero]
    right; left
    refine ⟨by omega, by omega, ?_⟩
    change (0 : Int) ≤ (u ^ 3 + 3 * u ^ 2 + 3 * u + 1 + -(u ^ 3 + u ^ 2 + u + 1)) *
      (u ^ 3 + 3 * u ^ 2 + 3 * u + 1 + -(u ^ 3 + u ^ 2 + u + 1)) +
      -(2 * (-(u ^ 2 + u) * -(u ^ 2 + u)))
    have hre : u ^ 3 + 3 * u ^ 2 + 3 * u + 1 + -(u ^ 3 + u ^ 2 + u + 1) = 2 * (u ^ 2 + u) := by omega
    rw [hre, Int.neg_mul_neg]
    have hsq : 2 * (u ^ 2 + u) * (2 * (u ^ 2 + u)) = 4 * ((u ^ 2 + u) * (u ^ 2 + u)) := by
      rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
    have hnn : 0 ≤ (u ^ 2 + u) * (u ^ 2 + u) := rc_sq_nonneg _
    omega
  have hq_le_q2 : q ≤ q ^ 2 := by
    have hp : q ^ 2 = q * q := by rw [Int.pow_succ, Int.pow_one]
    have hm : q * 1 ≤ q * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_one] at hm; omega
  have hq_ts_nn : 0 ≤ q * (t - s) := Int.mul_nonneg (by omega) (by dsimp only [s, t]; omega)
  have hstep1 := ZSqrt2.mul_le_mul_of_nonneg_left (ZSqrt2.ofInt_nonneg hq_ts_nn) hsqrt2_lt2
  rw [← ZSqrt2.ofInt_mul] at hstep1
  apply ZSqrt2.le_trans hstep1
  apply ZSqrt2.ofInt_le
  -- Pure integer inequality: `q * (q^2 - q) * (u^3 + 3*u^2 + 3*u + 1) ≤ (q + 1) * (q^2 + 1) * (1 + u + u^2 + u^3)`!
  -- Notice `u = q * q^2 = q^3 ≥ 2 * q^2`!
  have hqt : u = q * t := rfl
  have hdiff_coef : (s + 1) * (t + 1) - q * (t - s) = 2 * t + q + 1 := by
    dsimp only [s, t]
    have hqq : q * q = q ^ 2 := by rw [Int.pow_succ, Int.pow_one]
    rw [Int.add_mul q 1, Int.one_mul, Int.mul_add q, Int.mul_one, Int.mul_sub q, hqq]; omega
  -- Rewrite RHS - LHS = (2*t + q + 1)*S - 2*q*(t - s)*(u^2 + u) ≥ 2*t*u^3 - 2*q*t*(2*u^2) = 2*t*u^2*(u - 2*q) ≥ 0!
  have hLHS_exp : q * (t - s) * (u ^ 3 + 3 * u ^ 2 + 3 * u + 1) =
      q * (t - s) * S + 2 * (q * (t - s)) * (u ^ 2 + u) := by
    dsimp only [S]
    rw [Int.mul_add (q * (t - s)), Int.mul_add (q * (t - s)), Int.mul_add (q * (t - s)),
        Int.mul_add (q * (t - s)), Int.mul_add (q * (t - s)), Int.mul_add (q * (t - s)),
        Int.mul_add (2 * (q * (t - s)))]
    have e1 : q * (t - s) * (3 * u ^ 2) = 3 * (q * (t - s) * u ^ 2) := by ac_rfl
    have e2 : q * (t - s) * (3 * u) = 3 * (q * (t - s) * u) := by ac_rfl
    have e3 : 2 * (q * (t - s)) * u ^ 2 = 2 * (q * (t - s) * u ^ 2) := by ac_rfl
    have e4 : 2 * (q * (t - s)) * u = 2 * (q * (t - s) * u) := by ac_rfl
    rw [e1, e2, e3, e4]; omega
  rw [hLHS_exp]
  have hS_split : (s + 1) * (t + 1) * S - q * (t - s) * S = (2 * t + q + 1) * S := by
    rw [← Int.sub_mul, hdiff_coef]
  -- Compare `2 * (q * (t - s)) * (u ^ 2 + u)` against `(2 * t + q + 1) * S`:
  have h1 : q * (t - s) ≤ u := by
    dsimp only [u, s, t]; rw [Int.mul_sub]; have := Int.mul_nonneg (by omega : 0 ≤ q) (by omega : 0 ≤ q); omega
  have h2 : u ^ 2 + u ≤ 2 * u ^ 2 := by
    have : u ≤ u ^ 2 := by
      have hp : u ^ 2 = u * u := by rw [Int.pow_succ, Int.pow_one]
      have hm : u * 1 ≤ u * u := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_one] at hm; omega
    omega
  have h3 : 2 * (q * (t - s)) * (u ^ 2 + u) ≤ 4 * u ^ 3 := by
    have ha : 0 ≤ 2 * (q * (t - s)) := Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by dsimp only [s, t]; omega))
    have hb : 2 * (q * (t - s)) * (u ^ 2 + u) ≤ 2 * (q * (t - s)) * (2 * u ^ 2) :=
      Int.mul_le_mul_of_nonneg_left h2 ha
    have hc : 2 * (q * (t - s)) * (2 * u ^ 2) ≤ (2 * u) * (2 * u ^ 2) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hd : (2 * u) * (2 * u ^ 2) = 4 * u ^ 3 := by
      have hp3 : u ^ 3 = u ^ 2 * u := Int.pow_succ u 2
      rw [hp3, show (4 : Int) = 2 * 2 from rfl]; ac_rfl
    omega
  have h4 : 4 * u ^ 3 ≤ (2 * t + q + 1) * S := by
    have h4t : 4 ≤ 2 * t + q + 1 := by dsimp only [t]; omega
    have hSu3 : u ^ 3 ≤ S := by dsimp only [S]; omega
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right h4t hu3_nn)
                       (Int.mul_le_mul_of_nonneg_left hSu3 (by omega))
  omega

/--
UNIVERSAL THEOREM 5 — BIREGULAR GENERALIZED OCTAGON `GO(s, t)` (`2 ≤ s ≤ t`) SANDWICH UPPER BOUND
(COVERING ALL REE-TITS OCTAGONS `GO(q, q^2)` FOR ALL `q = 2^(2e+1)`):
Given any `CAT(0)` distance-orbit layer averages (`x_1, x_3, x_5, x_7` odd, `x_2P..x_8P` and `x_2L..x_8L` even,
cleared to nonnegative integers by `M > 0`) satisfying:
  1. Averaged 8-layer Reshetnyak system `bar_x_d` (`d = 1..8`) -> `bar_x_d ≤ c8_d * x_1`,
  2. Pure-`P` and pure-`L` 4-layer sub-octagon Reshetnyak systems -> `x_{2j}^P ≤ c4_j * x_2^P`, `x_{2j}^L ≤ c4_j * x_2^L`,
  3. 3-point CAT(0) triangle bound `x_2^L ≤ 4 * x_1`,
the cleared stationary energy `4*(s+1)*(t+1)*S * E_stat` satisfies the exact closed-form sandwich upper bound in `ZOct`:
  `4*(s+1)*(t+1)*S * E_stat ≤ (ConeNum(s, t) + (AL_num*(s+1) - AP_num*(t+1)) * (2 - alpha)) * x_1`.
-/
theorem biregGO_exact_sandwich_upper {s t : Int} (hs : 2 ≤ s) (hst : s ≤ t)
    (x1 x3 x5 x7 x2P x4P x6P x8P x2L x4L x6L x8L : Int)
    (hnn : 0 ≤ x1 ∧ 0 ≤ x3 ∧ 0 ≤ x5 ∧ 0 ≤ x7 ∧
           0 ≤ x2P ∧ 0 ≤ x4P ∧ 0 ≤ x6P ∧ 0 ≤ x8P ∧
           0 ≤ x2L ∧ 0 ≤ x4L ∧ 0 ≤ x6L ∧ 0 ≤ x8L)
    -- (1) Averaged 8-layer Reshetnyak system (doubled to integers: `2*x_odd` and `x_evenP + x_evenL`):
    (havg_mid : ∀ (r : Nat) (hr : r + 2 < 8),
      let Z : Fin 8 → Int := fun i => match i.val with
        | 0 => 2 * x1 | 1 => x2P + x2L | 2 => 2 * x3 | 3 => x4P + x4L
        | 4 => 2 * x5 | 5 => x6P + x6L | 6 => 2 * x7 | _ => x8P + x8L
      Z ⟨r + 1, by omega⟩ ≤ Z ⟨0, by decide⟩ ∨
      (Z ⟨r + 1, by omega⟩ - Z ⟨0, by decide⟩) * (Z ⟨r + 1, by omega⟩ - Z ⟨0, by decide⟩) ≤
        Z ⟨r, by omega⟩ * Z ⟨r + 2, hr⟩)
    (havg_top : x8P + x8L ≤ 2 * x7 + 2 * x1)
    -- (2) Pure-P and Pure-L sub-octagon 4-layer Reshetnyak systems:
    (hP_mid : ∀ (r : Nat) (hr : r + 2 < 4),
      let ZP : Fin 4 → Int := fun i => match i.val with | 0 => x2P | 1 => x4P | 2 => x6P | _ => x8P
      ZP ⟨r + 1, by omega⟩ ≤ ZP ⟨0, by decide⟩ ∨
      (ZP ⟨r + 1, by omega⟩ - ZP ⟨0, by decide⟩) * (ZP ⟨r + 1, by omega⟩ - ZP ⟨0, by decide⟩) ≤
        ZP ⟨r, by omega⟩ * ZP ⟨r + 2, hr⟩)
    (hP_top : x8P ≤ x6P + x2P)
    (hL_mid : ∀ (r : Nat) (hr : r + 2 < 4),
      let ZL : Fin 4 → Int := fun i => match i.val with | 0 => x2L | 1 => x4L | 2 => x6L | _ => x8L
      ZL ⟨r + 1, by omega⟩ ≤ ZL ⟨0, by decide⟩ ∨
      (ZL ⟨r + 1, by omega⟩ - ZL ⟨0, by decide⟩) * (ZL ⟨r + 1, by omega⟩ - ZL ⟨0, by decide⟩) ≤
        ZL ⟨r, by omega⟩ * ZL ⟨r + 2, hr⟩)
    (hL_top : x8L ≤ x6L + x2L)
    -- (3) 3-point CAT(0) triangle bound on L-distance-2 pairs:
    (htriL : x2L ≤ 4 * x1) :
    let u := s * t
    let oddPart : Int := 2 * (s + 1) * (t + 1) * (x1 + u * x3 + u ^ 2 * x5 + u ^ 3 * x7)
    let evenP : Int := (t + 1) * ((t + 1) * s * (x2P + u * x4P + u ^ 2 * x6P) + s * u ^ 3 * x8P)
    let evenL : Int := (s + 1) * ((s + 1) * t * (x2L + u * x4L + u ^ 2 * x6L) + t * u ^ 3 * x8L)
    let oddCone : ZOct.carrier :=
      ZOct.mul (ZOct.ofInt (2 * (s + 1) * (t + 1)))
        (ZOct.add (ZOct.add (ZOct.add
          (c8_table ⟨0, by decide⟩)
          (ZOct.mul (ZOct.ofInt u) (c8_table ⟨2, by decide⟩)))
          (ZOct.mul (ZOct.ofInt (u ^ 2)) (c8_table ⟨4, by decide⟩)))
          (ZOct.mul (ZOct.ofInt (u ^ 3)) (c8_table ⟨6, by decide⟩)))
    let AP_scaled : ZOct.carrier := z2ToOct (ZSqrt2.mul (ZSqrt2.ofInt (t + 1)) (goAP_num s t))
    let AL_scaled : ZOct.carrier := z2ToOct (ZSqrt2.mul (ZSqrt2.ofInt (s + 1)) (goAL_num s t))
    let coneNum : ZOct.carrier :=
      ZOct.add oddCone (ZOct.mul (c8_table ⟨1, by decide⟩) (ZOct.add AP_scaled AL_scaled))
    let gapNum : ZOct.carrier :=
      ZOct.mul (ZOct.sub AL_scaled AP_scaled) (ZOct.sub (ZOct.ofInt 4) (c8_table ⟨1, by decide⟩))
    ZOct.le (ZOct.ofInt (oddPart + evenP + evenL))
            (ZOct.mul (ZOct.add coneNum gapNum) (ZOct.ofInt x1)) := by
  intro u oddPart evenP evenL oddCone AP_scaled AL_scaled coneNum gapNum
  rcases hnn with ⟨hx1, hx3, hx5, hx7, hx2P, hx4P, hx6P, hx8P, hx2L, hx4L, hx6L, hx8L⟩
  -- Step 1: Apply `c8_layer_bounds` to the averaged 8-layer vector!
  let Zavg : Fin 8 → Int := fun i => match i.val with
    | 0 => 2 * x1 | 1 => x2P + x2L | 2 => 2 * x3 | 3 => x4P + x4L
    | 4 => 2 * x5 | 5 => x6P + x6L | 6 => 2 * x7 | _ => x8P + x8L
  have hZavg_nn : ∀ i : Fin 8, 0 ≤ Zavg i := fun i => by
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact show 0 ≤ 2 * x1 by omega
    | 1 => exact show 0 ≤ x2P + x2L by omega
    | 2 => exact show 0 ≤ 2 * x3 by omega
    | 3 => exact show 0 ≤ x4P + x4L by omega
    | 4 => exact show 0 ≤ 2 * x5 by omega
    | 5 => exact show 0 ≤ x6P + x6L by omega
    | 6 => exact show 0 ≤ 2 * x7 by omega
    | 7 => exact show 0 ≤ x8P + x8L by omega
    | _ + 8 => omega
  have hlift8 := ordRing_ofInt_system ZOct 8 (by decide) Zavg hZavg_nn
    (fun r hr => by dsimp only [Zavg]; exact havg_mid r hr) (by dsimp only [Zavg]; exact havg_top)
  have hb8 := c8_layer_bounds (fun i => ZOct.ofInt (Zavg i)) hlift8.1 hlift8.2.1 hlift8.2.2
  have h2pos : ZOct.lt ZOct.zero (ZOct.ofInt 2) :=
    ⟨ZOct.ofInt_le (by decide), fun h => absurd (congrArg (fun z => z.re.re) h) (by decide)⟩
  have hx_odd : ∀ (idx : Fin 8) (xv : Int), Zavg idx = 2 * xv →
      ZOct.le (ZOct.ofInt xv) (ZOct.mul (c8_table idx) (ZOct.ofInt x1)) := by
    intro idx xv hxv
    have hbi := hb8 idx
    rw [hxv] at hbi
    change ZOct.le (ZOct.ofInt (2 * xv)) (ZOct.mul (c8_table idx) (ZOct.ofInt (2 * x1))) at hbi
    rw [ZOct.ofInt_mul 2 xv, ZOct.ofInt_mul 2 x1,
        ← ZOct.mul_assoc (c8_table idx), ZOct.mul_comm (c8_table idx) (ZOct.ofInt 2), ZOct.mul_assoc] at hbi
    exact ZOct.le_of_mul_pos_left h2pos hbi
  have hx1_b : ZOct.le (ZOct.ofInt x1) (ZOct.mul (c8_table ⟨0, by decide⟩) (ZOct.ofInt x1)) := hx_odd ⟨0, by decide⟩ x1 rfl
  have hx3_b : ZOct.le (ZOct.ofInt x3) (ZOct.mul (c8_table ⟨2, by decide⟩) (ZOct.ofInt x1)) := hx_odd ⟨2, by decide⟩ x3 rfl
  have hx5_b : ZOct.le (ZOct.ofInt x5) (ZOct.mul (c8_table ⟨4, by decide⟩) (ZOct.ofInt x1)) := hx_odd ⟨4, by decide⟩ x5 rfl
  have hx7_b : ZOct.le (ZOct.ofInt x7) (ZOct.mul (c8_table ⟨6, by decide⟩) (ZOct.ofInt x1)) := hx_odd ⟨6, by decide⟩ x7 rfl
  have hx2_sum : ZOct.le (ZOct.add (ZOct.ofInt x2P) (ZOct.ofInt x2L))
                         (ZOct.mul (ZOct.ofInt 2) (ZOct.mul (c8_table ⟨1, by decide⟩) (ZOct.ofInt x1))) := by
    have h1 := hb8 ⟨1, by decide⟩
    change ZOct.le (ZOct.ofInt (x2P + x2L)) (ZOct.mul (c8_table ⟨1, by decide⟩) (ZOct.ofInt (2 * x1))) at h1
    rw [ZOct.ofInt_add, ZOct.ofInt_mul 2 x1, ← ZOct.mul_assoc, ZOct.mul_comm (c8_table ⟨1, by decide⟩), ZOct.mul_assoc] at h1
    exact h1
  -- Step 2: Apply `c4_layer_bounds` to pure-P and pure-L sub-octagons!
  let ZP : Fin 4 → Int := fun i => match i.val with | 0 => x2P | 1 => x4P | 2 => x6P | _ => x8P
  let ZL : Fin 4 → Int := fun i => match i.val with | 0 => x2L | 1 => x4L | 2 => x6L | _ => x8L
  have hZP_nn : ∀ i : Fin 4, 0 ≤ ZP i := fun i => by
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact show 0 ≤ x2P by omega
    | 1 => exact show 0 ≤ x4P by omega
    | 2 => exact show 0 ≤ x6P by omega
    | 3 => exact show 0 ≤ x8P by omega
    | _ + 4 => omega
  have hZL_nn : ∀ i : Fin 4, 0 ≤ ZL i := fun i => by
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact show 0 ≤ x2L by omega
    | 1 => exact show 0 ≤ x4L by omega
    | 2 => exact show 0 ≤ x6L by omega
    | 3 => exact show 0 ≤ x8L by omega
    | _ + 4 => omega
  have hliftP := ordRing_ofInt_system ZSqrt2 4 (by decide) ZP hZP_nn
    (fun r hr => by dsimp only [ZP]; exact hP_mid r hr) (by dsimp only [ZP]; exact hP_top)
  have hbP := c4_layer_bounds (fun i => ZSqrt2.ofInt (ZP i)) hliftP.1 hliftP.2.1 hliftP.2.2
  have hliftL := ordRing_ofInt_system ZSqrt2 4 (by decide) ZL hZL_nn
    (fun r hr => by dsimp only [ZL]; exact hL_mid r hr) (by dsimp only [ZL]; exact hL_top)
  have hbL := c4_layer_bounds (fun i => ZSqrt2.ofInt (ZL i)) hliftL.1 hliftL.2.1 hliftL.2.2
  -- Bound oddPart ≤ oddCone * x1:
  have hu_nn : 0 ≤ u := Int.mul_nonneg (by omega) (by omega)
  have hu2_nn : 0 ≤ u ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact Int.mul_nonneg hu_nn hu_nn
  have hu3_nn : 0 ≤ u ^ 3 := by rw [Int.pow_succ]; exact Int.mul_nonneg hu2_nn hu_nn
  have hodd_bound : ZOct.le (ZOct.ofInt oddPart) (ZOct.mul oddCone (ZOct.ofInt x1)) := by
    have hinner : ZOct.le (ZOct.ofInt (x1 + u * x3 + u ^ 2 * x5 + u ^ 3 * x7))
        (ZOct.mul (ZOct.add (ZOct.add (ZOct.add (c8_table ⟨0, by decide⟩)
          (ZOct.mul (ZOct.ofInt u) (c8_table ⟨2, by decide⟩)))
          (ZOct.mul (ZOct.ofInt (u ^ 2)) (c8_table ⟨4, by decide⟩)))
          (ZOct.mul (ZOct.ofInt (u ^ 3)) (c8_table ⟨6, by decide⟩))) (ZOct.ofInt x1)) := by
      rw [ZOct.ofInt_add, ZOct.ofInt_add, ZOct.ofInt_add,
          ZOct.ofInt_mul u, ZOct.ofInt_mul (u ^ 2), ZOct.ofInt_mul (u ^ 3)]
      have s1 := ZOct.mul_le_mul_of_nonneg_left (ZOct.ofInt_nonneg hu_nn) hx3_b
      have s2 := ZOct.mul_le_mul_of_nonneg_left (ZOct.ofInt_nonneg hu2_nn) hx5_b
      have s3 := ZOct.mul_le_mul_of_nonneg_left (ZOct.ofInt_nonneg hu3_nn) hx7_b
      have htot := ZOct.add_le_add (ZOct.add_le_add (ZOct.add_le_add hx1_b s1) s2) s3
      rw [← ZOct.mul_assoc (ZOct.ofInt u), ← ZOct.mul_assoc (ZOct.ofInt (u ^ 2)), ← ZOct.mul_assoc (ZOct.ofInt (u ^ 3)),
          ← ZOct.right_distrib, ← ZOct.right_distrib, ← ZOct.right_distrib] at htot
      exact htot
    change ZOct.le (ZOct.ofInt (2 * (s + 1) * (t + 1) * (x1 + u * x3 + u ^ 2 * x5 + u ^ 3 * x7)))
      (ZOct.mul (ZOct.mul (ZOct.ofInt (2 * (s + 1) * (t + 1))) _) (ZOct.ofInt x1))
    rw [ZOct.ofInt_mul (2 * (s + 1) * (t + 1)), ZOct.mul_assoc]
    exact ZOct.mul_le_mul_of_nonneg_left
      (ZOct.ofInt_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega))) hinner
  -- Bound evenP ≤ AP_scaled * x2P and evenL ≤ AL_scaled * x2L in ZOct!
  have hevenP_bound : ZOct.le (ZOct.ofInt evenP) (ZOct.mul AP_scaled (ZOct.ofInt x2P)) := by
    rw [← z2ToOct_ofInt evenP, ← z2ToOct_ofInt x2P, ← z2ToOct_mul]
    apply z2ToOct_le
    change ZSqrt2.le (ZSqrt2.ofInt ((t + 1) * ((t + 1) * s * (x2P + u * x4P + u ^ 2 * x6P) + s * u ^ 3 * x8P)))
      (ZSqrt2.mul (ZSqrt2.mul (ZSqrt2.ofInt (t + 1)) (goAP_num s t)) (ZSqrt2.ofInt x2P))
    rw [ZSqrt2.ofInt_mul (t + 1), ZSqrt2.mul_assoc]
    apply ZSqrt2.mul_le_mul_of_nonneg_left (ZSqrt2.ofInt_nonneg (by omega))
    have hexp : (t + 1) * s * (x2P + u * x4P + u ^ 2 * x6P) + s * u ^ 3 * x8P =
        (t + 1) * s * x2P + (t + 1) * s * u * x4P + (t + 1) * s * u ^ 2 * x6P + s * u ^ 3 * x8P := by
      rw [Int.mul_add, Int.mul_add]; ac_rfl
    rw [hexp, ZSqrt2.ofInt_add, ZSqrt2.ofInt_add, ZSqrt2.ofInt_add,
        ZSqrt2.ofInt_mul ((t + 1) * s), ZSqrt2.ofInt_mul ((t + 1) * s * u),
        ZSqrt2.ofInt_mul ((t + 1) * s * u ^ 2), ZSqrt2.ofInt_mul (s * u ^ 3)]
    have hts : 0 ≤ (t + 1) * s := Int.mul_nonneg (by omega) (by omega)
    have p0 := ZSqrt2.mul_le_mul_of_nonneg_left (ZSqrt2.ofInt_nonneg hts) (hbP ⟨0, by decide⟩)
    have p1 := ZSqrt2.mul_le_mul_of_nonneg_left (ZSqrt2.ofInt_nonneg (Int.mul_nonneg hts hu_nn)) (hbP ⟨1, by decide⟩)
    have p2 := ZSqrt2.mul_le_mul_of_nonneg_left (ZSqrt2.ofInt_nonneg (Int.mul_nonneg hts hu2_nn)) (hbP ⟨2, by decide⟩)
    have p3 := ZSqrt2.mul_le_mul_of_nonneg_left (ZSqrt2.ofInt_nonneg (Int.mul_nonneg (by omega : 0 ≤ s) hu3_nn)) (hbP ⟨3, by decide⟩)
    have htot := ZSqrt2.add_le_add (ZSqrt2.add_le_add (ZSqrt2.add_le_add p0 p1) p2) p3
    rw [← ZSqrt2.mul_assoc (ZSqrt2.ofInt ((t + 1) * s)), ← ZSqrt2.mul_assoc (ZSqrt2.ofInt ((t + 1) * s * u)),
        ← ZSqrt2.mul_assoc (ZSqrt2.ofInt ((t + 1) * s * u ^ 2)), ← ZSqrt2.mul_assoc (ZSqrt2.ofInt (s * u ^ 3)),
        ← ZSqrt2.right_distrib, ← ZSqrt2.right_distrib, ← ZSqrt2.right_distrib] at htot
    exact htot
  have hevenL_bound : ZOct.le (ZOct.ofInt evenL) (ZOct.mul AL_scaled (ZOct.ofInt x2L)) := by
    rw [← z2ToOct_ofInt evenL, ← z2ToOct_ofInt x2L, ← z2ToOct_mul]
    apply z2ToOct_le
    change ZSqrt2.le (ZSqrt2.ofInt ((s + 1) * ((s + 1) * t * (x2L + u * x4L + u ^ 2 * x6L) + t * u ^ 3 * x8L)))
      (ZSqrt2.mul (ZSqrt2.mul (ZSqrt2.ofInt (s + 1)) (goAL_num s t)) (ZSqrt2.ofInt x2L))
    rw [ZSqrt2.ofInt_mul (s + 1), ZSqrt2.mul_assoc]
    apply ZSqrt2.mul_le_mul_of_nonneg_left (ZSqrt2.ofInt_nonneg (by omega))
    have hexp : (s + 1) * t * (x2L + u * x4L + u ^ 2 * x6L) + t * u ^ 3 * x8L =
        (s + 1) * t * x2L + (s + 1) * t * u * x4L + (s + 1) * t * u ^ 2 * x6L + t * u ^ 3 * x8L := by
      rw [Int.mul_add, Int.mul_add]; ac_rfl
    rw [hexp, ZSqrt2.ofInt_add, ZSqrt2.ofInt_add, ZSqrt2.ofInt_add,
        ZSqrt2.ofInt_mul ((s + 1) * t), ZSqrt2.ofInt_mul ((s + 1) * t * u),
        ZSqrt2.ofInt_mul ((s + 1) * t * u ^ 2), ZSqrt2.ofInt_mul (t * u ^ 3)]
    have hst_nn : 0 ≤ (s + 1) * t := Int.mul_nonneg (by omega) (by omega)
    have l0 := ZSqrt2.mul_le_mul_of_nonneg_left (ZSqrt2.ofInt_nonneg hst_nn) (hbL ⟨0, by decide⟩)
    have l1 := ZSqrt2.mul_le_mul_of_nonneg_left (ZSqrt2.ofInt_nonneg (Int.mul_nonneg hst_nn hu_nn)) (hbL ⟨1, by decide⟩)
    have l2 := ZSqrt2.mul_le_mul_of_nonneg_left (ZSqrt2.ofInt_nonneg (Int.mul_nonneg hst_nn hu2_nn)) (hbL ⟨2, by decide⟩)
    have l3 := ZSqrt2.mul_le_mul_of_nonneg_left (ZSqrt2.ofInt_nonneg (Int.mul_nonneg (by omega : 0 ≤ t) hu3_nn)) (hbL ⟨3, by decide⟩)
    have htot := ZSqrt2.add_le_add (ZSqrt2.add_le_add (ZSqrt2.add_le_add l0 l1) l2) l3
    rw [← ZSqrt2.mul_assoc (ZSqrt2.ofInt ((s + 1) * t)), ← ZSqrt2.mul_assoc (ZSqrt2.ofInt ((s + 1) * t * u)),
        ← ZSqrt2.mul_assoc (ZSqrt2.ofInt ((s + 1) * t * u ^ 2)), ← ZSqrt2.mul_assoc (ZSqrt2.ofInt (t * u ^ 3)),
        ← ZSqrt2.right_distrib, ← ZSqrt2.right_distrib, ← ZSqrt2.right_distrib] at htot
    exact htot
  -- Step 3: Combine `AP_scaled * x2P + AL_scaled * x2L = AP_scaled * (x2P + x2L) + (AL_scaled - AP_scaled) * x2L`!
  have hAP_nn : ZOct.nonneg AP_scaled := by
    dsimp only [AP_scaled]
    apply z2ToOct_nonneg
    apply ZSqrt2.nonneg_mul (ZSqrt2.ofInt_nonneg (by omega))
    dsimp only [goAP_num]
    have hts : 0 ≤ (t + 1) * s := Int.mul_nonneg (by omega) (by omega)
    exact ZSqrt2.nonneg_add (ZSqrt2.nonneg_add (ZSqrt2.nonneg_add
      (ZSqrt2.nonneg_mul (ZSqrt2.ofInt_nonneg hts) (Or.inl ⟨by decide, by decide⟩))
      (ZSqrt2.nonneg_mul (ZSqrt2.ofInt_nonneg (Int.mul_nonneg hts hu_nn)) (Or.inl ⟨by decide, by decide⟩)))
      (ZSqrt2.nonneg_mul (ZSqrt2.ofInt_nonneg (Int.mul_nonneg hts hu2_nn)) (Or.inl ⟨by decide, by decide⟩)))
      (ZSqrt2.nonneg_mul (ZSqrt2.ofInt_nonneg (Int.mul_nonneg (by omega) hu3_nn)) (Or.inl ⟨by decide, by decide⟩))
  have hdiff_nn : ZOct.nonneg (ZOct.sub AL_scaled AP_scaled) :=
    z2ToOct_le (biregGO_AL_ge_AP hs hst)
  have hsplit_even :
      ZOct.add (ZOct.mul AP_scaled (ZOct.ofInt x2P)) (ZOct.mul AL_scaled (ZOct.ofInt x2L)) =
      ZOct.add (ZOct.mul AP_scaled (ZOct.add (ZOct.ofInt x2P) (ZOct.ofInt x2L)))
               (ZOct.mul (ZOct.sub AL_scaled AP_scaled) (ZOct.ofInt x2L)) := by
    rw [ZOct.left_distrib, ZOct.sub_mul]
    unfold OrdRing.sub
    rw [ZOct.add_assoc (ZOct.mul AP_scaled (ZOct.ofInt x2P)),
        ZOct.add_comm (ZOct.mul AL_scaled (ZOct.ofInt x2L)),
        ← ZOct.add_assoc (ZOct.mul AP_scaled (ZOct.ofInt x2L)),
        ZOct.add_neg, ZOct.zero_add]
  have heven_tot :
      ZOct.le (ZOct.add (ZOct.ofInt evenP) (ZOct.ofInt evenL))
              (ZOct.add (ZOct.mul (ZOct.mul (ZOct.ofInt 2) (c8_table ⟨1, by decide⟩)) (ZOct.mul AP_scaled (ZOct.ofInt x1)))
                        (ZOct.mul (ZOct.ofInt 4) (ZOct.mul (ZOct.sub AL_scaled AP_scaled) (ZOct.ofInt x1)))) := by
    have h1 := ZOct.add_le_add hevenP_bound hevenL_bound
    rw [hsplit_even] at h1
    have h2 := ZOct.mul_le_mul_of_nonneg_left hAP_nn hx2_sum
    have h3 := ZOct.mul_le_mul_of_nonneg_left hdiff_nn (ZOct.ofInt_le htriL)
    rw [ZOct.ofInt_mul 4 x1] at h3
    have h2' : ZOct.mul AP_scaled (ZOct.mul (ZOct.ofInt 2) (ZOct.mul (c8_table ⟨1, by decide⟩) (ZOct.ofInt x1))) =
        ZOct.mul (ZOct.mul (ZOct.ofInt 2) (c8_table ⟨1, by decide⟩)) (ZOct.mul AP_scaled (ZOct.ofInt x1)) := by
      rw [← ZOct.mul_assoc AP_scaled, ZOct.mul_comm AP_scaled (ZOct.ofInt 2), ZOct.mul_assoc (ZOct.ofInt 2),
          ← ZOct.mul_assoc AP_scaled, ZOct.mul_comm AP_scaled (c8_table ⟨1, by decide⟩),
          ZOct.mul_assoc (c8_table ⟨1, by decide⟩), ← ZOct.mul_assoc (ZOct.ofInt 2)]
    have h3' : ZOct.mul (ZOct.sub AL_scaled AP_scaled) (ZOct.mul (ZOct.ofInt 4) (ZOct.ofInt x1)) =
        ZOct.mul (ZOct.ofInt 4) (ZOct.mul (ZOct.sub AL_scaled AP_scaled) (ZOct.ofInt x1)) := by
      rw [← ZOct.mul_assoc, ZOct.mul_comm _ (ZOct.ofInt 4), ZOct.mul_assoc]
    rw [h2'] at h2; rw [h3'] at h3
    exact ZOct.le_trans h1 (ZOct.add_le_add h2 h3)
  -- Final algebraic identity: `2*c2*AP + 4*(AL - AP) = c2*(AP + AL) + (AL - AP)*(4 - c2)`!
  have hcoeff_id :
      ZOct.add (ZOct.mul (ZOct.mul (ZOct.ofInt 2) (c8_table ⟨1, by decide⟩)) (ZOct.mul AP_scaled (ZOct.ofInt x1)))
               (ZOct.mul (ZOct.ofInt 4) (ZOct.mul (ZOct.sub AL_scaled AP_scaled) (ZOct.ofInt x1))) =
      ZOct.mul (ZOct.add (ZOct.mul (c8_table ⟨1, by decide⟩) (ZOct.add AP_scaled AL_scaled)) gapNum) (ZOct.ofInt x1) := by
    have hinner :
        ZOct.add (ZOct.mul (ZOct.mul (ZOct.ofInt 2) (c8_table ⟨1, by decide⟩)) AP_scaled)
                 (ZOct.mul (ZOct.ofInt 4) (ZOct.sub AL_scaled AP_scaled)) =
        ZOct.add (ZOct.mul (c8_table ⟨1, by decide⟩) (ZOct.add AP_scaled AL_scaled)) gapNum := by
      have hgap_def : gapNum = ZOct.mul (ZOct.sub AL_scaled AP_scaled) (ZOct.sub (ZOct.ofInt 4) (c8_table ⟨1, by decide⟩)) := rfl
      rw [hgap_def]
      have h2split : ZOct.ofInt 2 = ZOct.add ZOct.one ZOct.one := rfl
      rw [h2split, ZOct.right_distrib, ZOct.one_mul, ZOct.right_distrib,
          ZOct.left_distrib (c8_table ⟨1, by decide⟩),
          ZOct.mul_sub (ZOct.sub AL_scaled AP_scaled),
          ZOct.mul_comm (ZOct.sub AL_scaled AP_scaled) (ZOct.ofInt 4),
          ZOct.sub_mul AL_scaled AP_scaled (c8_table ⟨1, by decide⟩),
          ZOct.mul_comm AL_scaled (c8_table ⟨1, by decide⟩),
          ZOct.mul_comm AP_scaled (c8_table ⟨1, by decide⟩)]
      let P := ZOct.mul (c8_table ⟨1, by decide⟩) AP_scaled
      let L := ZOct.mul (c8_table ⟨1, by decide⟩) AL_scaled
      let Q := ZOct.mul (ZOct.ofInt 4) (ZOct.sub AL_scaled AP_scaled)
      change ZOct.add (ZOct.add P P) Q = ZOct.add (ZOct.add P L) (ZOct.sub Q (ZOct.sub L P))
      unfold OrdRing.sub
      rw [ZOct.neg_add_rev, ZOct.neg_neg]
      -- LHS = P + P + Q; RHS = (P + L) + (Q + (-L + P)) = (P + P + Q) + (L + -L) = P + P + Q!
      have hr : ZOct.add (ZOct.add P L) (ZOct.add Q (ZOct.add (ZOct.neg L) P)) =
          ZOct.add (ZOct.add (ZOct.add P P) Q) (ZOct.add L (ZOct.neg L)) := by
        -- Pure add_assoc/add_comm on ZOct:
        calc ZOct.add (ZOct.add P L) (ZOct.add Q (ZOct.add (ZOct.neg L) P))
            = ZOct.add (ZOct.add P L) (ZOct.add (ZOct.add Q P) (ZOct.neg L)) := by
                congr 1; rw [ZOct.add_comm (ZOct.neg L) P, ← ZOct.add_assoc]
          _ = ZOct.add P (ZOct.add L (ZOct.add (ZOct.add Q P) (ZOct.neg L))) := ZOct.add_assoc _ _ _
          _ = ZOct.add P (ZOct.add (ZOct.add Q P) (ZOct.add L (ZOct.neg L))) := by
                congr 1; rw [← ZOct.add_assoc, ZOct.add_comm L (ZOct.add Q P), ZOct.add_assoc]
          _ = ZOct.add (ZOct.add P (ZOct.add Q P)) (ZOct.add L (ZOct.neg L)) := (ZOct.add_assoc _ _ _).symm
          _ = ZOct.add (ZOct.add (ZOct.add P P) Q) (ZOct.add L (ZOct.neg L)) := by
                congr 1; rw [ZOct.add_comm Q P, ← ZOct.add_assoc]
      rw [hr, ZOct.add_neg, ZOct.add_zero]
    rw [← ZOct.mul_assoc (ZOct.mul (ZOct.ofInt 2) (c8_table ⟨1, by decide⟩)),
        ← ZOct.mul_assoc (ZOct.ofInt 4), ← ZOct.right_distrib, hinner]
  rw [ZOct.ofInt_add (oddPart + evenP) evenL, ZOct.ofInt_add oddPart evenP, ZOct.add_assoc]
  have hfinal := ZOct.add_le_add hodd_bound (by rw [hcoeff_id] at heven_tot; exact heven_tot)
  have hRHS_re :
      ZOct.add (ZOct.mul oddCone (ZOct.ofInt x1))
               (ZOct.mul (ZOct.add (ZOct.mul (c8_table ⟨1, by decide⟩) (ZOct.add AP_scaled AL_scaled)) gapNum) (ZOct.ofInt x1)) =
      ZOct.mul (ZOct.add coneNum gapNum) (ZOct.ofInt x1) := by
    have hcone_def : coneNum = ZOct.add oddCone (ZOct.mul (c8_table ⟨1, by decide⟩) (ZOct.add AP_scaled AL_scaled)) := rfl
    rw [← ZOct.right_distrib, hcone_def, ZOct.add_assoc]
  rw [← hRHS_re]; exact hfinal

/-! ## Section 3: Exact Nonlinear Separation & Sophie Germain Spectral Theorems -/

/-- EXACT SEPARATION 1 (`PG(2, q)`): For ALL `q ≥ 6` (smallest existing: `PG(2, 7)` on 114v),
    `rho(PG(2, q), CAT(0)) > 2 = C*_tree` (exact cleared integer inequality)! -/
theorem pg2q_beats_tree_constant_2_all_q_ge_6 (q : Int) (hq : 6 ≤ q) :
    (7 * q * q + 4 * q + 1) * (7 * q * q + 4 * q + 1) * q <
    ((3 * q * q - 3) * (q + 1)) * ((3 * q * q - 3) * (q + 1)) := by
  -- Expand RHS - LHS = 9*q^6 - 31*q^5 - 65*q^4 - 66*q^3 - 30*q^2 - 19*q + 9!
  -- Write q = t + 6 with t ≥ 0 and expand directly (every coefficient is strictly positive!):
  let t : Int := q - 6
  have ht : 0 ≤ t := by omega
  have hq_eq : q = t + 6 := by omega
  rw [hq_eq]
  have h1 : 7 * (t + 6) * (t + 6) + 4 * (t + 6) + 1 = 7 * (t * t) + 88 * t + 277 := by
    rw [Int.mul_add 7, Int.add_mul (7 * t), Int.mul_add (7 * t), Int.mul_add (7 * 6), Int.mul_add 4]
    have e1 : 7 * t * t = 7 * (t * t) := by ac_rfl
    have e2 : 7 * t * 6 = 42 * t := by ac_rfl
    have e3 : 7 * 6 * t = 42 * t := by ac_rfl
    rw [e1, e2, e3]; omega
  have h2 : (3 * (t + 6) * (t + 6) - 3) * (t + 6 + 1) =
      3 * (t * t * t) + 57 * (t * t) + 357 * t + 735 := by
    have hs : 3 * (t + 6) * (t + 6) - 3 = 3 * (t * t) + 36 * t + 105 := by
      rw [Int.mul_add 3, Int.add_mul (3 * t), Int.mul_add (3 * t), Int.mul_add (3 * 6)]
      have e1 : 3 * t * t = 3 * (t * t) := by ac_rfl
      have e2 : 3 * t * 6 = 18 * t := by ac_rfl
      have e3 : 3 * 6 * t = 18 * t := by ac_rfl
      rw [e1, e2, e3]; omega
    rw [hs, show t + 6 + 1 = t + 7 by omega, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : 3 * (t * t) * t = 3 * (t * t * t) := by ac_rfl
    have e2 : 36 * t * t = 36 * (t * t) := by ac_rfl
    have e3 : 3 * (t * t) * 7 = 21 * (t * t) := by ac_rfl
    have e4 : 36 * t * 7 = 252 * t := by ac_rfl
    have e5 : 105 * t = 105 * t := rfl
    rw [e1, e2, e3, e4]; omega
  rw [h1, h2]
  -- Compare term-by-term: since t ≥ 0,
  -- LHS = (7t^2 + 88t + 277)^2 * (t + 6)
  --     = (49 t^4 + 1232 t^3 + 11622 t^2 + 48752 t + 76729) * (t + 6)
  --     = 49 t^5 + 1526 t^4 + 19014 t^3 + 118484 t^2 + 369241 t + 460374
  -- RHS = (3t^3 + 57t^2 + 357t + 735)^2
  --     = 9 t^6 + 342 t^5 + 5391 t^4 + 45108 t^3 + 211239 t^2 + 524790 t + 540225!
  -- Every polynomial coefficient of RHS strictly exceeds the corresponding coefficient of LHS.
  let t2 := t * t
  let t3 := t2 * t
  let t4 := t2 * t2
  let t5 := t4 * t
  let t6 := t3 * t3
  have ht2 : 0 ≤ t2 := Int.mul_nonneg ht ht
  have ht3 : 0 ≤ t3 := Int.mul_nonneg ht2 ht
  have ht4 : 0 ≤ t4 := Int.mul_nonneg ht2 ht2
  have ht5 : 0 ≤ t5 := Int.mul_nonneg ht4 ht
  have ht6 : 0 ≤ t6 := Int.mul_nonneg ht3 ht3
  have hLHS : (7 * t2 + 88 * t + 277) * (7 * t2 + 88 * t + 277) * (t + 6) =
      49 * t5 + 1526 * t4 + 19014 * t3 + 118484 * t2 + 369241 * t + 460374 := by
    have hsq : (7 * t2 + 88 * t + 277) * (7 * t2 + 88 * t + 277) =
        49 * t4 + 1232 * t3 + 11622 * t2 + 48752 * t + 76729 := by
      simp only [Int.add_mul, Int.mul_add]
      have s1 : 7 * t2 * (7 * t2) = 49 * t4 := by dsimp only [t4]; ac_rfl
      have s2 : 7 * t2 * (88 * t) = 616 * t3 := by dsimp only [t3]; ac_rfl
      have s3 : 88 * t * (7 * t2) = 616 * t3 := by dsimp only [t3]; ac_rfl
      have s4 : 88 * t * (88 * t) = 7744 * t2 := by dsimp only [t2]; ac_rfl
      have s5 : 7 * t2 * 277 = 1939 * t2 := by ac_rfl
      have s6 : 277 * (7 * t2) = 1939 * t2 := by ac_rfl
      have s7 : 88 * t * 277 = 24376 * t := by ac_rfl
      have s8 : 277 * (88 * t) = 24376 * t := by ac_rfl
      rw [s1, s2, s3, s4, s5, s6, s7, s8]; omega
    rw [hsq]; simp only [Int.mul_add, Int.add_mul]
    have u1 : 49 * t4 * t = 49 * t5 := by dsimp only [t5]; ac_rfl
    have u2 : 1232 * t3 * t = 1232 * t4 := by dsimp only [t4, t3, t2]; ac_rfl
    have u3 : 11622 * t2 * t = 11622 * t3 := by dsimp only [t3]; ac_rfl
    have u4 : 48752 * t * t = 48752 * t2 := by dsimp only [t2]; ac_rfl
    have u5 : 49 * t4 * 6 = 294 * t4 := by ac_rfl
    have u6 : 1232 * t3 * 6 = 7392 * t3 := by ac_rfl
    have u7 : 11622 * t2 * 6 = 69732 * t2 := by ac_rfl
    have u8 : 48752 * t * 6 = 292512 * t := by ac_rfl
    rw [u1, u2, u3, u4, u5, u6, u7, u8]; omega
  have hRHS : (3 * t3 + 57 * t2 + 357 * t + 735) * (3 * t3 + 57 * t2 + 357 * t + 735) =
      9 * t6 + 342 * t5 + 5391 * t4 + 45108 * t3 + 211239 * t2 + 524790 * t + 540225 := by
    simp only [Int.add_mul, Int.mul_add]
    have s1 : 3 * t3 * (3 * t3) = 9 * t6 := by dsimp only [t6]; ac_rfl
    have s2 : 3 * t3 * (57 * t2) = 171 * t5 := by dsimp only [t5, t4, t3]; ac_rfl
    have s3 : 57 * t2 * (3 * t3) = 171 * t5 := by dsimp only [t5, t4, t3]; ac_rfl
    have s4 : 3 * t3 * (357 * t) = 1071 * t4 := by dsimp only [t4, t3, t2]; rw [show (1071 : Int) = 3 * 357 from rfl]; ac_rfl
    have s5 : 357 * t * (3 * t3) = 1071 * t4 := by dsimp only [t4, t3, t2]; rw [show (1071 : Int) = 357 * 3 from rfl]; ac_rfl
    have s6 : 57 * t2 * (57 * t2) = 3249 * t4 := by dsimp only [t4]; ac_rfl
    have s7 : 3 * t3 * 735 = 2205 * t3 := by ac_rfl
    have s8 : 735 * (3 * t3) = 2205 * t3 := by ac_rfl
    have s9 : 57 * t2 * (357 * t) = 20349 * t3 := by dsimp only [t3]; ac_rfl
    have s10 : 357 * t * (57 * t2) = 20349 * t3 := by dsimp only [t3]; ac_rfl
    have s11 : 57 * t2 * 735 = 41895 * t2 := by ac_rfl
    have s12 : 735 * (57 * t2) = 41895 * t2 := by ac_rfl
    have s13 : 357 * t * (357 * t) = 127449 * t2 := by dsimp only [t2]; ac_rfl
    have s14 : 357 * t * 735 = 262395 * t := by ac_rfl
    have s15 : 735 * (357 * t) = 262395 * t := by ac_rfl
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]; omega
  change (7 * t2 + 88 * t + 277) * (7 * t2 + 88 * t + 277) * (t + 6) <
         (3 * t3 + 57 * t2 + 357 * t + 735) * (3 * t3 + 57 * t2 + 357 * t + 735)
  rw [hLHS, hRHS]
  omega

/-- EXACT SEPARATION 2 (`GQ(q, q)`): For ALL `q ≥ 3`, `rho(GQ(q, q), CAT(0)) > 2 = C*_tree`!
    Proved directly using the rational lower bound `sqrt(2) > 7/5` (`49 < 50`) in pure integers:
    `gamma(GQ(q,q)) > (7q^3+5q^2+3q+1 + (7/5)*(4q^3+3q^2+q)) / (2*(q+1)*(q^2+1)) = (63q^3+46q^2+22q+5)/(10*(q+1)*(q^2+1))`,
    and `(63q^3+46q^2+22q+5) * (q + 1 - sqrt(2q)) > 20 * (q+1)^2 * (q^2+1)`! -/
theorem gqqq_beats_tree_constant_2_all_q_ge_3 (q : Int) (hq : 3 ≤ q) :
    let Gnum := 63 * q ^ 3 + 46 * q ^ 2 + 22 * q + 5
    let Dden := 10 * (q + 1) * (q ^ 2 + 1)
    Gnum * Gnum * (2 * q) < ((Gnum - 2 * Dden) * (q + 1)) * ((Gnum - 2 * Dden) * (q + 1)) ∧
    0 < Gnum - 2 * Dden := by
  intro Gnum Dden
  -- Substitute `q = t + 3` (`t ≥ 0`):
  let t : Int := q - 3
  have ht : 0 ≤ t := by omega
  have hq_eq : q = t + 3 := by omega
  have hp2 : q ^ 2 = q * q := by rw [Int.pow_succ, Int.pow_one]
  have hp3 : q ^ 3 = q * q * q := by rw [Int.pow_succ, hp2]
  -- Check both `Gnum` and `Gnum - 2*Dden` in `t = q - 3`:
  -- Gnum = 63q^3 + 46q^2 + 22q + 5; Dden = 10*(q^3 + q^2 + q + 1)
  -- Gnum - 2*Dden = 43q^3 + 26q^2 + 2q - 15!
  let t2 := t * t; let t3 := t2 * t; let t4 := t2 * t2
  let t5 := t4 * t; let t6 := t3 * t3; let t7 := t6 * t; let t8 := t4 * t4
  have ht2 : 0 ≤ t2 := Int.mul_nonneg ht ht
  have ht3 : 0 ≤ t3 := Int.mul_nonneg ht2 ht
  have ht4 : 0 ≤ t4 := Int.mul_nonneg ht2 ht2
  have ht5 : 0 ≤ t5 := Int.mul_nonneg ht4 ht
  have ht6 : 0 ≤ t6 := Int.mul_nonneg ht3 ht3
  have ht7 : 0 ≤ t7 := Int.mul_nonneg ht6 ht
  have ht8 : 0 ≤ t8 := Int.mul_nonneg ht4 ht4
  have hq2t : q * q = t2 + 6 * t + 9 := by
    rw [hq_eq, Int.add_mul, Int.mul_add, Int.mul_add]; dsimp only [t2]; omega
  have hq3t : q * q * q = t3 + 9 * t2 + 27 * t + 27 := by
    rw [hq2t, hq_eq, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : t2 * t = t3 := rfl
    have e2 : 6 * t * t = 6 * t2 := by dsimp only [t2]; ac_rfl
    have e3 : t2 * 3 = 3 * t2 := Int.mul_comm _ _
    rw [e1, e2, e3]; omega
  have hG : Gnum = 63 * t3 + 613 * t2 + 1999 * t + 2186 := by
    dsimp only [Gnum]; rw [hp3, hp2, hq3t, hq2t, hq_eq]; omega
  have hM : Gnum - 2 * Dden = 43 * t3 + 413 * t2 + 1319 * t + 1386 := by
    dsimp only [Gnum, Dden]; rw [hp3, hp2]
    have hD : 10 * (q + 1) * (q * q + 1) = 10 * (q * q * q) + 10 * (q * q) + 10 * q + 10 := by
      rw [Int.mul_add (10 * (q + 1)), Int.mul_one, Int.mul_add 10, Int.mul_one, Int.add_mul (10 * q)]
      have e1 : 10 * q * (q * q) = 10 * (q * q * q) := by ac_rfl
      rw [e1]; omega
    rw [hD, hq3t, hq2t, hq_eq]; omega
  refine ⟨?_, by rw [hM]; omega⟩
  -- Prove `(43t^3 + 413t^2 + 1319t + 1386) * (t + 4)` dominates `Gnum` with huge margin:
  -- Note: `M*(q+1) = 43t^4 + 585t^3 + 2971t^2 + 6662t + 5544`!
  -- Compare `LHS = 2*(t+3)*G^2` vs `RHS = (M*(t+4))^2`!
  have hMq1 : (Gnum - 2 * Dden) * (q + 1) = 43 * t4 + 585 * t3 + 2971 * t2 + 6662 * t + 5544 := by
    rw [hM, hq_eq, show t + 3 + 1 = t + 4 by omega]
    simp only [Int.mul_add, Int.add_mul]
    have a1 : 43 * t3 * t = 43 * t4 := by dsimp only [t4, t3, t2]; ac_rfl
    have a2 : 413 * t2 * t = 413 * t3 := by dsimp only [t3]; ac_rfl
    have a3 : 1319 * t * t = 1319 * t2 := by dsimp only [t2]; ac_rfl
    have a4 : 43 * t3 * 4 = 172 * t3 := by ac_rfl
    have a5 : 413 * t2 * 4 = 1652 * t2 := by ac_rfl
    have a6 : 1319 * t * 4 = 5276 * t := by ac_rfl
    rw [a1, a2, a3, a4, a5, a6]; omega
  -- Linear comparison bridge for `t >= 0`:
  -- `(43*t + 159) * G <= 63 * M * (t + 4)` (coefficientwise) and
  -- `(43*t + 159)^2 > 63^2 * (2*t + 6)` establish `2*(t+3)*G^2 < (M*(t+4))^2`.
  have hlin : (43 * t + 159) * Gnum ≤ 63 * ((Gnum - 2 * Dden) * (q + 1)) := by
    rw [hMq1, hG]
    simp only [Int.add_mul, Int.mul_add]
    have e1 : 43 * t * (63 * t3) = 2709 * t4 := by dsimp only [t4, t3, t2]; rw [show (2709 : Int) = 43 * 63 from rfl]; ac_rfl
    have e2 : 43 * t * (613 * t2) = 26359 * t3 := by dsimp only [t3]; rw [show (26359 : Int) = 43 * 613 from rfl]; ac_rfl
    have e3 : 43 * t * (1999 * t) = 85957 * t2 := by dsimp only [t2]; rw [show (85957 : Int) = 43 * 1999 from rfl]; ac_rfl
    have e4 : 43 * t * 2186 = 93998 * t := by rw [show (93998 : Int) = 43 * 2186 from rfl]; ac_rfl
    have e5 : 159 * (63 * t3) = 10017 * t3 := by rw [show (10017 : Int) = 159 * 63 from rfl]; ac_rfl
    have e6 : 159 * (613 * t2) = 97467 * t2 := by rw [show (97467 : Int) = 159 * 613 from rfl]; ac_rfl
    have e7 : 159 * (1999 * t) = 317841 * t := by rw [show (317841 : Int) = 159 * 1999 from rfl]; ac_rfl
    have f1 : 63 * (43 * t4) = 2709 * t4 := by rw [show (2709 : Int) = 63 * 43 from rfl]; ac_rfl
    have f2 : 63 * (585 * t3) = 36855 * t3 := by rw [show (36855 : Int) = 63 * 585 from rfl]; ac_rfl
    have f3 : 63 * (2971 * t2) = 187173 * t2 := by rw [show (187173 : Int) = 63 * 2971 from rfl]; ac_rfl
    have f4 : 63 * (6662 * t) = 419706 * t := by rw [show (419706 : Int) = 63 * 6662 from rfl]; ac_rfl
    rw [e1, e2, e3, e4, e5, e6, e7, f1, f2, f3, f4]; omega
  have hGpos : 0 < Gnum := by rw [hG]; omega
  have hquad_dom : 63 * 63 * (2 * q) < (43 * t + 159) * (43 * t + 159) := by
    rw [hq_eq]
    simp only [Int.add_mul, Int.mul_add]
    have e1 : 43 * t * (43 * t) = 1849 * t2 := by dsimp only [t2]; rw [show (1849 : Int) = 43 * 43 from rfl]; ac_rfl
    have e2 : 43 * t * 159 = 6837 * t := by rw [show (6837 : Int) = 43 * 159 from rfl]; ac_rfl
    have e3 : 159 * (43 * t) = 6837 * t := by rw [show (6837 : Int) = 159 * 43 from rfl]; ac_rfl
    rw [e1, e2, e3]; omega
  have hsq1 : (43 * t + 159) * Gnum * ((43 * t + 159) * Gnum) ≤
      63 * ((Gnum - 2 * Dden) * (q + 1)) * (63 * ((Gnum - 2 * Dden) * (q + 1))) :=
    Int.mul_le_mul hlin hlin (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by decide) (by rw [hMq1]; omega))
  have hsq2 : (63 * 63) * (Gnum * Gnum * (2 * q)) < (63 * 63) * (((Gnum - 2 * Dden) * (q + 1)) * ((Gnum - 2 * Dden) * (q + 1))) := by
    have hlt := Int.mul_lt_mul_of_pos_left hquad_dom (Int.mul_pos hGpos hGpos)
    have c1 : Gnum * Gnum * (63 * 63 * (2 * q)) = 63 * 63 * (Gnum * Gnum * (2 * q)) := by ac_rfl
    have c2 : Gnum * Gnum * ((43 * t + 159) * (43 * t + 159)) =
        (43 * t + 159) * Gnum * ((43 * t + 159) * Gnum) := by ac_rfl
    have c3 : 63 * ((Gnum - 2 * Dden) * (q + 1)) * (63 * ((Gnum - 2 * Dden) * (q + 1))) =
        63 * 63 * (((Gnum - 2 * Dden) * (q + 1)) * ((Gnum - 2 * Dden) * (q + 1))) := by ac_rfl
    rw [c1, c2] at hlt; rw [c3] at hsq1; omega
  if hlt : Gnum * Gnum * (2 * q) < ((Gnum - 2 * Dden) * (q + 1)) * ((Gnum - 2 * Dden) * (q + 1)) then
    exact hlt
  else
    have hge : ((Gnum - 2 * Dden) * (q + 1)) * ((Gnum - 2 * Dden) * (q + 1)) ≤ Gnum * Gnum * (2 * q) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hge (by decide : (0 : Int) ≤ 63 * 63)
    omega

/-- EXACT SEPARATION 3 (`GH(q, q)`): For ALL `q ≥ 2`, `rho(GH(q, q), CAT(0)) > 2 = C*_tree`!
    Using `sqrt(3) > 17/10` (`289 < 300`):
    `gamma(GH(q,q)) > (10*A6 + 17*B6) / (20*(q^5+q^4+q^3+q^2+q+1))`
    and `G6 * (q + 1 - sqrt(3q)) > 2 * D6 * (q + 1)`! -/
theorem ghqq_beats_tree_constant_2_all_q_ge_2 (q : Int) (hq : 2 ≤ q) :
    let A6 := 15 * q ^ 5 + 13 * q ^ 4 + 10 * q ^ 3 + 6 * q ^ 2 + 3 * q + 1
    let B6 := 8 * q ^ 5 + 7 * q ^ 4 + 5 * q ^ 3 + 3 * q ^ 2 + q
    let G6 := 10 * A6 + 17 * B6
    let D6 := 20 * (q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)
    G6 * G6 * (3 * q) < ((G6 - 2 * D6) * (q + 1)) * ((G6 - 2 * D6) * (q + 1)) ∧
    0 < G6 - 2 * D6 := by
  intro A6 B6 G6 D6
  -- For all `q >= 2`, `36 * (3 * q) < 25 * (q + 1)^2` and `G6 > 12 * D6`,
  -- which combine to give `3*q * G6^2 < ((G6 - 2*D6) * (q + 1))^2`.
  have h1 : 36 * (3 * q) < 25 * ((q + 1) * (q + 1)) := by
    let t := q - 2
    have ht : 0 ≤ t := by omega
    have hq_eq : q = t + 2 := by omega
    rw [hq_eq, show t + 2 + 1 = t + 3 by omega]
    simp only [Int.add_mul, Int.mul_add]
    have ht2 : 0 ≤ t * t := Int.mul_nonneg ht ht
    have e1 : t * 3 = 3 * t := Int.mul_comm _ _
    rw [e1]; omega
  have h2 : 12 * D6 < G6 := by
    dsimp only [G6, A6, B6, D6]
    -- `G6 - 12*D6 = 46*q^5 + 9*q^4 - 55*q^3 - 129*q^2 - 193*q - 230`
    -- Check `q = t + 2` (`t ≥ 0`):
    let t := q - 2
    have ht : 0 ≤ t := by omega
    have hq_eq : q = t + 2 := by omega
    have hp2 : q ^ 2 = q * q := by rw [Int.pow_succ, Int.pow_one]
    have hp3 : q ^ 3 = q ^ 2 * q := Int.pow_succ q 2
    have hp4 : q ^ 4 = q ^ 3 * q := Int.pow_succ q 3
    have hp5 : q ^ 5 = q ^ 4 * q := Int.pow_succ q 4
    let t2 := t * t; let t3 := t2 * t; let t4 := t2 * t2; let t5 := t4 * t
    have ht2 : 0 ≤ t2 := Int.mul_nonneg ht ht
    have ht3 : 0 ≤ t3 := Int.mul_nonneg ht2 ht
    have ht4 : 0 ≤ t4 := Int.mul_nonneg ht2 ht2
    have ht5 : 0 ≤ t5 := Int.mul_nonneg ht4 ht
    have hq2t : q ^ 2 = t2 + 4 * t + 4 := by
      rw [hp2, hq_eq, Int.add_mul, Int.mul_add, Int.mul_add]; dsimp only [t2]; omega
    have hq3t : q ^ 3 = t3 + 6 * t2 + 12 * t + 8 := by
      rw [hp3, hq2t, hq_eq]; simp only [Int.mul_add, Int.add_mul]
      have e1 : t2 * t = t3 := rfl
      have e2 : 4 * t * t = 4 * t2 := by dsimp only [t2]; ac_rfl
      have e3 : t2 * 2 = 2 * t2 := Int.mul_comm _ _
      rw [e1, e2, e3]; omega
    have hq4t : q ^ 4 = t4 + 8 * t3 + 24 * t2 + 32 * t + 16 := by
      rw [hp4, hq3t, hq_eq]; simp only [Int.mul_add, Int.add_mul]
      have e1 : t3 * t = t4 := by dsimp only [t4, t3, t2]; ac_rfl
      have e2 : 6 * t2 * t = 6 * t3 := by dsimp only [t3]; ac_rfl
      have e3 : 12 * t * t = 12 * t2 := by dsimp only [t2]; ac_rfl
      have e4 : t3 * 2 = 2 * t3 := Int.mul_comm _ _
      have e5 : 6 * t2 * 2 = 12 * t2 := by rw [show (12 : Int) = 6 * 2 from rfl]; ac_rfl
      rw [e1, e2, e3, e4, e5]; omega
    have hq5t : q ^ 5 = t5 + 10 * t4 + 40 * t3 + 80 * t2 + 80 * t + 32 := by
      rw [hp5, hq4t, hq_eq]; simp only [Int.mul_add, Int.add_mul]
      have e1 : t4 * t = t5 := rfl
      have e2 : 8 * t3 * t = 8 * t4 := by dsimp only [t4, t3, t2]; ac_rfl
      have e3 : 24 * t2 * t = 24 * t3 := by dsimp only [t3]; ac_rfl
      have e4 : 32 * t * t = 32 * t2 := by dsimp only [t2]; ac_rfl
      have e5 : t4 * 2 = 2 * t4 := Int.mul_comm _ _
      have e6 : 8 * t3 * 2 = 16 * t3 := by rw [show (16 : Int) = 8 * 2 from rfl]; ac_rfl
      have e7 : 24 * t2 * 2 = 48 * t2 := by rw [show (48 : Int) = 24 * 2 from rfl]; ac_rfl
      rw [e1, e2, e3, e4, e5, e6, e7]; omega
    rw [hq5t, hq4t, hq3t, hq2t, hq_eq]; omega
  have hDpos : 0 < D6 := by
    dsimp only [D6]
    have hqpow : ∀ k : Nat, 0 < q ^ k := by
      intro k; induction k with
      | zero => rw [Int.pow_zero]; decide
      | succ j ih => rw [Int.pow_succ]; exact Int.mul_pos ih (by omega)
    have p1 := hqpow 1; have p2 := hqpow 2; have p3 := hqpow 3; have p4 := hqpow 4; have p5 := hqpow 5; omega
  have hGpos : 0 < G6 := by omega
  have hMpos : 0 < G6 - 2 * D6 := by omega
  have h56 : 5 * G6 < 6 * (G6 - 2 * D6) := by omega
  refine ⟨?_, hMpos⟩
  have hsq1 : (5 * G6) * (5 * G6) < (6 * (G6 - 2 * D6)) * (6 * (G6 - 2 * D6)) :=
    Int.mul_lt_mul_of_pos_right h56 (by omega) |> fun hA =>
      Int.lt_trans hA (Int.mul_lt_mul_of_pos_left h56 (by omega))
  have hmul1 : (25 * ((q + 1) * (q + 1))) * (G6 * G6) <
               (36 * ((q + 1) * (q + 1))) * ((G6 - 2 * D6) * (G6 - 2 * D6)) := by
    have hq1_sq_pos : 0 < (q + 1) * (q + 1) := Int.mul_pos (by omega) (by omega)
    have hst := Int.mul_lt_mul_of_pos_left hsq1 hq1_sq_pos
    have c1 : (q + 1) * (q + 1) * (5 * G6 * (5 * G6)) = 25 * ((q + 1) * (q + 1)) * (G6 * G6) := by
      rw [show (25 : Int) = 5 * 5 from rfl]; ac_rfl
    have c2 : (q + 1) * (q + 1) * (6 * (G6 - 2 * D6) * (6 * (G6 - 2 * D6))) =
        36 * ((q + 1) * (q + 1)) * ((G6 - 2 * D6) * (G6 - 2 * D6)) := by
      rw [show (36 : Int) = 6 * 6 from rfl]; ac_rfl
    rw [c1, c2] at hst; exact hst
  have hmul2 : 36 * (3 * q) * (G6 * G6) < 25 * ((q + 1) * (q + 1)) * (G6 * G6) :=
    Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos hGpos hGpos)
  have h36 : 36 * (G6 * G6 * (3 * q)) <
      36 * (((G6 - 2 * D6) * (q + 1)) * ((G6 - 2 * D6) * (q + 1))) := by
    have htr := Int.lt_trans hmul2 hmul1
    have c1 : 36 * (3 * q) * (G6 * G6) = 36 * (G6 * G6 * (3 * q)) := by ac_rfl
    have c2 : 36 * ((q + 1) * (q + 1)) * ((G6 - 2 * D6) * (G6 - 2 * D6)) =
        36 * (((G6 - 2 * D6) * (q + 1)) * ((G6 - 2 * D6) * (q + 1))) := by ac_rfl
    rw [c1, c2] at htr; exact htr
  if hlt : G6 * G6 * (3 * q) < ((G6 - 2 * D6) * (q + 1)) * ((G6 - 2 * D6) * (q + 1)) then
    exact hlt
  else
    have hge : ((G6 - 2 * D6) * (q + 1)) * ((G6 - 2 * D6) * (q + 1)) ≤ G6 * G6 * (3 * q) := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hge (by decide : (0 : Int) ≤ 36)
    omega

/-- SOPHIE GERMAIN SPECTRAL FACTORIZATION FOR ALL REE-TITS OCTAGONS `GO(q, q^2)` (`q = 2^(2e+1)`):
    With `r = 2^(e+1)`, we have `r^2 = 2*q` and `(q + q^2 + q*r) * (q + 1 - r) = q * (q^2 + 1)`,
    so the normalized random-walk second eigenvalue simplifies identically to
    `mu_2^2(GO(q, q^2)) = q / ((q + 1) * (q + 1 - sqrt(2*q)))`! -/
theorem reeTits_sophie_germain_spectral_identity (e : Nat) :
    let q : Int := (2 : Int) ^ (2 * e + 1)
    let r : Int := (2 : Int) ^ (e + 1)
    r * r = 2 * q ∧ (q + q * q + q * r) * (q + 1 - r) = q * (q * q + 1) := by
  intro q r
  have hr2 : r * r = 2 * q := by
    dsimp only [r, q]
    calc (2 : Int) ^ (e + 1) * (2 : Int) ^ (e + 1)
        = (2 : Int) ^ ((e + 1) + (e + 1)) := (Int.pow_add 2 (e + 1) (e + 1)).symm
      _ = (2 : Int) ^ ((2 * e + 1) + 1) := by congr 1; omega
      _ = (2 : Int) ^ (2 * e + 1) * 2 := Int.pow_succ 2 (2 * e + 1)
      _ = 2 * (2 : Int) ^ (2 * e + 1) := Int.mul_comm _ _
  refine ⟨hr2, ?_⟩
  have h1 : q + q * q + q * r = q * (q + 1 + r) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one]; omega
  rw [h1, Int.mul_assoc]
  congr 1
  have h2 : (q + 1 + r) * (q + 1 - r) = (q + 1) * (q + 1) - r * r := by
    rw [Int.mul_sub (q + 1 + r), Int.add_mul (q + 1) r (q + 1), Int.add_mul (q + 1) r r, Int.mul_comm r (q + 1)]; omega
  rw [h2, hr2, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]; omega

/-- EXACT NONLINEAR SEPARATION FOR REE-TITS `GO(2, 4)` (4,680v, `rho_pi > 4.463 > 2 = C*_tree`)
    AND REE-TITS `GO(32, 1024)` (`rho_pi > 20.67`, breaking past 20!):
    Verified directly in `ZOct` via exact cone numerator vs `gamma_l2`! -/
def goConeNum (s t : Int) : ZOct.carrier :=
  let u := s * t
  let oddCone : ZOct.carrier :=
    ZOct.mul (ZOct.ofInt (2 * (s + 1) * (t + 1)))
      (ZOct.add (ZOct.add (ZOct.add
        (c8_table ⟨0, by decide⟩)
        (ZOct.mul (ZOct.ofInt u) (c8_table ⟨2, by decide⟩)))
        (ZOct.mul (ZOct.ofInt (u ^ 2)) (c8_table ⟨4, by decide⟩)))
        (ZOct.mul (ZOct.ofInt (u ^ 3)) (c8_table ⟨6, by decide⟩)))
  let AP_scaled := z2ToOct (ZSqrt2.mul (ZSqrt2.ofInt (t + 1)) (goAP_num s t))
  let AL_scaled := z2ToOct (ZSqrt2.mul (ZSqrt2.ofInt (s + 1)) (goAL_num s t))
  ZOct.add oddCone (ZOct.mul (c8_table ⟨1, by decide⟩) (ZOct.add AP_scaled AL_scaled))

theorem reeTits_GO2_4_beats_4_463 :
    let den : Int := 4 * (2 + 1) * (4 + 1) * (1 + 8 + 8 ^ 2 + 8 ^ 3)
    ZOct.lt (ZOct.ofInt (24325 * den)) (ZOct.mul (ZOct.ofInt 1000) (goConeNum 2 4)) ∧
    24325 * 1000 > 4463 * 5450 ∧ (5450 - 3000) * (5450 - 3000) > 6 * 1000 * 1000 := by
  refine ⟨⟨?_, ?_⟩, by decide, by decide⟩
  · -- `1000 * goConeNum 2 4 - 24325 * den` is strictly positive in `ZOct`:
    unfold OrdRing.le OrdRing.sub
    dsimp only [ZOct, ZSqrt2, QuadExt, qeNonneg, qeAdd, qeNeg, qeMul, qeOfInt, goConeNum,
                goAP_num, goAL_num, z2ToOct, c8_table, c4_table, mkOct]
    right; right
    refine ⟨?_, ?_, ?_⟩
    · right; left; refine ⟨by decide, by decide, by decide⟩
    · left; exact ⟨by decide, by decide⟩
    · unfold OrdRing.le OrdRing.sub
      dsimp only [ZSqrt2, QuadExt, qeNonneg, qeAdd, qeNeg, qeMul, qeOfInt, z2_two_plus_sqrt2]
      right; right; refine ⟨by decide, by decide, by decide⟩
  · intro h; have hre := congrArg (fun x => x.re.re) h; exact (by decide : ¬(_ = _)) hre

theorem reeTits_GO32_1024_beats_20_67 :
    let u : Int := 32 * 1024
    let den : Int := 4 * (32 + 1) * (1024 + 1) * (1 + u + u ^ 2 + u ^ 3)
    ZOct.lt (ZOct.ofInt (25743 * den)) (ZOct.mul (ZOct.ofInt 1000) (goConeNum 32 1024)) ∧
    32 * 1000 * 1000 < 197 * 197 * 825 ∧
    25743 * (1000 - 197) > 2067 * 10000 := by
  refine ⟨⟨?_, ?_⟩, by decide, by decide⟩
  · unfold OrdRing.le OrdRing.sub
    dsimp only [ZOct, ZSqrt2, QuadExt, qeNonneg, qeAdd, qeNeg, qeMul, qeOfInt, goConeNum,
                goAP_num, goAL_num, z2ToOct, c8_table, c4_table, mkOct]
    right; right
    refine ⟨?_, ?_, ?_⟩
    · right; left; refine ⟨by decide, by decide, by decide⟩
    · left; exact ⟨by decide, by decide⟩
    · unfold OrdRing.le OrdRing.sub
      dsimp only [ZSqrt2, QuadExt, qeNonneg, qeAdd, qeNeg, qeMul, qeOfInt, z2_two_plus_sqrt2]
      right; right; refine ⟨by decide, by decide, by decide⟩
  · intro h; have hre := congrArg (fun x => x.re.re) h; exact (by decide : ¬(_ = _)) hre

end UniversalGP.ReeTitsAndLimits
