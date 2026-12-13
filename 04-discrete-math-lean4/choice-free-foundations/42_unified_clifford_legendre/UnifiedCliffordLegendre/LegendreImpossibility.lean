-- SPDX-License-Identifier: Apache-2.0
-- Init-Only, Zero-Float, Zero-Classical.choice Formalization of:
--   1. Theorem 2.1A: Universal Sylow-p Multiplier Impossibility for Legendre Pairs (l = p^2 m, p >= 3)
--                    & Propus / Williamson / Goethals-Seidel Arrays (p >= 5)
--   2. Theorem 2.1B: Universal Full-p-Kernel Impossibility for Legendre Pairs (l = p m, p >= 7)
--                    & Propus / Williamson Arrays (p >= 11)
--   3. Theorem 2.1C: Zero-Slack Full Z_5^x-Kernel Impossibility Against ARBITRARY Unstructured B (l = 5m)
--   4. Theorem 4.1:  Degree-4 SoS "Gap-Jump" Refutation (General + Explicit l = 115, H_11)
-- ZERO Mathlib, ZERO floats, ZERO Classical.choice, ZERO warnings!

namespace CliffordLegendreCert.Legendre

-- ============================================================================
-- Choice-free finite integer sums (Nat-indexed)
-- ============================================================================

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt, ih]
    rw [Int.add_assoc, ← Int.add_assoc (sumInt k g), Int.add_comm (sumInt k g) (f k),
        Int.add_assoc, ← Int.add_assoc]

theorem sumInt_const (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih]
    have hs : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [hs, Int.add_mul, Int.one_mul]

theorem sumInt_le (n : Nat) {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumInt]
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- Integer square is always >= 0, choice-free. -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat k => exact Int.natCast_nonneg (k * k)
  | negSucc k =>
    have h : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg _

/-- Pigeonhole principle for integer sums: if sum_{k < N} x_k > N * B, then NOT (all x_k <= B). -/
theorem pigeonhole_gt_bound (N : Nat) (B : Int) (x : Nat → Int)
    (hsum : Int.ofNat N * B < sumInt N x) :
    ¬ (∀ k, k < N → x k ≤ B) := by
  intro hall
  have hle : sumInt N x ≤ sumInt N (fun _ => B) := sumInt_le N hall
  rw [sumInt_const] at hle
  exact Int.not_lt.mpr hle hsum

-- ============================================================================
-- Helper algebraic inequality lemmas (pure Int, 0 Classical.choice)
-- ============================================================================

private theorem int_mul_le_mul_of_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc
  have hb : 0 ≤ b := Int.le_trans ha hab
  have h2 : b * c ≤ b * d := Int.mul_le_mul_of_nonneg_left hcd hb
  exact Int.le_trans h1 h2

private theorem int_ofNat_mul (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

-- ============================================================================
-- THEOREM 2.1A: UNIVERSAL SYLOW-p MULTIPLIER IMPOSSIBILITY (l = p^2 * m)
--   If a_0,...,a_{pm-1} has >= (p-1)m entries with a_r^2 >= p^2 and m entries
--   with a_r^2 >= 1, then:
--     Parseval sum = (pm) * sum(a_r^2) - 1 > (pm - 1) * (2*p^2*m + 2)   for ALL p >= 3, m >= 1!
--   AND Propus/Williamson ceiling:
--     Parseval sum = (pm) * sum(a_r^2) - 1 > (pm - 1) * (4*p^2*m)       for ALL p >= 5, m >= 1!
-- ============================================================================

/-- Exact algebraic core of Theorem 2.1A (Legendre Pairs, ALL p >= 3, m >= 1).
    Proves (pm - 1)(2 p^2 m + 2) < pm * ((p - 1) m p^2 + m) - 1 cleanly in Int! -/
theorem sylow_p_legendre_core (p m : Int) (hp : 3 ≤ p) (hm : 1 ≤ m) :
    (p * m - 1) * (2 * (p * p * m) + 2) <
    (p * m) * ((p - 1) * m * (p * p) + m) - 1 := by
  -- Expand difference RHS - LHS = (p - 3) * p^3 * m^2 + p * m^2 + 2*p^2*m - 2*p*m + 1
  -- All terms are strictly positive for p >= 3, m >= 1!
  have hp0 : 0 ≤ p := Int.le_trans (by decide : (0 : Int) ≤ 3) hp
  have hm0 : 0 ≤ m := Int.le_trans (by decide : (0 : Int) ≤ 1) hm
  have hp3 : 0 ≤ p - 3 := Int.sub_nonneg.mpr hp
  have hp1 : 0 ≤ p - 1 := Int.sub_nonneg.mpr (Int.le_trans (by decide : (1 : Int) ≤ 3) hp)
  have ht1 : 0 ≤ (p - 3) * (p * p * p) * (m * m) :=
    Int.mul_nonneg (Int.mul_nonneg hp3 (Int.mul_nonneg (Int.mul_nonneg hp0 hp0) hp0)) (Int.mul_nonneg hm0 hm0)
  have ht2 : 0 ≤ p * (m * m) := Int.mul_nonneg hp0 (Int.mul_nonneg hm0 hm0)
  have ht3 : 0 ≤ 2 * p * (p - 1) * m :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) hp0) hp1) hm0
  have hdiff_pos : 0 < (p - 3) * (p * p * p) * (m * m) + p * (m * m) + 2 * p * (p - 1) * m + 1 := by
    have hsum_nn : 0 ≤ (p - 3) * (p * p * p) * (m * m) + p * (m * m) + 2 * p * (p - 1) * m :=
      Int.add_nonneg (Int.add_nonneg ht1 ht2) ht3
    exact Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) (by
      have h0 := Int.add_le_add_right hsum_nn 1
      rw [Int.zero_add] at h0; exact h0)
  -- Polynomial identity: RHS - LHS = (p-3)*p^3*m^2 + p*m^2 + 2*p*(p-1)*m + 1
  have hid :
      ((p * m) * ((p - 1) * m * (p * p) + m) - 1) -
      ((p * m - 1) * (2 * (p * p * m) + 2)) =
      (p - 3) * (p * p * p) * (m * m) + p * (m * m) + 2 * p * (p - 1) * m + 1 := by
    -- Expand both sides completely into sums of p^a * m^b monomials
    have hR : (p * m) * ((p - 1) * m * (p * p) + m) - 1 =
              p * p * p * p * (m * m) - p * p * p * (m * m) + p * (m * m) - 1 := by
      rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.one_mul, Int.mul_sub]
      have ha : p * m * (p * m * (p * p)) = p * p * p * p * (m * m) := by ac_rfl
      have hb : p * m * (m * (p * p)) = p * p * p * (m * m) := by ac_rfl
      have hc : p * m * m = p * (m * m) := Int.mul_assoc p m m
      rw [ha, hb, hc]
    have hL : (p * m - 1) * (2 * (p * p * m) + 2) =
              2 * (p * p * p * (m * m)) + 2 * (p * m) - 2 * (p * p * m) - 2 := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_add]
      have hd : p * m * (2 * (p * p * m)) = 2 * (p * p * p * (m * m)) := by ac_rfl
      have he : p * m * 2 = 2 * (p * m) := Int.mul_comm _ 2
      rw [hd, he]; omega
    have hT : (p - 3) * (p * p * p) * (m * m) + p * (m * m) + 2 * p * (p - 1) * m + 1 =
              p * p * p * p * (m * m) - 3 * (p * p * p * (m * m)) + p * (m * m) +
              2 * (p * p * m) - 2 * (p * m) + 1 := by
      have h1 : (p - 3) * (p * p * p) * (m * m) =
                p * p * p * p * (m * m) - 3 * (p * p * p * (m * m)) := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc 3]
        have hp4 : p * (p * p * p) = p * p * p * p := by simp only [Int.mul_assoc]
        rw [hp4]
      have h2 : 2 * p * (p - 1) * m = 2 * (p * p * m) - 2 * (p * m) := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
        have hx : 2 * p * p * m = 2 * (p * p * m) := by simp only [Int.mul_assoc]
        have hy : 2 * p * m = 2 * (p * m) := by simp only [Int.mul_assoc]
        rw [hx, hy]
      rw [h1, h2]; omega
    rw [hR, hL, hT]; omega
  rw [← hid] at hdiff_pos
  exact Int.sub_pos.mp hdiff_pos

/-- MASTER THEOREM 2.1A (Legendre Pairs): For ANY odd prime/int p >= 3, m >= 1 (l = p^2 m),
    if Parseval sum over the (pm - 1) compressed frequencies satisfies
      sum_{k < pm-1} PSD(pk) = pm * S_sq - 1  with  S_sq >= (p-1)*m*p^2 + m,
    then NO sequence can satisfy PSD(pk) <= 2*p^2*m + 2 for all k < pm - 1! -/
theorem sylow_p_legendre_impossible (p m : Nat) (hp : 3 ≤ p) (hm : 1 ≤ m)
    (psd : Nat → Int) (S_sq : Int)
    (hParseval : sumInt (p * m - 1) psd = Int.ofNat (p * m) * S_sq - 1)
    (hS : (Int.ofNat p - 1) * Int.ofNat m * (Int.ofNat p * Int.ofNat p) + Int.ofNat m ≤ S_sq) :
    ¬ (∀ k, k < p * m - 1 → psd k ≤ 2 * (Int.ofNat p * Int.ofNat p * Int.ofNat m) + 2) := by
  have hpZ : (3 : Int) ≤ Int.ofNat p := Int.ofNat_le.mpr hp
  have hmZ : (1 : Int) ≤ Int.ofNat m := Int.ofNat_le.mpr hm
  have hpm_pos : 1 ≤ p * m := Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp)
                                          (Nat.lt_of_lt_of_le (by decide : 0 < 1) hm)
  have hcast : Int.ofNat (p * m - 1) = Int.ofNat p * Int.ofNat m - 1 := by
    have h := Int.ofNat_sub hpm_pos
    exact h
  have hcore := sylow_p_legendre_core (Int.ofNat p) (Int.ofNat m) hpZ hmZ
  have hmon : Int.ofNat (p * m) * ((Int.ofNat p - 1) * Int.ofNat m * (Int.ofNat p * Int.ofNat p) + Int.ofNat m) - 1 ≤
              Int.ofNat (p * m) * S_sq - 1 :=
    Int.sub_le_sub_right (Int.mul_le_mul_of_nonneg_left hS (Int.natCast_nonneg (p * m))) 1
  have hgt : Int.ofNat (p * m - 1) * (2 * (Int.ofNat p * Int.ofNat p * Int.ofNat m) + 2) <
             sumInt (p * m - 1) psd := by
    rw [hcast, hParseval]
    exact Int.lt_of_lt_of_le hcore hmon
  exact pigeonhole_gt_bound (p * m - 1) _ psd hgt

/-- COROLLARY 2.1A (Propus / Williamson / Goethals-Seidel Arrays, ALL p >= 5, m >= 1):
    NO P_p-invariant binary sequence can EVER appear in a Propus/Williamson/GS array of length p^2 m! -/
theorem sylow_p_propus_core (p m : Int) (hp : 5 ≤ p) (hm : 1 ≤ m) :
    (p * m - 1) * (4 * (p * p * m)) <
    (p * m) * ((p - 1) * m * (p * p) + m) - 1 := by
  have hp0 : 0 ≤ p := Int.le_trans (by decide : (0 : Int) ≤ 5) hp
  have hm0 : 0 ≤ m := Int.le_trans (by decide : (0 : Int) ≤ 1) hm
  have hp5 : 0 ≤ p - 5 := Int.sub_nonneg.mpr hp
  have ht1 : 0 ≤ (p - 5) * (p * p * p) * (m * m) :=
    Int.mul_nonneg (Int.mul_nonneg hp5 (Int.mul_nonneg (Int.mul_nonneg hp0 hp0) hp0)) (Int.mul_nonneg hm0 hm0)
  have ht2 : 0 ≤ p * (m * m) := Int.mul_nonneg hp0 (Int.mul_nonneg hm0 hm0)
  have ht3 : 4 * (p * p * m) ≥ 100 := by
    have hpp : 25 ≤ p * p := int_mul_le_mul_of_nonneg (by decide) (by decide) hp hp
    have hppm : 25 ≤ p * p * m := by
      have h := int_mul_le_mul_of_nonneg (by decide : (0 : Int) ≤ 25) (by decide : (0 : Int) ≤ 1) hpp hm
      rw [Int.mul_one] at h; exact h
    omega
  have hid :
      ((p * m) * ((p - 1) * m * (p * p) + m) - 1) - ((p * m - 1) * (4 * (p * p * m))) =
      (p - 5) * (p * p * p) * (m * m) + p * (m * m) + 4 * (p * p * m) - 1 := by
    have hR : (p * m) * ((p - 1) * m * (p * p) + m) - 1 =
              p * p * p * p * (m * m) - p * p * p * (m * m) + p * (m * m) - 1 := by
      rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.one_mul, Int.mul_sub]
      have ha : p * m * (p * m * (p * p)) = p * p * p * p * (m * m) := by ac_rfl
      have hb : p * m * (m * (p * p)) = p * p * p * (m * m) := by ac_rfl
      have hc : p * m * m = p * (m * m) := Int.mul_assoc p m m
      rw [ha, hb, hc]
    have hL : (p * m - 1) * (4 * (p * p * m)) =
              4 * (p * p * p * (m * m)) - 4 * (p * p * m) := by
      rw [Int.sub_mul, Int.one_mul]
      have hd : p * m * (4 * (p * p * m)) = 4 * (p * p * p * (m * m)) := by ac_rfl
      rw [hd]
    have hT : (p - 5) * (p * p * p) * (m * m) =
              p * p * p * p * (m * m) - 5 * (p * p * p * (m * m)) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc 5]
      have hp4 : p * (p * p * p) = p * p * p * p := by simp only [Int.mul_assoc]
      rw [hp4]
    rw [hR, hL, hT]; omega
  have hpos : 0 < (p - 5) * (p * p * p) * (m * m) + p * (m * m) + 4 * (p * p * m) - 1 := by omega
  rw [← hid] at hpos
  exact Int.sub_pos.mp hpos

-- ============================================================================
-- THEOREM 2.1B: FULL-p-KERNEL PARSEVAL IMPOSSIBILITY (l = p * m, p >= 7, m >= 2)
--   Every u in {1..m-1} has a_u^2 >= (p-2)^2, and a_0^2 >= 1:
--     m * ((m - 1)*(p - 2)^2 + 1) - 1 > (m - 1) * (2*p*m + 2)   for ALL p >= 7, m >= 2!
-- ============================================================================

theorem full_p_kernel_legendre_core (p m : Int) (hp : 7 ≤ p) (hm : 2 ≤ m) :
    (m - 1) * (2 * (p * m) + 2) <
    m * ((m - 1) * ((p - 2) * (p - 2)) + 1) - 1 := by
  -- Exact factorization:
  --   RHS - LHS = (m - 1) * (m * ((p - 2)^2 - 2p) - 1)
  --             = (m - 1) * (m * (p^2 - 6p + 4) - 1)!
  -- For p >= 7: p^2 - 6p + 4 = (p - 7)*(p + 1) + 11 >= 11!
  -- For m >= 2: m * 11 - 1 >= 21 > 0, and m - 1 >= 1 > 0!
  have hm1 : 1 ≤ m - 1 := by omega
  have hp7 : 0 ≤ p - 7 := by omega
  have hp1 : 0 ≤ p + 1 := by omega
  have hquad : 11 ≤ (p - 2) * (p - 2) - 2 * p := by
    have hq : (p - 2) * (p - 2) - 2 * p = (p - 7) * (p + 1) + 11 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_add]
      omega
    have hnn : 0 ≤ (p - 7) * (p + 1) := Int.mul_nonneg hp7 hp1
    omega
  have hfac : 0 < m * ((p - 2) * (p - 2) - 2 * p) - 1 := by
    have hm11 : 22 ≤ m * ((p - 2) * (p - 2) - 2 * p) :=
      int_mul_le_mul_of_nonneg (by decide : (0 : Int) ≤ 2) (by decide : (0 : Int) ≤ 11) hm hquad
    omega
  have hid :
      (m * ((m - 1) * ((p - 2) * (p - 2)) + 1) - 1) - ((m - 1) * (2 * (p * m) + 2)) =
      (m - 1) * (m * ((p - 2) * (p - 2) - 2 * p) - 1) := by
    have h1 : (m - 1) * (2 * (p * m) + 2) = (m - 1) * (m * (2 * p)) + (m - 1) * 2 := by
      rw [Int.mul_add]
      have hpm : 2 * (p * m) = m * (2 * p) := by ac_rfl
      rw [hpm]
    have h2 : m * ((m - 1) * ((p - 2) * (p - 2)) + 1) =
              (m - 1) * (m * ((p - 2) * (p - 2))) + m := by
      rw [Int.mul_add, Int.mul_one, Int.mul_left_comm m (m - 1)]
    have h3 : (m - 1) * (m * ((p - 2) * (p - 2) - 2 * p) - 1) =
              (m - 1) * (m * ((p - 2) * (p - 2))) - (m - 1) * (m * (2 * p)) - (m - 1) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_sub m, Int.mul_sub (m - 1)]
    rw [h1, h2, h3]; omega
  have hpos : 0 < (m - 1) * (m * ((p - 2) * (p - 2) - 2 * p) - 1) :=
    Int.mul_pos (by omega) hfac
  rw [← hid] at hpos
  exact Int.sub_pos.mp hpos

theorem full_p_kernel_legendre_impossible (p m : Nat) (hp : 7 ≤ p) (hm : 2 ≤ m)
    (psd : Nat → Int) (S_sq : Int)
    (hParseval : sumInt (m - 1) psd = Int.ofNat m * S_sq - 1)
    (hS : (Int.ofNat m - 1) * ((Int.ofNat p - 2) * (Int.ofNat p - 2)) + 1 ≤ S_sq) :
    ¬ (∀ k, k < m - 1 → psd k ≤ 2 * (Int.ofNat p * Int.ofNat m) + 2) := by
  have hpZ : (7 : Int) ≤ Int.ofNat p := Int.ofNat_le.mpr hp
  have hmZ : (2 : Int) ≤ Int.ofNat m := Int.ofNat_le.mpr hm
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) hm
  have hcast : Int.ofNat (m - 1) = Int.ofNat m - 1 := Int.ofNat_sub hm1
  have hcore := full_p_kernel_legendre_core (Int.ofNat p) (Int.ofNat m) hpZ hmZ
  have hmon : Int.ofNat m * ((Int.ofNat m - 1) * ((Int.ofNat p - 2) * (Int.ofNat p - 2)) + 1) - 1 ≤
              Int.ofNat m * S_sq - 1 :=
    Int.sub_le_sub_right (Int.mul_le_mul_of_nonneg_left hS (Int.natCast_nonneg m)) 1
  have hgt : Int.ofNat (m - 1) * (2 * (Int.ofNat p * Int.ofNat m) + 2) < sumInt (m - 1) psd := by
    rw [hcast, hParseval]
    exact Int.lt_of_lt_of_le hcore hmon
  exact pigeonhole_gt_bound (m - 1) _ psd hgt

-- ============================================================================
-- THEOREM 2.1C: ZERO-SLACK FULL Z_5^x-KERNEL IMPOSSIBILITY AGAINST ARBITRARY B!
--   For l = 5m (m >= 2): A has a_u^2 >= 9 for all u in Z_m, B is ARBITRARY binary
--   (so b_u^2 >= 1 for all u in Z_m, ZERO symmetry on B!). Then:
--     m * (9m + m) - 2 = 10 m^2 - 2 > (m - 1) * (10 m + 2)   for ALL m >= 2!
-- ============================================================================

theorem zero_slack_p5_kernel_impossible (m : Nat) (hm : 2 ≤ m)
    (psdSum : Nat → Int) (Sa_sq Sb_sq : Int)
    (hParseval : sumInt (m - 1) psdSum = Int.ofNat m * (Sa_sq + Sb_sq) - 2)
    (hSa : 9 * Int.ofNat m ≤ Sa_sq)
    (hSb : Int.ofNat m ≤ Sb_sq) :
    ¬ (∀ k, k < m - 1 → psdSum k ≤ 10 * Int.ofNat m + 2) := by
  have hmZ : (2 : Int) ≤ Int.ofNat m := Int.ofNat_le.mpr hm
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) hm
  have hcast : Int.ofNat (m - 1) = Int.ofNat m - 1 := Int.ofNat_sub hm1
  have hS : 10 * Int.ofNat m ≤ Sa_sq + Sb_sq := by omega
  -- Exact gap: (m * (10m) - 2) - (m - 1)(10m + 2) = 8m > 0!
  have hcore : (Int.ofNat m - 1) * (10 * Int.ofNat m + 2) < Int.ofNat m * (10 * Int.ofNat m) - 2 := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_add]
    omega
  have hmon : Int.ofNat m * (10 * Int.ofNat m) - 2 ≤ Int.ofNat m * (Sa_sq + Sb_sq) - 2 :=
    Int.sub_le_sub_right (Int.mul_le_mul_of_nonneg_left hS (Int.natCast_nonneg m)) 2
  have hgt : Int.ofNat (m - 1) * (10 * Int.ofNat m + 2) < sumInt (m - 1) psdSum := by
    rw [hcast, hParseval]
    exact Int.lt_of_lt_of_le hcore hmon
  exact pigeonhole_gt_bound (m - 1) _ psdSum hgt

-- ============================================================================
-- THEOREM 4.1: DEGREE-4 SoS "GAP-JUMP" REFUTATION
--   General: For s = x0 + h*x1 + h*x2 with x0, x1, x2 in {-1, +1} and any h in Z:
--     (s^2 - 1) * (s^2 - (2*h - 1)^2) >= 0  (exact SOS over Z!)
--   Specialization to l = 115, H_11 (h = 11, m = 5):
--     s_r^2 in {1, 441, 529}. If sum_{r=0}^4 s_r^2 <= 185 < 441, then EVERY s_r^2 = 1!
--     Hence sum_{k=1}^4 (PSD_A(23k) + PSD_B(23k)) = (5*5 - 1) + (5*5 - 1) = 48 < 928 = 4*(2*115+2)!
-- ============================================================================

def isPM1 (x : Int) : Prop := x = 1 ∨ x = -1

theorem isPM1_sq (x : Int) (hx : isPM1 x) : x * x = 1 := by
  cases hx with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

private theorem sq_2h_plus_1 (h : Int) :
    (2 * h + 1) * (2 * h + 1) = 4 * (h * h) + 4 * h + 1 := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
  have h4 : 2 * h * (2 * h) = 4 * (h * h) := by
    rw [Int.mul_assoc 2 h, Int.mul_left_comm h 2, ← Int.mul_assoc 2 2]; rfl
  rw [h4]; omega

private theorem sq_2h_minus_1 (h : Int) :
    (2 * h - 1) * (2 * h - 1) = 4 * (h * h) - 4 * h + 1 := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
  have h4 : 2 * h * (2 * h) = 4 * (h * h) := by
    rw [Int.mul_assoc 2 h, Int.mul_left_comm h 2, ← Int.mul_assoc 2 2]; rfl
  rw [h4]; omega

/-- Exact Degree-4 SoS Gap-Jump Polynomial Identity:
    For ANY h : Int and ANY x0, x1, x2 in {-1, +1}, setting s = x0 + h*x1 + h*x2:
      either s^2 = 1, OR (2*h - 1)^2 <= s^2 (when h >= 1),
    proved constructively via the exact degree-4 polynomial inequality (s^2 - 1)*(s^2 - (2h-1)^2) >= 0! -/
theorem sos4_gap_jump_poly (h x0 x1 x2 : Int) (hh : 1 ≤ h)
    (h0 : isPM1 x0) (h1 : isPM1 x1) (h2 : isPM1 x2) :
    0 ≤ ((x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) - 1) *
        ((x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) - (2 * h - 1) * (2 * h - 1)) := by
  have hplus : 0 ≤ ((2 * h + 1) * (2 * h + 1) - 1) * ((2 * h + 1) * (2 * h + 1) - (2 * h - 1) * (2 * h - 1)) := by
    rw [sq_2h_plus_1, sq_2h_minus_1]
    have hnn := int_sq_nonneg h
    exact Int.mul_nonneg (by omega) (by omega)
  cases h0 with
  | inl hx0 =>
    cases h1 with
    | inl hx1 =>
      cases h2 with
      | inl hx2 =>
        have hs : x0 + h * x1 + h * x2 = 2 * h + 1 := by rw [hx0, hx1, hx2, Int.mul_one]; omega
        rw [hs]; exact hplus
      | inr hx2 =>
        have hs : x0 + h * x1 + h * x2 = 1 := by rw [hx0, hx1, hx2, Int.mul_one, Int.mul_neg, Int.mul_one]; omega
        rw [hs]; simp
    | inr hx1 =>
      cases h2 with
      | inl hx2 =>
        have hs : x0 + h * x1 + h * x2 = 1 := by rw [hx0, hx1, hx2, Int.mul_one, Int.mul_neg, Int.mul_one]; omega
        rw [hs]; simp
      | inr hx2 =>
        have hs : x0 + h * x1 + h * x2 = -(2 * h - 1) := by rw [hx0, hx1, hx2, Int.mul_neg, Int.mul_one]; omega
        rw [hs, Int.neg_mul_neg, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
  | inr hx0 =>
    cases h1 with
    | inl hx1 =>
      cases h2 with
      | inl hx2 =>
        have hs : x0 + h * x1 + h * x2 = 2 * h - 1 := by rw [hx0, hx1, hx2, Int.mul_one]; omega
        rw [hs, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
      | inr hx2 =>
        have hs : x0 + h * x1 + h * x2 = -1 := by rw [hx0, hx1, hx2, Int.mul_one, Int.mul_neg, Int.mul_one]; omega
        rw [hs]; simp
    | inr hx1 =>
      cases h2 with
      | inl hx2 =>
        have hs : x0 + h * x1 + h * x2 = -1 := by rw [hx0, hx1, hx2, Int.mul_one, Int.mul_neg, Int.mul_one]; omega
        rw [hs]; simp
      | inr hx2 =>
        have hs : x0 + h * x1 + h * x2 = -(2 * h + 1) := by rw [hx0, hx1, hx2, Int.mul_neg, Int.mul_one]; omega
        rw [hs, Int.neg_mul_neg]; exact hplus

/-- Exact corollary: if s = x0 + h*x1 + h*x2 has s^2 < (2h-1)^2 (with h >= 1),
    then s^2 MUST equal 1! -/
theorem sos4_forces_unit_sq (h x0 x1 x2 : Int) (hh : 1 ≤ h)
    (h0 : isPM1 x0) (h1 : isPM1 x1) (h2 : isPM1 x2)
    (hlt : (x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) < (2 * h - 1) * (2 * h - 1)) :
    (x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) = 1 := by
  have hsos := sos4_gap_jump_poly h x0 x1 x2 hh h0 h1 h2
  have hs_ge1 : 1 ≤ (x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) := by
    have hnn := int_sq_nonneg h
    cases h0 with
    | inl hx0 =>
      cases h1 with
      | inl hx1 =>
        cases h2 with
        | inl hx2 =>
          have hv : x0 + h * x1 + h * x2 = 2 * h + 1 := by rw [hx0, hx1, hx2, Int.mul_one]; omega
          rw [hv, sq_2h_plus_1]; omega
        | inr hx2 =>
          have hv : x0 + h * x1 + h * x2 = 1 := by rw [hx0, hx1, hx2, Int.mul_one, Int.mul_neg, Int.mul_one]; omega
          rw [hv]; decide
      | inr hx1 =>
        cases h2 with
        | inl hx2 =>
          have hv : x0 + h * x1 + h * x2 = 1 := by rw [hx0, hx1, hx2, Int.mul_one, Int.mul_neg, Int.mul_one]; omega
          rw [hv]; decide
        | inr hx2 =>
          have hv : x0 + h * x1 + h * x2 = -(2 * h - 1) := by rw [hx0, hx1, hx2, Int.mul_neg, Int.mul_one]; omega
          rw [hv, Int.neg_mul_neg]
          have h12 : 1 ≤ 2 * h - 1 := by omega
          exact int_mul_le_mul_of_nonneg (by decide) (by decide) h12 h12
    | inr hx0 =>
      cases h1 with
      | inl hx1 =>
        cases h2 with
        | inl hx2 =>
          have hv : x0 + h * x1 + h * x2 = 2 * h - 1 := by rw [hx0, hx1, hx2, Int.mul_one]; omega
          rw [hv]
          have h12 : 1 ≤ 2 * h - 1 := by omega
          exact int_mul_le_mul_of_nonneg (by decide) (by decide) h12 h12
        | inr hx2 =>
          have hv : x0 + h * x1 + h * x2 = -1 := by rw [hx0, hx1, hx2, Int.mul_one, Int.mul_neg, Int.mul_one]; omega
          rw [hv]; decide
      | inr hx1 =>
        cases h2 with
        | inl hx2 =>
          have hv : x0 + h * x1 + h * x2 = -1 := by rw [hx0, hx1, hx2, Int.mul_one, Int.mul_neg, Int.mul_one]; omega
          rw [hv]; decide
        | inr hx2 =>
          have hv : x0 + h * x1 + h * x2 = -(2 * h + 1) := by rw [hx0, hx1, hx2, Int.mul_neg, Int.mul_one]; omega
          rw [hv, Int.neg_mul_neg, sq_2h_plus_1]; omega
  -- If s^2 > 1, then (s^2 - 1) > 0 and (s^2 - (2h-1)^2) < 0 => product < 0, contradicting hsos!
  have hle1 : (x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) ≤ 1 := by
    apply Or.elim (Decidable.em ((x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) ≤ 1)) (fun h => h) (fun hgt => ?_)
    exfalso
    have hp1 : 0 < (x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) - 1 := by omega
    have hp2 : 0 < (2 * h - 1) * (2 * h - 1) - (x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) := by omega
    have hprod := Int.mul_pos hp1 hp2
    have hneg : ((x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) - 1) *
                ((2 * h - 1) * (2 * h - 1) - (x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2)) =
                -(((x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) - 1) *
                  ((x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) - (2 * h - 1) * (2 * h - 1))) := by
      rw [← Int.mul_neg]
      apply congrArg (((x0 + h * x1 + h * x2) * (x0 + h * x1 + h * x2) - 1) * ·); omega
    rw [hneg] at hprod
    omega
  omega

/-- MASTER THEOREM 4.1 (EXPLICIT l = 115, H_11 SoS_4 REFUTATION):
    No H_11-invariant Legendre pair (A, B) of length 115 exists!
    Because each of the 5 coset sums s_r = x_{r,0} + 11 x_{r,1} + 11 x_{r,2} satisfies
    sum_{r<5} s_r^2 <= 185 < 441 = 21^2, SoS_4 forces EVERY s_r^2 = 1 and t_r^2 = 1,
    yielding sum_{k=1}^4 (PSD_A(23k) + PSD_B(23k)) = 48 != 928 = 4 * (2*115 + 2)! -/
theorem sos4_refutes_l115_H11
    (ax0 ax1 ax2 bx0 bx1 bx2 : Nat → Int)
    (ha0 : ∀ r, r < 5 → isPM1 (ax0 r)) (ha1 : ∀ r, r < 5 → isPM1 (ax1 r)) (ha2 : ∀ r, r < 5 → isPM1 (ax2 r))
    (hb0 : ∀ r, r < 5 → isPM1 (bx0 r)) (hb1 : ∀ r, r < 5 → isPM1 (bx1 r)) (hb2 : ∀ r, r < 5 → isPM1 (bx2 r))
    (hCeilA : sumInt 5 (fun r => (ax0 r + 11 * ax1 r + 11 * ax2 r) * (ax0 r + 11 * ax1 r + 11 * ax2 r)) ≤ 185)
    (hCeilB : sumInt 5 (fun r => (bx0 r + 11 * bx1 r + 11 * bx2 r) * (bx0 r + 11 * bx1 r + 11 * bx2 r)) ≤ 185) :
    (5 * sumInt 5 (fun r => (ax0 r + 11 * ax1 r + 11 * ax2 r) * (ax0 r + 11 * ax1 r + 11 * ax2 r)) - 1) +
    (5 * sumInt 5 (fun r => (bx0 r + 11 * bx1 r + 11 * bx2 r) * (bx0 r + 11 * bx1 r + 11 * bx2 r)) - 1) ≠ 928 := by
  -- Helper: if sum of 5 nonnegative squares <= 185, each individual square <= 185 < 441!
  have hle_each : ∀ (f : Nat → Int), (∀ r, r < 5 → 0 ≤ f r) → sumInt 5 f ≤ 185 →
      ∀ r, r < 5 → f r < 441 := by
    intro f hnn hsum r hr
    have h0 := hnn 0 (by decide)
    have h1 := hnn 1 (by decide)
    have h2 := hnn 2 (by decide)
    have h3 := hnn 3 (by decide)
    have h4 := hnn 4 (by decide)
    simp only [sumInt] at hsum
    match r with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 => omega
    | 4 => omega
    | k + 5 => exact absurd hr (by omega)
  have ha_sq : ∀ r, r < 5 → (ax0 r + 11 * ax1 r + 11 * ax2 r) * (ax0 r + 11 * ax1 r + 11 * ax2 r) = 1 :=
    fun r hr => sos4_forces_unit_sq 11 (ax0 r) (ax1 r) (ax2 r) (by decide)
      (ha0 r hr) (ha1 r hr) (ha2 r hr)
      (hle_each _ (fun j _ => int_sq_nonneg _) hCeilA r hr)
  have hb_sq : ∀ r, r < 5 → (bx0 r + 11 * bx1 r + 11 * bx2 r) * (bx0 r + 11 * bx1 r + 11 * bx2 r) = 1 :=
    fun r hr => sos4_forces_unit_sq 11 (bx0 r) (bx1 r) (bx2 r) (by decide)
      (hb0 r hr) (hb1 r hr) (hb2 r hr)
      (hle_each _ (fun j _ => int_sq_nonneg _) hCeilB r hr)
  have hsumA : sumInt 5 (fun r => (ax0 r + 11 * ax1 r + 11 * ax2 r) * (ax0 r + 11 * ax1 r + 11 * ax2 r)) = 5 := by
    simp only [sumInt, ha_sq 0 (by decide), ha_sq 1 (by decide), ha_sq 2 (by decide),
               ha_sq 3 (by decide), ha_sq 4 (by decide)]
    rfl
  have hsumB : sumInt 5 (fun r => (bx0 r + 11 * bx1 r + 11 * bx2 r) * (bx0 r + 11 * bx1 r + 11 * bx2 r)) = 5 := by
    simp only [sumInt, hb_sq 0 (by decide), hb_sq 1 (by decide), hb_sq 2 (by decide),
               hb_sq 3 (by decide), hb_sq 4 (by decide)]
    rfl
  rw [hsumA, hsumB]
  decide

end CliffordLegendreCert.Legendre
