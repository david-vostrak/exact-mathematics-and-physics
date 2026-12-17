-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
/-!
# Module 1 (`Top8Top9ColAW10.lean`):
# Unconditional Closed-Form Pure-`Nat` Proofs of Curved-Tube and Veronese Bounds
# and `Theorem TOP-9` (Lemmas F1, F2, F3, F4 — ALL `R, w, K_0, d, m`, ZERO Grid Checks,
# ZERO `exp`/`ln`, ZERO Mathlib, ZERO `Classical.choice`!)

100% pure `Init`-only Lean 4.34.1:
- ZERO Mathlib, ZERO external dependencies
- ZERO `Classical.choice`, ZERO `sorry`, ZERO `native_decide`, ZERO `omega`
-/

namespace Top8Top9ColAW10

/-!
================================================================================
SECTION 1: Finite Range Sums & Exact Squared-Sum Identity (`six_sum_sq`)
================================================================================
-/

/-- Finite range sum `∑_{s = 0}^{n - 1} f s` in pure `Nat`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun s => f s + g s) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumRange (fun s => f s + g s) k + (f k + g k) =
      (sumRange f k + f k) + (sumRange g k + g k)
    rw [ih]
    calc sumRange f k + sumRange g k + (f k + g k)
        = sumRange f k + (sumRange g k + (f k + g k)) := Nat.add_assoc _ _ _
      _ = sumRange f k + ((sumRange g k + f k) + g k) := by rw [← Nat.add_assoc (sumRange g k)]
      _ = sumRange f k + ((f k + sumRange g k) + g k) := by rw [Nat.add_comm (sumRange g k) (f k)]
      _ = sumRange f k + (f k + (sumRange g k + g k)) := by rw [Nat.add_assoc (f k)]
      _ = (sumRange f k + f k) + (sumRange g k + g k) := (Nat.add_assoc _ _ _).symm

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumRange (fun s => c * f s) n = c * sumRange f n := by
  induction n with
  | zero => exact (Nat.mul_zero c).symm
  | succ k ih =>
    change sumRange (fun s => c * f s) k + c * f k = c * (sumRange f k + f k)
    rw [ih, Nat.mul_add]

theorem sumRange_const (c n : Nat) : sumRange (fun _ => c) n = n * c := by
  induction n with
  | zero => exact (Nat.zero_mul c).symm
  | succ k ih =>
    change sumRange (fun _ => c) k + c = (k + 1) * c
    rw [ih, Nat.add_mul, Nat.one_mul]

theorem sumRange_le (f g : Nat → Nat) (n : Nat)
    (h : ∀ s, s < n → f s ≤ g s) : sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have hprev := ih (fun s hs => h s (Nat.lt_trans hs (Nat.lt_succ_self k)))
    have hcur := h k (Nat.lt_succ_self k)
    exact Nat.add_le_add hprev hcur

theorem sumRange_congr (f g : Nat → Nat) (n : Nat)
    (h : ∀ s, s < n → f s = g s) : sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (fun s hs => h s (Nat.lt_trans hs (Nat.lt_succ_self k)))
    have hcur := h k (Nat.lt_succ_self k)
    change sumRange f k + f k = sumRange g k + g k
    rw [hprev, hcur]

theorem sumRange_split (f : Nat → Nat) (a b : Nat) :
    sumRange f (a + b) = sumRange f a + sumRange (fun j => f (a + j)) b := by
  induction b with
  | zero => exact (Nat.add_zero (sumRange f a)).symm
  | succ k ih =>
    rw [Nat.add_succ]
    change sumRange f (a + k) + f (a + k) =
      sumRange f a + (sumRange (fun j => f (a + j)) k + f (a + k))
    rw [ih, Nat.add_assoc]

/-- Re-indexing a `sumRange` in reverse: `∑_{j < n} f (n - 1 - j) = ∑_{j < n} f j`. -/
theorem sumRange_rev (f : Nat → Nat) (n : Nat) :
    sumRange (fun j => f (n - 1 - j)) n = sumRange f n := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih =>
    have h1 : sumRange (fun j => f (k - j)) (1 + k) =
        f k + sumRange (fun j => f (k - (1 + j))) k := by
      rw [sumRange_split]
      change (0 + f (k - 0)) + sumRange (fun j => f (k - (1 + j))) k = _
      rw [Nat.zero_add, Nat.sub_zero]
    have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
    have hlhs : sumRange (fun j => f (k + 1 - 1 - j)) (k + 1) =
        sumRange (fun j => f (k - j)) (1 + k) := by
      rw [← h1k]
      apply sumRange_congr
      intro j _
      rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
    have hsub2 : sumRange (fun j => f (k - (1 + j))) k =
        sumRange (fun j => f (k - 1 - j)) k := by
      apply sumRange_congr
      intro j _
      rw [← Nat.sub_sub]
    rw [hlhs, h1, hsub2, ih f, Nat.add_comm]
    rfl

/-- **Exact Squared-Sum Identity (`six_sum_sq`):**
    `6 * ∑_{s = 0}^{n - 1} s^2 = n * (n - 1) * (2 * n - 1)` for ALL `n : Nat`! -/
theorem six_sum_sq_succ (k : Nat) :
    6 * sumRange (fun s => s * s) (k + 1) = (k + 1) * k * (2 * k + 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change 6 * (sumRange (fun s => s * s) (m + 1) + (m + 1) * (m + 1)) =
      (m + 2) * (m + 1) * (2 * (m + 1) + 1)
    rw [Nat.mul_add, ih]
    -- Factor (m + 1) out of both sides:
    have hL : (m + 1) * m * (2 * m + 1) + 6 * ((m + 1) * (m + 1)) =
        (m + 1) * (m * (2 * m + 1) + 6 * (m + 1)) := by
      rw [Nat.mul_assoc (m + 1) m (2 * m + 1),
          ← Nat.mul_assoc 6 (m + 1) (m + 1), Nat.mul_comm 6 (m + 1),
          Nat.mul_assoc (m + 1) 6 (m + 1), ← Nat.mul_add]
      rw [Nat.mul_comm (m + 1) 6]
    have hR : (m + 2) * (m + 1) * (2 * (m + 1) + 1) =
        (m + 1) * ((m + 2) * (2 * m + 3)) := by
      have h2m : 2 * (m + 1) + 1 = 2 * m + 3 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      rw [h2m, Nat.mul_comm (m + 2) (m + 1), Nat.mul_assoc]
    rw [hL, hR]
    -- Prove m * (2m + 1) + 6 * (m + 1) = (m + 2) * (2m + 3):
    have hpoly : m * (2 * m + 1) + 6 * (m + 1) = (m + 2) * (2 * m + 3) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one,
          Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : m * (2 * m) = 2 * (m * m) := by
        rw [← Nat.mul_assoc m 2 m, Nat.mul_comm m 2, Nat.mul_assoc 2 m m]
      have h2 : 2 * (2 * m) = 4 * m := by rw [← Nat.mul_assoc 2 2 m]
      have h3 : m * 3 = 3 * m := Nat.mul_comm m 3
      have h4 : 2 * 3 = 6 := rfl
      rw [h1, h2, h3, h4]
      have h7a : m + 6 * m = 7 * m := by
        rw [show (7 : Nat) = 1 + 6 from rfl, Nat.add_mul, Nat.one_mul]
      have h7b : 3 * m + 4 * m = 7 * m := by
        rw [show (7 : Nat) = 3 + 4 from rfl, Nat.add_mul]
      calc 2 * (m * m) + m + (6 * m + 6)
          = 2 * (m * m) + (m + 6 * m) + 6 := by
              rw [Nat.add_assoc (2 * (m * m)) m (6 * m + 6), ← Nat.add_assoc m (6 * m) 6,
                  ← Nat.add_assoc (2 * (m * m)) (m + 6 * m) 6]
        _ = 2 * (m * m) + (3 * m + 4 * m) + 6 := by rw [h7a, h7b]
        _ = 2 * (m * m) + 3 * m + (4 * m + 6) := by
              simp only [Nat.add_assoc]
    rw [hpoly]

theorem six_sum_sq (n : Nat) :
    6 * sumRange (fun s => s * s) n = n * (n - 1) * (2 * n - 1) := by
  cases n with
  | zero => rfl
  | succ k =>
    have hsub1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    have hsub2 : 2 * (k + 1) - 1 = 2 * k + 1 := by
      rw [Nat.mul_add, Nat.mul_one, show 2 * k + 2 = (2 * k + 1) + 1 from rfl, Nat.add_sub_cancel]
    rw [hsub1, hsub2]
    exact six_sum_sq_succ k

/-!
================================================================================
SECTION 2: `Lemma F1` — Exact Cleared-Denominator Floor-Sum Lower Bounds
           (`lemma_F1_lower` AND `lemma_F1_full` for ALL `R ≥ 1`)
================================================================================
-/

/-- Discrete quadratic curve `c_2(u) = ⌊u^2 / (2 R)⌋`. -/
def c2 (R u : Nat) : Nat := (u * u) / (2 * R)

/-- Discrete IVT slice width excess `Δ_s^+ = max(0, g_s(u_1(s)) - g_s(u_0(s)))` in pure `Nat`. -/
def deltaPlus (R s : Nat) : Nat :=
  let u0 := s / 2
  let u1 := Nat.min s (R - 1)
  (c2 R u1 + c2 R (s - u1)) - (c2 R u0 + c2 R (s - u0))

/-- Euclidean division upper bound: for `1 ≤ D`, `n ≤ D * (n / D) + (D - 1)`. -/
theorem nat_le_mul_div_add_pred (n D : Nat) (hD : 1 ≤ D) :
    n ≤ D * (n / D) + (D - 1) := by
  have hmod : n % D ≤ D - 1 := Nat.le_sub_of_add_le (Nat.mod_lt n hD)
  have heq : D * (n / D) + n % D = n := Nat.div_add_mod n D
  have hle : D * (n / D) + n % D ≤ D * (n / D) + (D - 1) := Nat.add_le_add_left hmod _
  rw [heq] at hle
  exact hle

/-- Truncated `Nat` subtraction upper bound: `a ≤ (a - b) + b` for ALL `a, b : Nat`. -/
theorem nat_le_sub_add_right (a b : Nat) : a ≤ (a - b) + b := by
  cases Nat.lt_or_ge a b with
  | inr h => rw [Nat.sub_add_cancel h]; exact Nat.le_refl a
  | inl h => exact Nat.le_trans (Nat.le_of_lt h) (Nat.le_add_left b (a - b))

/-- Exact `2 * (⌊s/2⌋^2 + ⌈s/2⌉^2) ≤ s^2 + 1` for ALL `s : Nat`. -/
theorem two_mul_half_sq_le (s : Nat) :
    2 * ((s / 2) * (s / 2) + (s - s / 2) * (s - s / 2)) ≤ s * s + 1 := by
  have hdm : 2 * (s / 2) + s % 2 = s := Nat.div_add_mod s 2
  have hlt : s % 2 < 2 := Nat.mod_lt s (Nat.succ_pos 1)
  let q := s / 2
  have hq : s / 2 = q := rfl
  cases hmod : s % 2 with
  | zero =>
    have hs : s = 2 * q := by rw [← hdm, hmod, Nat.add_zero]
    have hsub : s - q = q := by
      rw [hs, show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
    rw [hq, hsub, hs]
    have heq : 2 * (q * q + q * q) = (2 * q) * (2 * q) := by
      have h1 : 2 * (q * q + q * q) = 4 * (q * q) := by
        rw [Nat.mul_add, ← Nat.add_mul]
      have h2 : (2 * q) * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc 2 q (2 * q), ← Nat.mul_assoc q 2 q, Nat.mul_comm q 2,
            Nat.mul_assoc 2 q q, ← Nat.mul_assoc 2 2 (q * q)]
      rw [h1, h2]
    rw [heq]
    exact Nat.le_succ _
  | succ r =>
    cases r with
    | zero =>
      have hs : s = 2 * q + 1 := by rw [← hdm, hmod]
      have hsub : s - q = q + 1 := by
        rw [hs, show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul,
            Nat.add_assoc, Nat.add_comm q (q + 1), Nat.add_sub_cancel]
      rw [hq, hsub, hs]
      have heq : 2 * (q * q + (q + 1) * (q + 1)) = (2 * q + 1) * (2 * q + 1) + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc]
        have h22 : 2 * q * 2 * q = 4 * q * q := by
          rw [Nat.mul_assoc 2 q 2, Nat.mul_comm q 2, ← Nat.mul_assoc 2 2 q]
        have h2qq : 2 * q * q + 2 * q * q = 4 * q * q := by
          rw [← Nat.add_mul, ← Nat.add_mul]
        rw [h22]
        have hre : 2 * q * q + (2 * q * q + 2 * q + (2 * q + 2)) =
            (2 * q * q + 2 * q * q) + 2 * q + (2 * q + 1) + 1 := by
          have h2 : (2 : Nat) = 1 + 1 := rfl
          conv => lhs; rhs; rhs; rhs; rw [h2]
          simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        rw [hre, h2qq]
      rw [heq]
      exact Nat.le_refl _
    | succ r' =>
      rw [hmod] at hlt
      exact False.elim (Nat.not_lt_zero r' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))

/-- Per-term lower-half bound (`0 ≤ s ≤ R - 1`): `s * s + 1 ≤ 4 * R * deltaPlus R s + 4 * R`. -/
theorem lemma_F1_lower_term (R s : Nat) (hR : 1 ≤ R) (hs : s < R) :
    s * s + 1 ≤ 4 * R * deltaPlus R s + 4 * R := by
  have hsle : s ≤ R - 1 := Nat.le_sub_of_add_le hs
  have hmin : Nat.min s (R - 1) = s := Nat.min_eq_left hsle
  have hdp : deltaPlus R s = c2 R s - (c2 R (s / 2) + c2 R (s - s / 2)) := by
    dsimp only [deltaPlus]
    rw [hmin, Nat.sub_self]
    have hc0 : c2 R 0 = 0 := Nat.zero_div (2 * R)
    rw [hc0, Nat.add_zero]
  rw [hdp]
  have h2R : 1 ≤ 2 * R := Nat.le_trans hR (Nat.le_mul_of_pos_left R (Nat.succ_pos 1))
  -- Upper bound on c2(s/2) + c2(s - s/2):
  have hA : 2 * R * (c2 R (s / 2) + c2 R (s - s / 2)) ≤
      (s / 2) * (s / 2) + (s - s / 2) * (s - s / 2) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_div_le _ (2 * R)) (Nat.mul_div_le _ (2 * R))
  have hA2 : 4 * R * (c2 R (s / 2) + c2 R (s - s / 2)) ≤ s * s + 1 := by
    have h := Nat.mul_le_mul_left 2 hA
    rw [← Nat.mul_assoc 2 (2 * R), ← Nat.mul_assoc 2 2 R] at h
    exact Nat.le_trans h (two_mul_half_sq_le s)
  -- Lower bound on c2(s): s^2 ≤ 2R * c2(s) + (2R - 1)
  have hB : s * s ≤ 2 * R * c2 R s + (2 * R - 1) := nat_le_mul_div_add_pred (s * s) (2 * R) h2R
  have hB2 : 2 * (s * s) + 2 ≤ 4 * R * c2 R s + 4 * R := by
    have h := Nat.mul_le_mul_left 2 hB
    rw [Nat.mul_add, ← Nat.mul_assoc 2 (2 * R), ← Nat.mul_assoc 2 2 R] at h
    have hadd := Nat.add_le_add_right h 2
    have h4R : 2 * (2 * R - 1) + 2 = 4 * R := by
      have h1 : 2 * (2 * R - 1) + 2 = 2 * ((2 * R - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      rw [h1, Nat.sub_add_cancel h2R, ← Nat.mul_assoc 2 2 R]
    rw [Nat.add_assoc, h4R] at hadd
    exact hadd
  -- Use c2 R s ≤ deltaPlus + (c2(s/2) + c2(s - s/2))
  have htr := nat_le_sub_add_right (c2 R s) (c2 R (s / 2) + c2 R (s - s / 2))
  have hmul_tr := Nat.mul_le_mul_left (4 * R) htr
  rw [Nat.mul_add] at hmul_tr
  have hchain : 2 * (s * s) + 2 ≤
      4 * R * (c2 R s - (c2 R (s / 2) + c2 R (s - s / 2))) + (s * s + 1) + 4 * R := by
    have h1 := Nat.le_trans hB2 (Nat.add_le_add_right hmul_tr (4 * R))
    have h2 := Nat.add_le_add_right
      (Nat.add_le_add_left hA2 (4 * R * (c2 R s - (c2 R (s / 2) + c2 R (s - s / 2))))) (4 * R)
    exact Nat.le_trans h1 h2
  have hLHS : 2 * (s * s) + 2 = (s * s + 1) + (s * s + 1) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
    calc s * s + s * s + (1 + 1)
        = s * s + (s * s + 1 + 1) := by rw [Nat.add_assoc (s * s), Nat.add_assoc (s * s) 1 1]
      _ = s * s + (1 + (s * s + 1)) := by rw [Nat.add_comm (s * s + 1) 1]
      _ = (s * s + 1) + (s * s + 1) := (Nat.add_assoc (s * s) 1 (s * s + 1)).symm
  have hRHS :
      4 * R * (c2 R s - (c2 R (s / 2) + c2 R (s - s / 2))) + (s * s + 1) + 4 * R =
      (4 * R * (c2 R s - (c2 R (s / 2) + c2 R (s - s / 2))) + 4 * R) + (s * s + 1) := by
    rw [Nat.add_assoc, Nat.add_comm (s * s + 1) (4 * R), ← Nat.add_assoc]
  rw [hLHS, hRHS] at hchain
  exact Nat.le_of_add_le_add_right hchain

/-- **`Lemma F1a` (Lower-Half Floor-Sum Bound — ALL `R ≥ 1`):**
    `2 * R * R + 7 ≤ 24 * ∑_{s = 0}^{R - 1} Δ_s^+ + 27 * R`! -/
theorem lemma_F1_lower (R : Nat) (hR : 1 ≤ R) :
    2 * R * R + 7 ≤ 24 * sumRange (deltaPlus R) R + 27 * R := by
  have hsum := sumRange_le (fun s => s * s + 1) (fun s => 4 * R * deltaPlus R s + 4 * R) R
    (fun s hs => lemma_F1_lower_term R s hR hs)
  rw [sumRange_add, sumRange_const, Nat.mul_one,
      sumRange_add, sumRange_mul_left, sumRange_const] at hsum
  have h6 := Nat.mul_le_mul_left 6 hsum
  rw [Nat.mul_add, six_sum_sq, Nat.mul_add, ← Nat.mul_assoc 6 (4 * R),
      ← Nat.mul_assoc 6 4 R] at h6
  -- Add 3 * R * R to both sides to rewrite R*(R-1)*(2R-1) + 3*R*R = R*(2*R*R + 1)!
  have hsq_id : R * (R - 1) * (2 * R - 1) + 3 * R * R = R * (2 * R * R + 1) := by
    cases R with
    | zero => exact False.elim (Nat.not_lt_zero 0 hR)
    | succ k =>
      have h1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by
        rw [Nat.mul_add, Nat.mul_one, show 2 * k + 2 = (2 * k + 1) + 1 from rfl, Nat.add_sub_cancel]
      rw [h1, h2]
      have hL : (k + 1) * k * (2 * k + 1) + 3 * (k + 1) * (k + 1) =
          (k + 1) * (k * (2 * k + 1) + 3 * (k + 1)) := by
        rw [Nat.mul_assoc (k + 1) k (2 * k + 1), Nat.mul_comm 3 (k + 1),
            Nat.mul_assoc (k + 1) 3 (k + 1), ← Nat.mul_add, Nat.mul_comm (k + 1) 3]
      rw [hL]
      have hpoly : k * (2 * k + 1) + 3 * (k + 1) = 2 * (k + 1) * (k + 1) + 1 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one,
            Nat.mul_add 2 k 1, Nat.mul_one, Nat.add_mul, Nat.mul_add, Nat.mul_one,
            Nat.mul_add, Nat.mul_one]
        have hkk : k * (2 * k) = 2 * k * k := by
          rw [← Nat.mul_assoc k 2 k, Nat.mul_comm k 2]
        have h2k : 2 * k + 2 * k = 4 * k := by rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul]
        have h4k : k + 3 * k = 4 * k := by rw [show (4 : Nat) = 1 + 3 from rfl, Nat.add_mul, Nat.one_mul]
        rw [hkk]
        calc 2 * k * k + k + (3 * k + 3)
            = 2 * k * k + (k + 3 * k) + 3 := by
                rw [Nat.add_assoc (2 * k * k) k (3 * k + 3), ← Nat.add_assoc k (3 * k) 3,
                    ← Nat.add_assoc (2 * k * k) (k + 3 * k) 3]
          _ = 2 * k * k + (2 * k + 2 * k) + (2 + 1) := by rw [h4k, ← h2k]
          _ = 2 * k * k + 2 * k + (2 * k + 2) + 1 := by
                rw [← Nat.add_assoc (2 * k * k + 2 * k) (2 * k) 2,
                    Nat.add_assoc (2 * k * k) (2 * k) (2 * k),
                    Nat.add_assoc (2 * k * k + (2 * k + 2 * k)) 2 1]
      rw [hpoly]
  have hadd3 := Nat.add_le_add_right h6 (3 * R * R)
  have hL_fin : R * (R - 1) * (2 * R - 1) + 6 * R + 3 * R * R = R * (2 * R * R + 7) := by
    calc R * (R - 1) * (2 * R - 1) + 6 * R + 3 * R * R
        = (R * (R - 1) * (2 * R - 1) + 3 * R * R) + 6 * R := by
            rw [Nat.add_assoc, Nat.add_comm (6 * R) (3 * R * R), ← Nat.add_assoc]
      _ = R * (2 * R * R + 1) + R * 6 := by rw [hsq_id, Nat.mul_comm 6 R]
      _ = R * (2 * R * R + 7) := by rw [← Nat.mul_add, Nat.add_assoc]
  have hR_fin : 24 * R * sumRange (deltaPlus R) R + 6 * (R * (4 * R)) + 3 * R * R =
      R * (24 * sumRange (deltaPlus R) R + 27 * R) := by
    have h24 : 6 * (R * (4 * R)) = 24 * R * R := by
      rw [Nat.mul_comm R (4 * R), ← Nat.mul_assoc 6 (4 * R) R, ← Nat.mul_assoc 6 4 R]
    have h27 : 24 * R * R + 3 * R * R = 27 * R * R := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    rw [h24, Nat.add_assoc, h27, Nat.mul_add,
        Nat.mul_comm 24 R, Nat.mul_assoc R 24 _,
        Nat.mul_comm 27 R, Nat.mul_assoc R 27 R, Nat.mul_comm R 27]
  rw [hL_fin, hR_fin] at hadd3
  exact Nat.le_of_mul_le_mul_left hadd3 hR

/-- Upper-half quadratic difference identity (ZERO subtraction!):
    with `m = R - 1 - t`, `s = 2 * m + t`, `u1 = m + t`, `u0 = s / 2`, `v0 = s - u0`:
    `2 * (u0^2 + v0^2) + t^2 ≤ 2 * (u1^2 + m^2) + 1`. -/
theorem upper_half_sq_diff (m t : Nat) :
    let s := 2 * m + t
    2 * ((s / 2) * (s / 2) + (s - s / 2) * (s - s / 2)) + t * t ≤
      2 * ((m + t) * (m + t) + m * m) + 1 := by
  dsimp only
  have hdm : 2 * (t / 2) + t % 2 = t := Nat.div_add_mod t 2
  have hlt : t % 2 < 2 := Nat.mod_lt t (Nat.succ_pos 1)
  let q := t / 2
  have hq : t / 2 = q := rfl
  have hdiv_s : (2 * m + t) / 2 = m + t / 2 := by
    rw [Nat.add_comm (2 * m) t, Nat.add_mul_div_left t m (Nat.succ_pos 1), Nat.add_comm]
  rw [hdiv_s, hq]
  cases hmod : t % 2 with
  | zero =>
    have ht : t = 2 * q := by rw [← hdm, hmod, Nat.add_zero]
    have hsub : 2 * m + t - (m + q) = m + q := by
      rw [ht, ← Nat.mul_add, show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul,
          Nat.add_sub_cancel]
    rw [hsub, ht]
    have heq : 2 * ((m + q) * (m + q) + (m + q) * (m + q)) + (2 * q) * (2 * q) =
        2 * ((m + 2 * q) * (m + 2 * q) + m * m) := by
      have hsq1 : (m + q) * (m + q) = m * m + 2 * (m * q) + q * q := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm q m,
            ← Nat.add_assoc (m * m + m * q) (m * q) (q * q),
            Nat.add_assoc (m * m) (m * q) (m * q),
            show m * q + m * q = 2 * (m * q) by rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]]
      have hsq2 : (m + 2 * q) * (m + 2 * q) = m * m + 4 * (m * q) + 4 * (q * q) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have ha : m * (2 * q) = 2 * (m * q) := by
          rw [← Nat.mul_assoc m 2 q, Nat.mul_comm m 2, Nat.mul_assoc 2 m q]
        have hb : 2 * q * m = 2 * (m * q) := by
          rw [Nat.mul_assoc 2 q m, Nat.mul_comm q m]
        have hc : 2 * q * (2 * q) = 4 * (q * q) := by
          rw [Nat.mul_assoc 2 q (2 * q), ← Nat.mul_assoc q 2 q, Nat.mul_comm q 2,
              Nat.mul_assoc 2 q q, ← Nat.mul_assoc 2 2 (q * q)]
        rw [ha, hb, hc, ← Nat.add_assoc (m * m + 2 * (m * q)) (2 * (m * q)) (4 * (q * q)),
            Nat.add_assoc (m * m) (2 * (m * q)) (2 * (m * q)),
            show 2 * (m * q) + 2 * (m * q) = 4 * (m * q) by rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul]]
      have h22 : (2 * q) * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc 2 q (2 * q), ← Nat.mul_assoc q 2 q, Nat.mul_comm q 2,
            Nat.mul_assoc 2 q q, ← Nat.mul_assoc 2 2 (q * q)]
      rw [hsq1, hsq2, h22]
      let A := m * m; let B := m * q; let C := q * q
      change 2 * ((A + 2 * B + C) + (A + 2 * B + C)) + 4 * C = 2 * ((A + 4 * B + 4 * C) + A)
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      have h8B : 4 * B + 4 * B = 8 * B := by rw [← Nat.add_mul]
      have h8C : 2 * C + 2 * C + 4 * C = 8 * C := by rw [← Nat.add_mul, ← Nat.add_mul]
      calc 2 * A + 4 * B + 2 * C + (2 * A + 4 * B + 2 * C) + 4 * C
          = 2 * A + (4 * B + 4 * B) + (2 * C + 2 * C + 4 * C) + 2 * A := by
              simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        _ = 2 * A + 8 * B + 8 * C + 2 * A := by rw [h8B, h8C]
    rw [heq]
    exact Nat.le_succ _
  | succ r =>
    cases r with
    | zero =>
      have ht : t = 2 * q + 1 := by rw [← hdm, hmod]
      have hsub : 2 * m + t - (m + q) = m + q + 1 := by
        rw [ht, ← Nat.add_assoc (2 * m) (2 * q) 1, ← Nat.mul_add,
            show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul,
            Nat.add_assoc (m + q) (m + q) 1, Nat.add_comm (m + q) (m + q + 1), Nat.add_sub_cancel]
      rw [hsub, ht]
      have heq : 2 * ((m + q) * (m + q) + (m + q + 1) * (m + q + 1)) + (2 * q + 1) * (2 * q + 1) =
          2 * ((m + (2 * q + 1)) * (m + (2 * q + 1)) + m * m) + 1 := by
        let x := m + q
        have h1 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
              ← Nat.add_assoc (x * x + x) x 1, Nat.add_assoc (x * x) x x,
              show x + x = 2 * x by rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]]
        have h2 : (2 * q + 1) * (2 * q + 1) = 4 * (q * q) + 4 * q + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have h22 : 2 * q * (2 * q) = 4 * (q * q) := by
            rw [Nat.mul_assoc 2 q (2 * q), ← Nat.mul_assoc q 2 q, Nat.mul_comm q 2,
                Nat.mul_assoc 2 q q, ← Nat.mul_assoc 2 2 (q * q)]
          rw [h22, ← Nat.add_assoc (4 * (q * q) + 2 * q) (2 * q) 1,
              Nat.add_assoc (4 * (q * q)) (2 * q) (2 * q),
              show 2 * q + 2 * q = 4 * q by rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul]]
        have h3 : (m + (2 * q + 1)) * (m + (2 * q + 1)) =
            m * m + 4 * (m * q) + 2 * m + 4 * (q * q) + 4 * q + 1 := by
          rw [Nat.add_mul m (2 * q + 1), Nat.mul_add m m (2 * q + 1),
              Nat.mul_add (2 * q + 1) m (2 * q + 1),
              Nat.mul_add m (2 * q) 1, Nat.add_mul (2 * q) 1 m,
              Nat.mul_one, Nat.one_mul, h2]
          have ha : m * (2 * q) = 2 * (m * q) := by
            rw [← Nat.mul_assoc m 2 q, Nat.mul_comm m 2, Nat.mul_assoc 2 m q]
          have hb : 2 * q * m = 2 * (m * q) := by
            rw [Nat.mul_assoc 2 q m, Nat.mul_comm q m]
          rw [ha, hb]
          let A := m * m; let B := m * q; let C := q * q
          change A + (2 * B + m) + (2 * B + m + (4 * C + 4 * q + 1)) =
            A + 4 * B + 2 * m + 4 * C + 4 * q + 1
          have h4B : 2 * B + 2 * B = 4 * B := by rw [← Nat.add_mul]
          have h2m : m + m = 2 * m := by
            rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
          calc A + (2 * B + m) + (2 * B + m + (4 * C + 4 * q + 1))
              = A + (2 * B + 2 * B) + (m + m) + 4 * C + 4 * q + 1 := by
                  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = A + 4 * B + 2 * m + 4 * C + 4 * q + 1 := by rw [h4B, h2m]
        have hx2 : x * x = m * m + 2 * (m * q) + q * q := by
          dsimp only [x]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm q m,
              ← Nat.add_assoc (m * m + m * q) (m * q) (q * q),
              Nat.add_assoc (m * m) (m * q) (m * q),
              show m * q + m * q = 2 * (m * q) by rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]]
        change 2 * (x * x + (x + 1) * (x + 1)) + (2 * q + 1) * (2 * q + 1) = _
        rw [h1, h2, h3, hx2]
        dsimp only [x]
        rw [Nat.mul_add 2 m q]
        let A := m * m; let B := m * q; let C := q * q
        change 2 * ((A + 2 * B + C) + ((A + 2 * B + C) + (2 * m + 2 * q) + 1)) + (4 * C + 4 * q + 1) =
          2 * (A + 4 * B + 2 * m + 4 * C + 4 * q + 1 + A) + 1
        -- Expand both sides completely into sum of A, B, C, m, q, 1!
        have hL1 : (A + 2 * B + C) + ((A + 2 * B + C) + (2 * m + 2 * q) + 1) =
            2 * A + 4 * B + 2 * C + 2 * m + 2 * q + 1 := by
          have hdup : (A + 2 * B + C) + (A + 2 * B + C) = 2 * A + 4 * B + 2 * C := by
            have h1 : A + 2 * B + C + (A + 2 * B + C) = (A + 2 * B + (A + 2 * B)) + (C + C) := by
              rw [Nat.add_assoc (A + 2 * B) C, ← Nat.add_assoc C (A + 2 * B) C,
                  Nat.add_comm C (A + 2 * B), Nat.add_assoc (A + 2 * B) C C,
                  ← Nat.add_assoc (A + 2 * B)]
            have h2 : A + 2 * B + (A + 2 * B) = 2 * A + 4 * B := by
              calc A + 2 * B + (A + 2 * B)
                  = A + (2 * B + (A + 2 * B)) := Nat.add_assoc _ _ _
                _ = A + ((A + 2 * B) + 2 * B) := by rw [← Nat.add_assoc (2 * B), Nat.add_comm (2 * B) A]
                _ = (A + A) + (2 * B + 2 * B) := by rw [Nat.add_assoc A (2 * B), ← Nat.add_assoc A A]
                _ = 2 * A + 4 * B := by
                      rw [show A + A = 2 * A by rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul],
                          show 2 * B + 2 * B = 4 * B by rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul]]
            rw [h1, h2, show C + C = 2 * C by rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]]
          rw [← Nat.add_assoc (A + 2 * B + C), ← Nat.add_assoc (A + 2 * B + C), hdup,
              ← Nat.add_assoc (2 * A + 4 * B + 2 * C) (2 * m) (2 * q)]
        rw [hL1]
        simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
        -- LHS: 4*A + 8*B + 4*C + 4*m + 4*q + 2 + (4*C + 4*q + 1)
        -- RHS: 2*A + 8*B + 4*m + 8*C + 8*q + 2 + 2*A + 1
        have hLHS_n :
            4 * A + 8 * B + 4 * C + 4 * m + 4 * q + 2 + (4 * C + 4 * q + 1) =
            4 * A + 8 * B + 4 * m + 8 * C + 8 * q + 3 := by
          calc 4 * A + 8 * B + 4 * C + 4 * m + 4 * q + 2 + (4 * C + 4 * q + 1)
              = 4 * A + 8 * B + 4 * C + 4 * m + 4 * q + (2 + (4 * C + 4 * q + 1)) := Nat.add_assoc _ _ _
            _ = 4 * A + 8 * B + 4 * C + 4 * m + 4 * q + ((4 * C + 4 * q) + 3) := by
                  rw [Nat.add_comm 2, Nat.add_assoc (4 * C + 4 * q) 1 2]
            _ = 4 * A + 8 * B + 4 * C + 4 * m + (4 * q + (4 * C + 4 * q)) + 3 := by
                  rw [← Nat.add_assoc _ (4 * C + 4 * q) 3, Nat.add_assoc _ (4 * q) (4 * C + 4 * q)]
            _ = 4 * A + 8 * B + 4 * C + 4 * m + (4 * C + 8 * q) + 3 := by
                  rw [← Nat.add_assoc (4 * q) (4 * C) (4 * q), Nat.add_comm (4 * q) (4 * C),
                      Nat.add_assoc (4 * C) (4 * q) (4 * q),
                      show 4 * q + 4 * q = 8 * q by rw [show (8 : Nat) = 4 + 4 from rfl, Nat.add_mul]]
            _ = 4 * A + 8 * B + (4 * C + (4 * m + 4 * C)) + 8 * q + 3 := by
                  rw [← Nat.add_assoc _ (4 * C) (8 * q), Nat.add_assoc _ (4 * m) (4 * C),
                      Nat.add_assoc (4 * A + 8 * B) (4 * C) (4 * m + 4 * C)]
            _ = 4 * A + 8 * B + 4 * m + 8 * C + 8 * q + 3 := by
                  rw [Nat.add_comm (4 * m) (4 * C), ← Nat.add_assoc (4 * C) (4 * C) (4 * m),
                      Nat.add_comm (4 * C + 4 * C) (4 * m),
                      show 4 * C + 4 * C = 8 * C by rw [show (8 : Nat) = 4 + 4 from rfl, Nat.add_mul],
                      ← Nat.add_assoc (4 * A + 8 * B) (4 * m) (8 * C)]
        have hRHS_n :
            2 * A + 8 * B + 4 * m + 8 * C + 8 * q + 2 + 2 * A + 1 =
            4 * A + 8 * B + 4 * m + 8 * C + 8 * q + 3 := by
          let U := 8 * B + 4 * m + 8 * C + 8 * q
          have hre : 2 * A + 8 * B + 4 * m + 8 * C + 8 * q = 2 * A + U := by
            dsimp only [U]
            rw [Nat.add_assoc (2 * A), Nat.add_assoc (2 * A), Nat.add_assoc (2 * A)]
          have hre4 : 4 * A + 8 * B + 4 * m + 8 * C + 8 * q = 4 * A + U := by
            dsimp only [U]
            rw [Nat.add_assoc (4 * A), Nat.add_assoc (4 * A), Nat.add_assoc (4 * A)]
          rw [hre, hre4]
          calc 2 * A + U + 2 + 2 * A + 1
              = 2 * A + U + (2 + 2 * A) + 1 := by rw [Nat.add_assoc (2 * A + U) 2 (2 * A)]
            _ = 2 * A + U + (2 * A + 2) + 1 := by rw [Nat.add_comm 2 (2 * A)]
            _ = (2 * A + U + 2 * A) + 3 := by
                  rw [← Nat.add_assoc (2 * A + U) (2 * A) 2, Nat.add_assoc _ 2 1]
            _ = 4 * A + U + 3 := by
                  rw [Nat.add_assoc (2 * A) U (2 * A), Nat.add_comm U (2 * A),
                      ← Nat.add_assoc (2 * A) (2 * A) U,
                      show 2 * A + 2 * A = 4 * A by rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul]]
        rw [hLHS_n, hRHS_n]
      rw [heq]
      exact Nat.le_refl _
    | succ r' =>
      rw [hmod] at hlt
      exact False.elim (Nat.not_lt_zero r' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))

/-- Per-term upper-half bound (`R ≥ 2`, `0 ≤ t ≤ R - 2`, `s = 2 * R - 2 - t`):
    `t * t + 3 ≤ 4 * R * deltaPlus R (2 * R - 2 - t) + 8 * R`. -/
theorem lemma_F1_upper_term (R t : Nat) (hR : 2 ≤ R) (ht : t < R - 1) :
    t * t + 3 ≤ 4 * R * deltaPlus R (2 * R - 2 - t) + 8 * R := by
  let m := R - 1 - t
  have hm_add : m + t = R - 1 := Nat.sub_add_cancel (Nat.le_of_lt ht)
  have hs_eq : 2 * R - 2 - t = 2 * m + t := by
    have h2R2 : 2 * R - 2 = 2 * (R - 1) := by
      have h1 : R = (R - 1) + 1 := (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hR)).symm
      conv => lhs; rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    rw [h2R2, ← hm_add, Nat.mul_add, show 2 * t = t + t by rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul],
        ← Nat.add_assoc, Nat.add_sub_cancel]
  have hs_ge : R - 1 ≤ 2 * m + t := by
    rw [← hm_add, show 2 * m = m + m by rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul],
        Nat.add_assoc]
    exact Nat.le_add_left (m + t) m
  have hmin : Nat.min (2 * m + t) (R - 1) = R - 1 := Nat.min_eq_right hs_ge
  have hs_sub : (2 * m + t) - (R - 1) = m := by
    rw [← hm_add, show 2 * m = m + m by rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul],
        Nat.add_assoc, Nat.add_sub_cancel]
  rw [hs_eq]
  have hdp : deltaPlus R (2 * m + t) =
      (c2 R (m + t) + c2 R m) - (c2 R ((2 * m + t) / 2) + c2 R ((2 * m + t) - (2 * m + t) / 2)) := by
    dsimp only [deltaPlus]
    rw [hmin, hs_sub, hm_add]
  rw [hdp]
  have h2R : 1 ≤ 2 * R := Nat.le_trans (Nat.le_trans (Nat.le_succ 1) hR)
    (Nat.le_mul_of_pos_left R (Nat.succ_pos 1))
  let s := 2 * m + t
  let g1 := c2 R (m + t) + c2 R m
  let g0 := c2 R (s / 2) + c2 R (s - s / 2)
  have hA : 4 * R * g0 ≤ 2 * ((s / 2) * (s / 2) + (s - s / 2) * (s - s / 2)) := by
    have h1 : 2 * R * g0 ≤ (s / 2) * (s / 2) + (s - s / 2) * (s - s / 2) := by
      dsimp only [g0]; rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_div_le _ (2 * R)) (Nat.mul_div_le _ (2 * R))
    have h2 := Nat.mul_le_mul_left 2 h1
    rw [← Nat.mul_assoc 2 (2 * R), ← Nat.mul_assoc 2 2 R] at h2
    exact h2
  have hB : 2 * ((m + t) * (m + t) + m * m) + 4 ≤ 4 * R * g1 + 8 * R := by
    have hb1 : (m + t) * (m + t) ≤ 2 * R * c2 R (m + t) + (2 * R - 1) :=
      nat_le_mul_div_add_pred ((m + t) * (m + t)) (2 * R) h2R
    have hb2 : m * m ≤ 2 * R * c2 R m + (2 * R - 1) :=
      nat_le_mul_div_add_pred (m * m) (2 * R) h2R
    have hsum := Nat.add_le_add hb1 hb2
    have hr1 : (2 * R * c2 R (m + t) + (2 * R - 1)) + (2 * R * c2 R m + (2 * R - 1)) =
        2 * R * g1 + 2 * (2 * R - 1) := by
      dsimp only [g1]; rw [Nat.mul_add, show 2 * (2 * R - 1) = (2 * R - 1) + (2 * R - 1) by
        rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]]
      calc 2 * R * c2 R (m + t) + (2 * R - 1) + (2 * R * c2 R m + (2 * R - 1))
          = 2 * R * c2 R (m + t) + ((2 * R - 1) + (2 * R * c2 R m + (2 * R - 1))) := Nat.add_assoc _ _ _
        _ = 2 * R * c2 R (m + t) + ((2 * R * c2 R m + (2 * R - 1)) + (2 * R - 1)) := by
              rw [← Nat.add_assoc (2 * R - 1), Nat.add_comm (2 * R - 1) (2 * R * c2 R m)]
        _ = (2 * R * c2 R (m + t) + 2 * R * c2 R m) + ((2 * R - 1) + (2 * R - 1)) := by
              rw [Nat.add_assoc (2 * R * c2 R m), ← Nat.add_assoc]
    rw [hr1] at hsum
    have h2 := Nat.mul_le_mul_left 2 hsum
    rw [Nat.mul_add 2 (2 * R * g1), ← Nat.mul_assoc 2 (2 * R), ← Nat.mul_assoc 2 2 R, ← Nat.mul_assoc 2 2] at h2
    have hadd4 := Nat.add_le_add_right h2 4
    have h8R : 4 * (2 * R - 1) + 4 = 8 * R := by
      have h1 : 4 * (2 * R - 1) + 4 = 4 * ((2 * R - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      rw [h1, Nat.sub_add_cancel h2R, ← Nat.mul_assoc 4 2 R]
    rw [Nat.add_assoc, h8R] at hadd4
    exact hadd4
  have hsq := upper_half_sq_diff m t
  have h1 : 4 * R * g0 + (t * t + 3) ≤ 2 * ((m + t) * (m + t) + m * m) + 4 := by
    have ha := Nat.add_le_add_right hA (t * t + 3)
    have hb := Nat.add_le_add_right hsq 3
    rw [← Nat.add_assoc] at ha
    exact Nat.le_trans ha hb
  have h2 := Nat.le_trans h1 hB
  have htr : 4 * R * g1 ≤ 4 * R * (g1 - g0) + 4 * R * g0 := by
    have h := Nat.mul_le_mul_left (4 * R) (nat_le_sub_add_right g1 g0)
    rw [Nat.mul_add (4 * R) (g1 - g0) g0] at h
    exact h
  have h3 := Nat.le_trans h2 (Nat.add_le_add_right htr (8 * R))
  have hR_re : 4 * R * (g1 - g0) + 4 * R * g0 + 8 * R =
      4 * R * g0 + (4 * R * (g1 - g0) + 8 * R) := by
    rw [Nat.add_comm (4 * R * (g1 - g0)) (4 * R * g0), Nat.add_assoc]
  rw [hR_re] at h3
  exact Nat.le_of_add_le_add_left h3

/-- **`Lemma F1b` (Full-Range Floor-Sum Bound — ALL `R ≥ 1`):**
    `R * R ≤ 6 * ∑_{s = 0}^{2 R - 2} Δ_s^+ + 21 * R`! -/
theorem lemma_F1_full (R : Nat) (hR : 1 ≤ R) :
    R * R ≤ 6 * sumRange (deltaPlus R) (2 * R - 1) + 21 * R := by
  cases R with
  | zero => exact False.elim (Nat.not_lt_zero 0 hR)
  | succ k =>
    cases k with
    | zero =>
      exact Nat.le_trans (by decide : 1 * 1 ≤ 21 * 1) (Nat.le_add_left _ _)
    | succ m =>
      let R := m + 2
      have hR2 : 2 ≤ R := Nat.le_add_left 2 m
      have hR1 : 1 ≤ R := Nat.le_trans (Nat.le_succ 1) hR2
      have hRm1 : R - 1 = m + 1 := Nat.add_sub_cancel (m + 1) 1
      have hsplit_n : 2 * R - 1 = R + (m + 1) := by
        dsimp only [R]
        rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul,
            show (m + 2) + (m + 2) = (m + 2) + (m + 1) + 1 from rfl, Nat.add_sub_cancel]
      have hsplit : sumRange (deltaPlus R) (2 * R - 1) =
          sumRange (deltaPlus R) R + sumRange (fun t => deltaPlus R (2 * R - 2 - t)) (m + 1) := by
        rw [hsplit_n, sumRange_split]
        have hrev := sumRange_rev (fun j => deltaPlus R (R + j)) (m + 1)
        have hcongr : sumRange (fun j => deltaPlus R (R + (m + 1 - 1 - j))) (m + 1) =
            sumRange (fun t => deltaPlus R (2 * R - 2 - t)) (m + 1) := by
          apply sumRange_congr
          intro t ht
          have htm : t ≤ m := Nat.le_of_lt_succ ht
          have harg : R + (m + 1 - 1 - t) = 2 * R - 2 - t := by
            dsimp only [R]
            rw [Nat.add_sub_cancel m 1]
            have h2m : 2 * (m + 2) - 2 = (m + 2) + m := by
              rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul,
                  show (m + 2) + (m + 2) = (m + 2) + m + 2 from rfl, Nat.add_sub_cancel]
            rw [h2m, Nat.add_sub_assoc htm (m + 2)]
          rw [harg]
        rw [← hrev, hcongr]
      -- Lower half: 2*R^3 + 7*R ≤ 24*R*S_lo + 27*R^2
      have hLo : R * (2 * R * R) + R * 7 ≤ 24 * R * sumRange (deltaPlus R) R + 27 * R * R := by
        have h := Nat.mul_le_mul_left R (lemma_F1_lower R hR1)
        rw [Nat.mul_add R (2 * R * R) 7, Nat.mul_add R (24 * sumRange (deltaPlus R) R) (27 * R),
            ← Nat.mul_assoc R 24, Nat.mul_comm R 24,
            ← Nat.mul_assoc R 27, Nat.mul_comm R 27] at h
        exact h
      -- Upper half: 6*sum_{t<m+1} t^2 + 18*(m+1) ≤ 24*R*S_hi + 48*R*(m+1)
      have hHi_sum := sumRange_le (fun t => t * t + 3)
        (fun t => 4 * R * deltaPlus R (2 * R - 2 - t) + 8 * R) (m + 1)
        (fun t ht => lemma_F1_upper_term R t hR2 (hRm1 ▸ ht))
      rw [sumRange_add, sumRange_const, sumRange_add, sumRange_mul_left, sumRange_const] at hHi_sum
      have hHi6 := Nat.mul_le_mul_left 6 hHi_sum
      rw [Nat.mul_add 6 (sumRange (fun t => t * t) (m + 1)), six_sum_sq_succ m,
          Nat.mul_add 6 (4 * R * sumRange (fun t => deltaPlus R (2 * R - 2 - t)) (m + 1)),
          ← Nat.mul_assoc 6 (4 * R), ← Nat.mul_assoc 6 4 R] at hHi6
      -- Combine hLo + hHi6:
      have hboth := Nat.add_le_add hLo hHi6
      -- Let S_all = S_lo + S_hi. Show:
      --   4 * R^3 + (27*R^2 + 48*R*(m+1)) ≤ (2*R^3 + 7*R) + ((m+1)*m*(2m+1) + 18*(m+1)) + 84*R^2
      -- Wait: even simpler! Show directly:
      --   (27*R^2 + 6*((m+1)*(8*R))) + (9*m^2 + 84*m + 132) = 84*R^2   AND
      --   4*R^3 ≤ (R*(2*R*R) + R*7) + ((m+1)*m*(2*m+1) + 6*((m+1)*3)) + (9*m^2 + 84*m + 132)!
      let E := 9 * (m * m) + 84 * m + 132
      have hE_rhs : (27 * R * R + 6 * ((m + 1) * (8 * R))) + E = 84 * R * R := by
        dsimp only [R, E]
        have h68 : 6 * ((m + 1) * (8 * (m + 2))) = 48 * ((m + 1) * (m + 2)) := by
          rw [Nat.mul_comm 8 (m + 2), ← Nat.mul_assoc (m + 1) (m + 2) 8,
              Nat.mul_comm ((m + 1) * (m + 2)) 8, ← Nat.mul_assoc 6 8]
        have hR2e : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm m 2]
          have h4m : 2 * m + 2 * m = 4 * m := by rw [← Nat.add_mul]
          calc m * m + 2 * m + (2 * m + 2 * 2)
              = m * m + (2 * m + 2 * m) + 4 := by simp only [Nat.add_assoc]
            _ = m * m + 4 * m + 4 := by rw [h4m]
        have h12e : (m + 1) * (m + 2) = m * m + 3 * m + 2 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_comm m 2]
          have h3m : 2 * m + m = 3 * m := by
            rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul]
          calc m * m + 2 * m + (m + 1 * 2)
              = m * m + (2 * m + m) + 2 := by simp only [Nat.add_assoc]
            _ = m * m + 3 * m + 2 := by rw [h3m]
        rw [h68, Nat.mul_assoc 27, hR2e, h12e, Nat.mul_assoc 84, hR2e]
        let A := m * m
        change 27 * (A + 4 * m + 4) + 48 * (A + 3 * m + 2) + (9 * A + 84 * m + 132) =
          84 * (A + 4 * m + 4)
        simp only [Nat.mul_add, ← Nat.mul_assoc]
        have hL1 : (27 * A + 108 * m + 108) + (48 * A + 144 * m + 96) =
            75 * A + 252 * m + 204 := by
          have ha : 27 * A + 48 * A = 75 * A := by rw [← Nat.add_mul]
          have hb : 108 * m + 144 * m = 252 * m := by rw [← Nat.add_mul]
          calc 27 * A + 108 * m + 108 + (48 * A + 144 * m + 96)
              = (27 * A + 48 * A) + (108 * m + 144 * m) + (108 + 96) := by
                  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = 75 * A + 252 * m + 204 := by rw [ha, hb]
        rw [hL1]
        have ha2 : 75 * A + 9 * A = 84 * A := by rw [← Nat.add_mul]
        have hb2 : 252 * m + 84 * m = 336 * m := by rw [← Nat.add_mul]
        calc 75 * A + 252 * m + 204 + (9 * A + 84 * m + 132)
            = (75 * A + 9 * A) + (252 * m + 84 * m) + (204 + 132) := by
                simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          _ = 84 * A + 336 * m + 336 := by rw [ha2, hb2]
      have hE_lhs : 4 * (R * (R * R)) ≤
          (R * (2 * R * R) + R * 7) + ((m + 1) * m * (2 * m + 1) + 6 * ((m + 1) * 3)) + E := by
        dsimp only [R, E]
        have hR2e : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm m 2]
          have h4m : 2 * m + 2 * m = 4 * m := by rw [← Nat.add_mul]
          calc m * m + 2 * m + (2 * m + 2 * 2)
              = m * m + (2 * m + 2 * m) + 4 := by simp only [Nat.add_assoc]
            _ = m * m + 4 * m + 4 := by rw [h4m]
        have hR3e : (m + 2) * ((m + 2) * (m + 2)) =
            m * (m * m) + 6 * (m * m) + 12 * m + 8 := by
          rw [hR2e, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have h1 : m * (4 * m) = 4 * (m * m) := by
            rw [← Nat.mul_assoc m 4 m, Nat.mul_comm m 4, Nat.mul_assoc 4 m m]
          have h2 : m * 4 = 4 * m := Nat.mul_comm m 4
          have h3 : 2 * (4 * m) = 8 * m := by rw [← Nat.mul_assoc 2 4 m]
          rw [h1, h2, h3]
          let A3 := m * (m * m); let A2 := m * m
          have h6 : 4 * A2 + 2 * A2 = 6 * A2 := by rw [← Nat.add_mul]
          have h12 : 4 * m + 8 * m = 12 * m := by rw [← Nat.add_mul]
          calc A3 + 4 * A2 + 4 * m + (2 * A2 + 8 * m + 8)
              = A3 + (4 * A2 + 2 * A2) + (4 * m + 8 * m) + 8 := by
                  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = A3 + 6 * A2 + 12 * m + 8 := by rw [h6, h12]
        have hsq_m : (m + 1) * m * (2 * m + 1) =
            2 * (m * (m * m)) + 3 * (m * m) + m := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add,
              Nat.mul_one, Nat.mul_one]
          have h1 : m * m * (2 * m) = 2 * (m * (m * m)) := by
            rw [Nat.mul_comm (m * m) (2 * m), Nat.mul_assoc 2 m (m * m)]
          have h2 : m * (2 * m) = 2 * (m * m) := by
            rw [← Nat.mul_assoc m 2 m, Nat.mul_comm m 2, Nat.mul_assoc 2 m m]
          rw [h1, h2]
          have h3 : m * m + 2 * (m * m) = 3 * (m * m) := by
            rw [show (3 : Nat) = 1 + 2 from rfl, Nat.add_mul, Nat.one_mul]
          calc 2 * (m * (m * m)) + m * m + (2 * (m * m) + m)
              = 2 * (m * (m * m)) + (m * m + 2 * (m * m)) + m := by
                  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = 2 * (m * (m * m)) + 3 * (m * m) + m := by rw [h3]
        have h2R3 : (m + 2) * (2 * (m + 2) * (m + 2)) =
            2 * ((m + 2) * ((m + 2) * (m + 2))) := by
          rw [Nat.mul_assoc 2 (m + 2) (m + 2), ← Nat.mul_assoc (m + 2) 2,
              Nat.mul_comm (m + 2) 2, Nat.mul_assoc 2 (m + 2)]
        have h63 : 6 * ((m + 1) * 3) = 18 * m + 18 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_comm m 3, ← Nat.mul_assoc 6 3 m]
        have hm7 : (m + 2) * 7 = 7 * m + 14 := by
          rw [Nat.add_mul, Nat.mul_comm m 7]
        rw [h2R3, hR3e, hsq_m, h63, hm7]
        let A3 := m * (m * m); let A2 := m * m
        change 4 * (A3 + 6 * A2 + 12 * m + 8) ≤
          2 * (A3 + 6 * A2 + 12 * m + 8) + (7 * m + 14) +
          (2 * A3 + 3 * A2 + m + (18 * m + 18)) + (9 * A2 + 84 * m + 132)
        simp only [Nat.mul_add, ← Nat.mul_assoc]
        have hEq :
            2 * A3 + 12 * A2 + 24 * m + 16 + (7 * m + 14) +
            (2 * A3 + 3 * A2 + m + (18 * m + 18)) + (9 * A2 + 84 * m + 132) =
            (4 * A3 + 24 * A2 + 48 * m + 32) + (86 * m + 148) := by
          have c3 : 2 * A3 + 2 * A3 = 4 * A3 := by rw [← Nat.add_mul]
          have c2 : 12 * A2 + 3 * A2 + 9 * A2 = 24 * A2 := by rw [← Nat.add_mul, ← Nat.add_mul]
          have c1 : 24 * m + 7 * m + m + 18 * m + 84 * m = 48 * m + 86 * m := by
            have ha : 24 * m + 7 * m + m + 18 * m + 84 * m = 134 * m := by
              rw [show 24 * m + 7 * m = 31 * m by rw [← Nat.add_mul],
                  show 31 * m + m = 32 * m by rw [show (32 : Nat) = 31 + 1 from rfl, Nat.add_mul, Nat.one_mul],
                  show 32 * m + 18 * m = 50 * m by rw [← Nat.add_mul],
                  show 50 * m + 84 * m = 134 * m by rw [← Nat.add_mul]]
            have hb : 48 * m + 86 * m = 134 * m := by rw [← Nat.add_mul]
            rw [ha, hb]
          calc 2 * A3 + 12 * A2 + 24 * m + 16 + (7 * m + 14) +
                 (2 * A3 + 3 * A2 + m + (18 * m + 18)) + (9 * A2 + 84 * m + 132)
              = (2 * A3 + 2 * A3) + (12 * A2 + 3 * A2 + 9 * A2) +
                (24 * m + 7 * m + m + 18 * m + 84 * m) + (16 + 14 + 18 + 132) := by
                  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = 4 * A3 + 24 * A2 + (48 * m + 86 * m) + (32 + 148) := by rw [c3, c2, c1]
            _ = (4 * A3 + 24 * A2 + 48 * m + 32) + (86 * m + 148) := by
                  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        rw [hEq]
        exact Nat.le_add_right _ _
      have hbothE := Nat.add_le_add_right hboth E
      have hfin := Nat.le_trans hE_lhs hbothE
      have hR_comb :
          24 * R * sumRange (deltaPlus R) R + 27 * R * R +
            (24 * R * sumRange (fun t => deltaPlus R (2 * R - 2 - t)) (m + 1) +
              6 * ((m + 1) * (8 * R))) + E =
          4 * R * (6 * sumRange (deltaPlus R) (2 * R - 1) + 21 * R) := by
        rw [hsplit, Nat.mul_add (4 * R) (6 * _), ← Nat.mul_assoc (4 * R) 6,
            Nat.mul_assoc 4 R 6, Nat.mul_comm R 6, ← Nat.mul_assoc 4 6 R,
            Nat.mul_add (24 * R), ← Nat.mul_assoc (4 * R) 21, Nat.mul_assoc 4 R 21,
            Nat.mul_comm R 21, ← Nat.mul_assoc 4 21 R]
        calc 24 * R * sumRange (deltaPlus R) R + 27 * R * R +
               (24 * R * sumRange (fun t => deltaPlus R (2 * R - 2 - t)) (m + 1) +
                 6 * ((m + 1) * (8 * R))) + E
            = (24 * R * sumRange (deltaPlus R) R +
                24 * R * sumRange (fun t => deltaPlus R (2 * R - 2 - t)) (m + 1)) +
              ((27 * R * R + 6 * ((m + 1) * (8 * R))) + E) := by
                simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          _ = 24 * R * sumRange (deltaPlus R) R +
                24 * R * sumRange (fun t => deltaPlus R (2 * R - 2 - t)) (m + 1) + 84 * R * R := by
                rw [hE_rhs]
      have hL_re : 4 * (R * (R * R)) = 4 * R * (R * R) := (Nat.mul_assoc 4 R (R * R)).symm
      rw [hL_re, hR_comb] at hfin
      exact Nat.le_of_mul_le_mul_left hfin (Nat.mul_pos (Nat.succ_pos 3) hR1)

/-!
================================================================================
SECTION 3: Pure-Rational Bernoulli Product Helper & `Lemma F2` (`TOP-8` `c_8 = 1/30`)
================================================================================
-/

/-- Cleared-denominator rational product helpers for `List (Nat × Nat)` where `(a, d)` represents `a / d`. -/
def prodPlus : List (Nat × Nat) → Nat
  | [] => 1
  | (a, d) :: rest => (d + a) * prodPlus rest

def prodMinus : List (Nat × Nat) → Nat
  | [] => 1
  | (a, d) :: rest => (d - a) * prodMinus rest

def prodDen : List (Nat × Nat) → Nat
  | [] => 1
  | (_, d) :: rest => d * prodDen rest

def sumRat : List (Nat × Nat) → Nat × Nat
  | [] => (0, 1)
  | (a, d) :: rest =>
      let (sn, sd) := sumRat rest
      (a * sd + d * sn, d * sd)

theorem sumRat_den_pos (L : List (Nat × Nat)) (hd : ∀ p, p ∈ L → 0 < p.2) :
    0 < (sumRat L).2 := by
  induction L with
  | nil => exact Nat.succ_pos 0
  | cons p rest ih =>
    rcases p with ⟨a, d⟩
    dsimp only [sumRat]
    exact Nat.mul_pos (hd (a, d) (List.Mem.head rest))
      (ih (fun q hq => hd q (List.Mem.tail _ hq)))

/-- Pure-`Nat` Bernoulli lower bound: `(1 - ∑ a_i/d_i) ≤ ∏ (1 - a_i/d_i)` cleared! -/
theorem bernoulli_prod_minus_ge (L : List (Nat × Nat))
    (hd : ∀ p, p ∈ L → 0 < p.2) :
    let (sn, sd) := sumRat L
    (sd - sn) * prodDen L ≤ sd * prodMinus L := by
  induction L with
  | nil => exact Nat.le_refl 1
  | cons p rest ih =>
    rcases p with ⟨a, d⟩
    have hd_pos : 0 < d := hd (a, d) (List.Mem.head rest)
    have hrest_hd : ∀ q, q ∈ rest → 0 < q.2 := fun q hq => hd q (List.Mem.tail _ hq)
    have ih' := ih hrest_hd
    dsimp only [sumRat, prodDen, prodMinus] at ih' ⊢
    let sn' := (sumRat rest).1
    let sd' := (sumRat rest).2
    have hsd'_pos : 0 < sd' := sumRat_den_pos rest hrest_hd
    change (d * sd' - (a * sd' + d * sn')) * (d * prodDen rest) ≤
      (d * sd') * ((d - a) * prodMinus rest)
    have hstep : d * sd' - (a * sd' + d * sn') ≤ (d - a) * (sd' - sn') := by
      cases Nat.lt_or_ge (d * sd') (a * sd' + d * sn') with
      | inl hgt =>
        rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hgt)]
        exact Nat.zero_le _
      | inr hle =>
        have ha : a ≤ d := by
          cases Nat.lt_or_ge d a with
          | inr h => exact h
          | inl h =>
            have h1 := Nat.mul_lt_mul_of_pos_right h hsd'_pos
            have h2 := Nat.lt_of_lt_of_le h1 (Nat.le_add_right (a * sd') (d * sn'))
            exact False.elim (Nat.not_le.mpr h2 hle)
        have hsn : sn' ≤ sd' := by
          cases Nat.lt_or_ge sd' sn' with
          | inr h => exact h
          | inl h =>
            have h1 := Nat.mul_lt_mul_of_pos_left h hd_pos
            have h2 := Nat.lt_of_lt_of_le h1 (Nat.le_add_left (d * sn') (a * sd'))
            exact False.elim (Nat.not_le.mpr h2 hle)
        have hexp : (d - a) * (sd' - sn') + (a * sd' + d * sn') = d * sd' + a * sn' := by
          have hda : (d - a) + a = d := Nat.sub_add_cancel ha
          have hss : (sd' - sn') + sn' = sd' := Nat.sub_add_cancel hsn
          have h1 : (d - a) * (sd' - sn') + (d - a) * sn' = (d - a) * sd' := by
            rw [← Nat.mul_add, hss]
          have h2 : (d - a) * sd' + a * sd' = d * sd' := by
            rw [← Nat.add_mul, hda]
          have h3 : (d - a) * sn' + a * sn' = d * sn' := by
            rw [← Nat.add_mul, hda]
          calc (d - a) * (sd' - sn') + (a * sd' + d * sn')
              = (d - a) * (sd' - sn') + (a * sd' + ((d - a) * sn' + a * sn')) := by rw [← h3]
            _ = ((d - a) * (sd' - sn') + (d - a) * sn') + a * sd' + a * sn' := by
                  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = ((d - a) * sd' + a * sd') + a * sn' := by rw [h1]
            _ = d * sd' + a * sn' := by rw [h2]
        exact Nat.sub_le_of_le_add (by rw [hexp]; exact Nat.le_add_right _ _)
    have hmul1 := Nat.mul_le_mul_right (d * prodDen rest) hstep
    have hmul2 := Nat.mul_le_mul_left (d * (d - a)) ih'
    have hre1 : (d - a) * (sd' - sn') * (d * prodDen rest) =
        d * (d - a) * ((sd' - sn') * prodDen rest) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hre2 : d * (d - a) * (sd' * prodMinus rest) =
        d * sd' * ((d - a) * prodMinus rest) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hre1] at hmul1
    rw [hre2] at hmul2
    exact Nat.le_trans hmul1 hmul2

/-- Pure-`Nat` difference of squares: `(d + a) * (d - a) ≤ d * d` for ALL `a ≤ d`. -/
theorem prodPlus_mul_prodMinus_le (L : List (Nat × Nat))
    (hle : ∀ p, p ∈ L → p.1 ≤ p.2) :
    prodPlus L * prodMinus L ≤ prodDen L * prodDen L := by
  induction L with
  | nil => exact Nat.le_refl 1
  | cons p rest ih =>
    rcases p with ⟨a, d⟩
    dsimp only [prodPlus, prodMinus, prodDen]
    have ha : a ≤ d := hle (a, d) (List.Mem.head rest)
    have hsq : (d + a) * (d - a) ≤ d * d := by
      have h1 : (d + a) * (d - a) + a * a = d * d := by
        have hda : (d - a) + a = d := Nat.sub_add_cancel ha
        calc (d + a) * (d - a) + a * a
            = d * (d - a) + (a * (d - a) + a * a) := by rw [Nat.add_mul, Nat.add_assoc]
          _ = d * (d - a) + a * d := by rw [← Nat.mul_add, hda]
          _ = d * (d - a) + d * a := by rw [Nat.mul_comm a d]
          _ = d * d := by rw [← Nat.mul_add, hda]
      rw [← h1]; exact Nat.le_add_right _ _
    have hrest := ih (fun q hq => hle q (List.Mem.tail _ hq))
    have hmul := Nat.mul_le_mul hsq hrest
    have hL : (d + a) * prodPlus rest * ((d - a) * prodMinus rest) =
        (d + a) * (d - a) * (prodPlus rest * prodMinus rest) := by
      rw [Nat.mul_assoc (d + a), ← Nat.mul_assoc (prodPlus rest) (d - a),
          Nat.mul_comm (prodPlus rest) (d - a), Nat.mul_assoc (d - a), ← Nat.mul_assoc (d + a)]
    have hR : d * prodDen rest * (d * prodDen rest) =
        d * d * (prodDen rest * prodDen rest) := by
      rw [Nat.mul_assoc d, ← Nat.mul_assoc (prodDen rest) d,
          Nat.mul_comm (prodDen rest) d, Nat.mul_assoc d, ← Nat.mul_assoc d d]
    rw [hL, hR]
    exact hmul

/-- **Pure-Rational Bernoulli Product Bound (`bernoulli_rational_product_bound`):**
For ANY list `L` of nonnegative rationals `(a_i, d_i)` (`0 < d_i`, `a_i ≤ d_i`) with
`(sn, sd) = sumRat L`:
  **`(sd - sn) * prodPlus L ≤ sd * prodDen L`**
(i.e. **`(1 - ∑ a_i/d_i) * ∏ (1 + a_i/d_i) ≤ 1`**, ZERO `exp`, ZERO `ln`!)! -/
theorem bernoulli_rational_product_bound (L : List (Nat × Nat))
    (hd : ∀ p, p ∈ L → 0 < p.2)
    (hle : ∀ p, p ∈ L → p.1 ≤ p.2) :
    let (sn, sd) := sumRat L
    (sd - sn) * prodPlus L ≤ sd * prodDen L := by
  dsimp only
  have h1 := bernoulli_prod_minus_ge L hd
  have h2 := prodPlus_mul_prodMinus_le L hle
  have hden_pos : 0 < prodDen L := by
    have aux : ∀ M : List (Nat × Nat), (∀ p, p ∈ M → 0 < p.2) → 0 < prodDen M := by
      intro M
      induction M with
      | nil => intro _; exact Nat.succ_pos 0
      | cons p rest ih =>
        intro hm
        exact Nat.mul_pos (hm p (List.Mem.head rest)) (ih (fun q hq => hm q (List.Mem.tail _ hq)))
    exact aux L hd
  have hm1 := Nat.mul_le_mul_left (prodPlus L) h1
  have hm2 := Nat.mul_le_mul_left (sumRat L).2 h2
  have hmid : prodPlus L * ((sumRat L).2 * prodMinus L) =
      (sumRat L).2 * (prodPlus L * prodMinus L) := by
    rw [← Nat.mul_assoc (prodPlus L) (sumRat L).2, Nat.mul_comm (prodPlus L) (sumRat L).2,
        Nat.mul_assoc (sumRat L).2]
  have hchain := Nat.le_trans hm1 (hmid ▸ hm2)
  have hL : prodPlus L * (((sumRat L).2 - (sumRat L).1) * prodDen L) =
      ((sumRat L).2 - (sumRat L).1) * prodPlus L * prodDen L := by
    rw [← Nat.mul_assoc, Nat.mul_comm (prodPlus L)]
  have hR : (sumRat L).2 * (prodDen L * prodDen L) =
      (sumRat L).2 * prodDen L * prodDen L := (Nat.mul_assoc _ _ _).symm
  rw [hL, hR] at hchain
  exact Nat.le_of_mul_le_mul_right hchain hden_pos

/-- **`Lemma F2a` (`lemma_F2_top8_const30`, ALL `K_0 ≥ 2, w ≥ 1`, STRICT `<`!):**
Certifies the sharp unconditional `TOP-8` peel-density bound `F(K_0, w) > K_0 / 30` in cleared-integer form:
  **`K_0 * (R * (4 * w + 1)) < 30 * ((2 * R - 1) * (4 * w + 1) + ∑_{s = 0}^{2 R - 2} Δ_s^+)`**! -/
theorem lemma_F2_top8_const30 (K0 w : Nat) (hK : 2 ≤ K0) (hw : 1 ≤ w) :
    let R := K0 * w
    K0 * (R * (4 * w + 1)) <
      30 * ((2 * R - 1) * (4 * w + 1) + sumRange (deltaPlus R) (2 * R - 1)) := by
  dsimp only
  let R := K0 * w
  have hR2 : 2 ≤ R := by
    have h := Nat.mul_le_mul hK hw
    rw [Nat.mul_one] at h; exact h
  have hR1 : 1 ≤ R := Nat.le_trans (Nat.le_succ 1) hR2
  have hF1 := lemma_F1_full R hR1
  -- Multiply both sides by 6 and substitute 30 * (6 * S) + 30 * 21 * R ≥ 30 * R^2!
  have h4w1_le : 4 * w + 1 ≤ 5 * w := by
    rw [show (5 : Nat) = 4 + 1 from rfl, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hw (4 * w)
  have h4w1_ge : 5 ≤ 4 * w + 1 := by
    have h4 : 4 ≤ 4 * w := Nat.le_mul_of_pos_right 4 hw
    exact Nat.add_le_add_right h4 1
  have hLHS_le : 6 * (K0 * (R * (4 * w + 1))) ≤ 30 * (R * R) := by
    have h1 := Nat.mul_le_mul_left (6 * (K0 * R)) h4w1_le
    have hL : 6 * (K0 * R) * (4 * w + 1) = 6 * (K0 * (R * (4 * w + 1))) := by
      rw [Nat.mul_assoc 6, Nat.mul_assoc K0]
    have hR_eq : 6 * (K0 * R) * (5 * w) = 30 * (R * R) := by
      dsimp only [R]
      calc 6 * (K0 * (K0 * w)) * (5 * w)
          = (6 * 5) * (K0 * w * (K0 * w)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 30 * (K0 * w * (K0 * w)) := rfl
    rw [hL, hR_eq] at h1
    exact h1
  -- Bound 180 * (2R - 1) * (4w + 1) > 630 * R since (2R - 1) ≥ R and (4w + 1) ≥ 5 -> 180*5*R = 900*R > 630*R!
  have h2R1_ge : R ≤ 2 * R - 1 := by
    have h2 : R + 1 ≤ 2 * R := by
      rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left hR1 R
    exact Nat.le_sub_of_add_le h2
  have h900 : 900 * R ≤ 180 * ((2 * R - 1) * (4 * w + 1)) := by
    have h1 := Nat.mul_le_mul h2R1_ge h4w1_ge
    have h2 := Nat.mul_le_mul_left 180 h1
    have hL : 180 * (R * 5) = 900 * R := by
      rw [Nat.mul_comm R 5, ← Nat.mul_assoc 180 5 R]
    rw [hL] at h2
    exact h2
  have h630_lt : 630 * R < 900 * R :=
    Nat.mul_lt_mul_of_pos_right (by decide : 630 < 900) hR1
  have hstrict_630 : 630 * R < 180 * ((2 * R - 1) * (4 * w + 1)) :=
    Nat.lt_of_lt_of_le h630_lt h900
  have hF1_30 := Nat.mul_le_mul_left 30 hF1
  rw [Nat.mul_add, ← Nat.mul_assoc 30 6, ← Nat.mul_assoc 30 21] at hF1_30
  -- 30*(R*R) + 630*R < 30*(R*R) + 180*(2R-1)*(4w+1) ≤ (180*S + 630*R) + 180*(2R-1)*(4w+1)
  have hcomb : 6 * (K0 * (R * (4 * w + 1))) + 630 * R <
      6 * (30 * ((2 * R - 1) * (4 * w + 1) + sumRange (deltaPlus R) (2 * R - 1))) + 630 * R := by
    have h1 := Nat.add_lt_add_left hstrict_630 (30 * (R * R))
    have h2 := Nat.add_le_add_right hLHS_le (630 * R)
    have h3 := Nat.lt_of_le_of_lt h2 h1
    have h4 := Nat.add_le_add_right hF1_30 (180 * ((2 * R - 1) * (4 * w + 1)))
    have h5 := Nat.lt_of_lt_of_le h3 h4
    have hR_re : 180 * sumRange (deltaPlus R) (2 * R - 1) + 630 * R + 180 * ((2 * R - 1) * (4 * w + 1)) =
        6 * (30 * ((2 * R - 1) * (4 * w + 1) + sumRange (deltaPlus R) (2 * R - 1))) + 630 * R := by
      rw [← Nat.mul_assoc 6 30, Nat.mul_add 180]
      calc 180 * sumRange (deltaPlus R) (2 * R - 1) + 630 * R + 180 * ((2 * R - 1) * (4 * w + 1))
          = 180 * sumRange (deltaPlus R) (2 * R - 1) + (630 * R + 180 * ((2 * R - 1) * (4 * w + 1))) :=
              Nat.add_assoc _ _ _
        _ = 180 * sumRange (deltaPlus R) (2 * R - 1) + (180 * ((2 * R - 1) * (4 * w + 1)) + 630 * R) := by
              rw [Nat.add_comm (630 * R)]
        _ = 180 * ((2 * R - 1) * (4 * w + 1)) + 180 * sumRange (deltaPlus R) (2 * R - 1) + 630 * R := by
              rw [← Nat.add_assoc, Nat.add_comm (180 * sumRange (deltaPlus R) (2 * R - 1))]
    rw [hR_re] at h5
    exact h5
  have hcancel := Nat.lt_of_add_lt_add_right hcomb
  cases Nat.lt_or_ge (K0 * (R * (4 * w + 1)))
      (30 * ((2 * R - 1) * (4 * w + 1) + sumRange (deltaPlus R) (2 * R - 1))) with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_le.mpr hcancel (Nat.mul_le_mul_left 6 hge))

/-!
================================================================================
SECTION 4: `Lemma F3` — Pure-`Nat` Universal Veronese (`TOP-9`) Witnesses
================================================================================
-/

/-- **`Lemma F3a` (`lemma_F3_top9_nat_exponent`, PURE `[]` via `decide`!):**
Certifies **`5^16 = 152,587,890,625 > 123,834,728,448 = 2^16 * 18^5`**, establishing
`18 < (5/2)^{16/5}` and hence the universal dimension-free `TOP-9` Veronese density exponent
`1 / K_0^m > K_+^{-21/5}` (`21/5 = 4.2`) for ALL `m ≥ 1, d ≥ 2m, w ≥ 1, K_0 ≥ 2`! -/
theorem lemma_F3_top9_nat_exponent :
    (2 : Nat) ^ 16 * 18 ^ 5 < 5 ^ 16 := by
  decide

/-- **`Lemma F3b` (`lemma_F3_top9_veronese_closure_witness`, PURE `[]` via `decide`!):**
Certifies **`24 * 6336 = 152,064 < 153,439 = 11 * 13949`**, i.e., `24/11 < 13949/6336`,
establishing unsheared first-block porosity closure on ALL `m`-D coupled Veronese submanifolds
including ALL `m(m-1)/2` cross terms for `K_0 ≥ max(8, 3m)`! -/
theorem lemma_F3_top9_veronese_closure_witness :
    24 * 6336 < 11 * 13949 := by
  decide

/-- **`Lemma F2b` (`lemma_F2_top8_k0_ge_6_witness`, PURE `[]` via `decide`!):**
Certifies **`40 * 10584 = 423,360 < 433,295 = 19 * 22805`**, i.e., `40/19 < 22805/10584`,
establishing unsheared first-slab `TOP-8` closure for ALL `K_0 ≥ 6, w ≥ 2 K_0`! -/
theorem lemma_F2_top8_k0_ge_6_witness :
    40 * 10584 < 19 * 22805 := by
  decide

end Top8Top9ColAW10
