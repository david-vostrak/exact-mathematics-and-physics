-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import BooleanComplexityQuartet.ComplexityMeasures

namespace BooleanComplexityQuartet

/-! ## Universal Bonami (4, 2) Hypercontractivity Lemma (ALL `n, d : Nat`) -/

/-- Exact Integer Bonami (4, 2) Hypercontractivity Lemma (ALL `n, d : Nat`):
    For every `q : {0, 1}^n → ℤ` of Fourier degree `≤ d`,
    `2^n ∑_x q(x)^4 ≤ 9^d · (∑_x q(x)^2)^2`. -/
theorem bonami_hypercontractivity_4_2 : {n d : Nat} → {q : BoolVec n → Int} →
    HasDegLe q d →
    (2 ^ n : Nat) * sumCube (fun x => (q x) ^ 4) ≤
      (9 ^ d : Nat) * (sumCube (fun x => q x * q x)) ^ 2
  | 0, d, q, _ => by
    simp only [sumCube, Nat.pow_zero, Int.ofNat_one, Int.one_mul]
    let v := q (fun i => Fin.elim0 i)
    have hv : v ^ 4 = (v * v) ^ 2 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    rw [hv]
    have h1 : (1 : Int) ≤ (9 ^ d : Nat) := by
      have : 1 ≤ 9 ^ d := Nat.pow_pos (by omega : 0 < 9)
      omega
    have hnn : 0 ≤ (v * v) ^ 2 := by
      have hsq : (v * v) ^ 2 = (v * v) * (v * v) := by simp [Int.pow_succ]
      rw [hsq]; exact int_sq_nonneg _
    have hmul := Int.mul_le_mul_of_nonneg_right h1 hnn
    simpa using hmul
  | n + 1, 0, q, hdeg => by
    have hfd0 : fourierDeg q = 0 := by
      have := fourierDeg_le_of_hasDegLe hdeg; omega
    have hconst := (fourierDeg_eq_zero_iff_const q).mp hfd0
    let c := q zeroVec
    have hq : ∀ x, q x = c := fun x => hconst x zeroVec
    have h4 : sumCube (fun x => (q x) ^ 4) = (2 ^ (n + 1) : Nat) * (c ^ 4) := by
      rw [sumCube_congr (fun x => by rw [hq x]), sumCube_const]
    have h2 : sumCube (fun x => q x * q x) = (2 ^ (n + 1) : Nat) * (c * c) := by
      rw [sumCube_congr (fun x => by rw [hq x]), sumCube_const]
    rw [h4, h2, Nat.pow_zero, Int.ofNat_one, Int.one_mul]
    have hc4 : c ^ 4 = (c * c) * (c * c) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have hsq : (((2 ^ (n + 1) : Nat) : Int) * (c * c)) ^ 2 =
        (((2 ^ (n + 1) : Nat) : Int) * ((2 ^ (n + 1) : Nat) : Int)) * ((c * c) * (c * c)) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    rw [hc4, hsq]
    have heq : ((2 ^ (n + 1) : Nat) : Int) * (((2 ^ (n + 1) : Nat) : Int) * ((c * c) * (c * c))) =
        (((2 ^ (n + 1) : Nat) : Int) * ((2 ^ (n + 1) : Nat) : Int)) * ((c * c) * (c * c)) := by
      ac_rfl
    rw [heq]; exact Int.le_refl _
  | n + 1, d + 1, q, hdeg => by
    let U : BoolVec n → Int := fun x => q (consBit false x) + q (consBit true x)
    let V : BoolVec n → Int := fun x => q (consBit false x) - q (consBit true x)
    have hdegU : HasDegLe U (d + 1) := by
      intro S hgt
      change walsh (fun x => q (consBit false x) + q (consBit true x)) S = 0
      rw [walsh_add, ← walsh_consBit_false]
      exact hdeg (consBit false S) (by simp [hgt])
    have hdegV : HasDegLe V d := by
      intro S hgt
      change walsh (fun x => q (consBit false x) - q (consBit true x)) S = 0
      rw [walsh_sub, ← walsh_consBit_true]
      exact hdeg (consBit true S) (by simp; omega)
    have ihU := bonami_hypercontractivity_4_2 (q := U) hdegU
    have ihV := bonami_hypercontractivity_4_2 (q := V) hdegV
    let A := sumCube (fun x => U x * U x)
    let B := sumCube (fun x => V x * V x)
    have hA_nn : 0 ≤ A := sumCube_nonneg (fun x => int_sq_nonneg _)
    have hB_nn : 0 ≤ B := sumCube_nonneg (fun x => int_sq_nonneg _)
    -- Cauchy-Schwarz bound on `2^n ∑ U^2 V^2`:
    have hUV : (2 ^ n : Nat) * sumCube (fun x => (U x * U x) * (V x * V x)) ≤
        3 * (9 ^ d : Nat) * A * B := by
      have hcs := cauchy_schwarz_cube (fun x => U x * U x) (fun x => V x * V x)
      have hU4 : sumCube (fun x => (U x * U x) * (U x * U x)) = sumCube (fun x => (U x) ^ 4) :=
        sumCube_congr (fun x => by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl)
      have hV4 : sumCube (fun x => (V x * V x) * (V x * V x)) = sumCube (fun x => (V x) ^ 4) :=
        sumCube_congr (fun x => by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl)
      rw [hU4, hV4] at hcs
      have hcs_sq : (sumCube (fun x => (U x * U x) * (V x * V x))) ^ 2 =
          sumCube (fun x => (U x * U x) * (V x * V x)) * sumCube (fun x => (U x * U x) * (V x * V x)) := by
        simp [Int.pow_succ]
      rw [hcs_sq] at hcs
      have h2n_nn : (0 : Int) ≤ (2 ^ n : Nat) := Int.natCast_nonneg _
      have hmul_2n := Int.mul_le_mul_of_nonneg_left hcs (int_sq_nonneg (2 ^ n : Nat))
      have hL : (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) *
          (sumCube (fun x => (U x * U x) * (V x * V x)) * sumCube (fun x => (U x * U x) * (V x * V x))) =
          (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x * U x) * (V x * V x))) *
          (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x * U x) * (V x * V x))) := by ac_rfl
      have hR : (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) *
          (sumCube (fun x => (U x) ^ 4) * sumCube (fun x => (V x) ^ 4)) =
          (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x) ^ 4)) *
          (((2 ^ n : Nat) : Int) * sumCube (fun x => (V x) ^ 4)) := by ac_rfl
      rw [hL, hR] at hmul_2n
      have hU_nn : 0 ≤ ((2 ^ n : Nat) : Int) * sumCube (fun x => (U x) ^ 4) :=
        Int.mul_nonneg h2n_nn (sumCube_nonneg (fun x => by
          have h4 : (U x) ^ 4 = (U x * U x) * (U x * U x) := by simp [Int.pow_succ]; ac_rfl
          rw [h4]; exact int_sq_nonneg _))
      have hV_nn : 0 ≤ ((2 ^ n : Nat) : Int) * sumCube (fun x => (V x) ^ 4) :=
        Int.mul_nonneg h2n_nn (sumCube_nonneg (fun x => by
          have h4 : (V x) ^ 4 = (V x * V x) * (V x * V x) := by simp [Int.pow_succ]; ac_rfl
          rw [h4]; exact int_sq_nonneg _))
      have h9V_nn : 0 ≤ ((9 ^ d : Nat) : Int) * B ^ 2 :=
        Int.mul_nonneg (Int.natCast_nonneg _) (by
          have : B ^ 2 = B * B := by simp [Int.pow_succ]
          rw [this]; exact int_sq_nonneg _)
      have hprod : (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x) ^ 4)) *
          (((2 ^ n : Nat) : Int) * sumCube (fun x => (V x) ^ 4)) ≤
          (((9 ^ (d + 1) : Nat) : Int) * A ^ 2) * (((9 ^ d : Nat) : Int) * B ^ 2) :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_left ihV hU_nn)
          (Int.mul_le_mul_of_nonneg_right ihU h9V_nn)
      have hRsq : (((9 ^ (d + 1) : Nat) : Int) * A ^ 2) * (((9 ^ d : Nat) : Int) * B ^ 2) =
          (3 * ((9 ^ d : Nat) : Int) * A * B) * (3 * ((9 ^ d : Nat) : Int) * A * B) := by
        have h9 : ((9 ^ (d + 1) : Nat) : Int) = 9 * ((9 ^ d : Nat) : Int) := by
          rw [Nat.pow_succ]; push_cast; exact Int.mul_comm _ _
        have h33 : (3 : Int) * 3 = 9 := rfl
        have hA2 : A ^ 2 = A * A := by simp [Int.pow_succ]
        have hB2 : B ^ 2 = B * B := by simp [Int.pow_succ]
        rw [h9, hA2, hB2]
        calc (9 * ((9 ^ d : Nat) : Int) * (A * A)) * (((9 ^ d : Nat) : Int) * (B * B))
            = (3 * 3) * (((9 ^ d : Nat) : Int) * ((9 ^ d : Nat) : Int) * (A * A) * (B * B)) := by rw [h33]; ac_rfl
          _ = (3 * ((9 ^ d : Nat) : Int) * A * B) * (3 * ((9 ^ d : Nat) : Int) * A * B) := by ac_rfl
      have hsq_le := Int.le_trans hmul_2n (hRsq ▸ hprod)
      apply int_le_of_sq_le_sq
      · exact Int.mul_nonneg h2n_nn (sumCube_nonneg (fun x => Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)))
      · exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) hA_nn) hB_nn
      · exact hsq_le
    -- Expand `16 * sumCube (q^4)` and `4 * sumCube (q^2)` in terms of `U` and `V`:
    have hq4_expand : 16 * sumCube (fun x => (q x) ^ 4) =
        2 * sumCube (fun x => (U x) ^ 4) +
        12 * sumCube (fun x => (U x * U x) * (V x * V x)) +
        2 * sumCube (fun x => (V x) ^ 4) := by
      simp only [sumCube]
      rw [← sumCube_add, ← sumCube_mul_left, ← sumCube_mul_left, ← sumCube_mul_left,
          ← sumCube_mul_left, ← sumCube_add, ← sumCube_add]
      apply sumCube_congr
      intro x
      let a := q (consBit false x)
      let b := q (consBit true x)
      change 16 * (a ^ 4 + b ^ 4) =
        2 * (a + b) ^ 4 + 12 * (((a + b) * (a + b)) * ((a - b) * (a - b))) + 2 * (a - b) ^ 4
      have ha4 : a ^ 4 = a * a * a * a := by simp [Int.pow_succ]
      have hb4 : b ^ 4 = b * b * b * b := by simp [Int.pow_succ]
      have hadd2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; have : b * a = a * b := Int.mul_comm _ _; rw [this]; omega
      have hsub2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have : b * a = a * b := Int.mul_comm _ _; rw [this]; omega
      have hadd4 : (a + b) ^ 4 = (a * a + b * b) * (a * a + b * b) +
          4 * ((a * a + b * b) * (a * b)) + 4 * ((a * b) * (a * b)) := by
        have h4 : (a + b) ^ 4 = ((a + b) * (a + b)) * ((a + b) * (a + b)) := by
          simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
        rw [h4, hadd2]
        have heq : a * a + 2 * (a * b) + b * b = (a * a + b * b) + 2 * (a * b) := by omega
        rw [heq]
        let S := a * a + b * b
        let P := 2 * (a * b)
        change (S + P) * (S + P) = S * S + 4 * (S * (a * b)) + 4 * ((a * b) * (a * b))
        have hmul_sp : (S + P) * (S + P) = S * S + S * P + P * S + P * P := by
          rw [Int.add_mul, Int.mul_add S S P, Int.mul_add P S P]; omega
        rw [hmul_sp]
        have e1 : S * P = 2 * (S * (a * b)) := by simp only [P]; ac_rfl
        have e2 : P * S = 2 * (S * (a * b)) := by simp only [P]; ac_rfl
        have e3 : P * P = 4 * ((a * b) * (a * b)) := by
          simp only [P]
          have : (2 : Int) * 2 = 4 := rfl
          calc _ = (2 * 2) * ((a * b) * (a * b)) := by ac_rfl
            _ = _ := by rw [this]
        rw [e1, e2, e3]; omega
      have hsub4 : (a - b) ^ 4 = (a * a + b * b) * (a * a + b * b) -
          4 * ((a * a + b * b) * (a * b)) + 4 * ((a * b) * (a * b)) := by
        have h4 : (a - b) ^ 4 = ((a - b) * (a - b)) * ((a - b) * (a - b)) := by
          simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
        rw [h4, hsub2]
        have heq : a * a - 2 * (a * b) + b * b = (a * a + b * b) - 2 * (a * b) := by omega
        rw [heq]
        let S := a * a + b * b
        let P := 2 * (a * b)
        change (S - P) * (S - P) = S * S - 4 * (S * (a * b)) + 4 * ((a * b) * (a * b))
        have hmul_sp : (S - P) * (S - P) = S * S - S * P - P * S + P * P := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        rw [hmul_sp]
        have e1 : S * P = 2 * (S * (a * b)) := by simp only [P]; ac_rfl
        have e2 : P * S = 2 * (S * (a * b)) := by simp only [P]; ac_rfl
        have e3 : P * P = 4 * ((a * b) * (a * b)) := by
          simp only [P]
          have : (2 : Int) * 2 = 4 := rfl
          calc _ = (2 * 2) * ((a * b) * (a * b)) := by ac_rfl
            _ = _ := by rw [this]
        rw [e1, e2, e3]; omega
      have hmid : ((a + b) * (a + b)) * ((a - b) * (a - b)) =
          (a * a + b * b) * (a * a + b * b) - 4 * ((a * b) * (a * b)) := by
        rw [hadd2, hsub2]
        have e1 : a * a + 2 * (a * b) + b * b = (a * a + b * b) + 2 * (a * b) := by omega
        have e2 : a * a - 2 * (a * b) + b * b = (a * a + b * b) - 2 * (a * b) := by omega
        rw [e1, e2]
        let S := a * a + b * b
        let P := 2 * (a * b)
        change (S + P) * (S - P) = S * S - 4 * ((a * b) * (a * b))
        have hmul_sp : (S + P) * (S - P) = S * S - S * P + P * S - P * P := by
          rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
        rw [hmul_sp]
        have p1 : P * S = S * P := Int.mul_comm _ _
        have p2 : P * P = 4 * ((a * b) * (a * b)) := by
          simp only [P]
          have : (2 : Int) * 2 = 4 := rfl
          calc _ = (2 * 2) * ((a * b) * (a * b)) := by ac_rfl
            _ = _ := by rw [this]
        rw [p1, p2]; omega
      have hss : (a * a + b * b) * (a * a + b * b) = a * a * a * a + 2 * ((a * b) * (a * b)) + b * b * b * b := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have p1 : (a * a) * (b * b) = (a * b) * (a * b) := by ac_rfl
        have p2 : (b * b) * (a * a) = (a * b) * (a * b) := by ac_rfl
        have p3 : (a * a) * (a * a) = a * a * a * a := by ac_rfl
        have p4 : (b * b) * (b * b) = b * b * b * b := by ac_rfl
        rw [p1, p2, p3, p4]; omega
      rw [ha4, hb4, hadd4, hsub4, hmid, hss]
      omega
    have hq2_expand : 2 * sumCube (fun x => q x * q x) = A + B := by
      simp only [sumCube, A, B, U, V]
      rw [← sumCube_add, ← sumCube_add, ← sumCube_mul_left]
      apply sumCube_congr
      intro x
      let a := q (consBit false x)
      let b := q (consBit true x)
      change 2 * (a * a + b * b) = (a + b) * (a + b) + (a - b) * (a - b)
      have e1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have e2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      rw [e1, e2]; omega
    -- Combine: multiply target by 16!
    have h16 : 16 * ((2 ^ (n + 1) : Nat) * sumCube (fun x => (q x) ^ 4)) ≤
        16 * ((9 ^ (d + 1) : Nat) * (sumCube (fun x => q x * q x)) ^ 2) := by
      have hpow2 : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
        rw [Nat.pow_succ]; omega
      have hpow9 : ((9 ^ (d + 1) : Nat) : Int) = 9 * ((9 ^ d : Nat) : Int) := by
        rw [Nat.pow_succ]; push_cast; exact Int.mul_comm _ _
      have hL : 16 * (((2 ^ (n + 1) : Nat) : Int) * sumCube (fun x => (q x) ^ 4)) =
          4 * (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x) ^ 4)) +
          24 * (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x * U x) * (V x * V x))) +
          4 * (((2 ^ n : Nat) : Int) * sumCube (fun x => (V x) ^ 4)) := by
        rw [hpow2]
        calc 16 * (2 * ((2 ^ n : Nat) : Int) * sumCube (fun x => (q x) ^ 4))
            = 2 * ((2 ^ n : Nat) : Int) * (16 * sumCube (fun x => (q x) ^ 4)) := by ac_rfl
          _ = 2 * ((2 ^ n : Nat) : Int) *
              (2 * sumCube (fun x => (U x) ^ 4) +
               12 * sumCube (fun x => (U x * U x) * (V x * V x)) +
               2 * sumCube (fun x => (V x) ^ 4)) := by rw [hq4_expand]
          _ = _ := by
              rw [Int.mul_add, Int.mul_add]
              have e1 : 2 * ((2 ^ n : Nat) : Int) * (2 * sumCube (fun x => (U x) ^ 4)) =
                  4 * (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x) ^ 4)) := by
                have : (2 : Int) * 2 = 4 := rfl
                calc _ = (2 * 2) * (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x) ^ 4)) := by ac_rfl
                  _ = _ := by rw [this]
              have e2 : 2 * ((2 ^ n : Nat) : Int) * (12 * sumCube (fun x => (U x * U x) * (V x * V x))) =
                  24 * (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x * U x) * (V x * V x))) := by
                have : (2 : Int) * 12 = 24 := rfl
                calc _ = (2 * 12) * (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x * U x) * (V x * V x))) := by ac_rfl
                  _ = _ := by rw [this]
              have e3 : 2 * ((2 ^ n : Nat) : Int) * (2 * sumCube (fun x => (V x) ^ 4)) =
                  4 * (((2 ^ n : Nat) : Int) * sumCube (fun x => (V x) ^ 4)) := by
                have : (2 : Int) * 2 = 4 := rfl
                calc _ = (2 * 2) * (((2 ^ n : Nat) : Int) * sumCube (fun x => (V x) ^ 4)) := by ac_rfl
                  _ = _ := by rw [this]
              rw [e1, e2, e3]
      have hR : 16 * (((9 ^ (d + 1) : Nat) : Int) * (sumCube (fun x => q x * q x)) ^ 2) =
          36 * (((9 ^ d : Nat) : Int) * (A * A)) +
          72 * (((9 ^ d : Nat) : Int) * (A * B)) +
          36 * (((9 ^ d : Nat) : Int) * (B * B)) := by
        have hsq : 4 * (sumCube (fun x => q x * q x)) ^ 2 = (A + B) * (A + B) := by
          rw [← hq2_expand]
          have h2 : (sumCube (fun x => q x * q x)) ^ 2 =
              sumCube (fun x => q x * q x) * sumCube (fun x => q x * q x) := by simp [Int.pow_succ]
          rw [h2]
          have : (2 : Int) * 2 = 4 := rfl
          calc 4 * (sumCube (fun x => q x * q x) * sumCube (fun x => q x * q x))
              = (2 * 2) * (sumCube (fun x => q x * q x) * sumCube (fun x => q x * q x)) := by rw [this]
            _ = (2 * sumCube (fun x => q x * q x)) * (2 * sumCube (fun x => q x * q x)) := by ac_rfl
        have hAB : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]; have : B * A = A * B := Int.mul_comm _ _; rw [this]; omega
        rw [hpow9]
        calc 16 * (9 * ((9 ^ d : Nat) : Int) * (sumCube (fun x => q x * q x)) ^ 2)
            = 36 * ((9 ^ d : Nat) : Int) * (4 * (sumCube (fun x => q x * q x)) ^ 2) := by
                have e1 : (16 : Int) * 9 = 36 * 4 := rfl
                calc _ = (16 * 9) * ((9 ^ d : Nat) : Int) * (sumCube (fun x => q x * q x)) ^ 2 := by ac_rfl
                  _ = (36 * 4) * ((9 ^ d : Nat) : Int) * (sumCube (fun x => q x * q x)) ^ 2 := by rw [e1]
                  _ = _ := by ac_rfl
          _ = 36 * ((9 ^ d : Nat) : Int) * (A * A + 2 * (A * B) + B * B) := by rw [hsq, hAB]
          _ = _ := by
                rw [Int.mul_add, Int.mul_add]
                have e1 : 36 * ((9 ^ d : Nat) : Int) * (A * A) = 36 * (((9 ^ d : Nat) : Int) * (A * A)) := by ac_rfl
                have e2 : 36 * ((9 ^ d : Nat) : Int) * (2 * (A * B)) = 72 * (((9 ^ d : Nat) : Int) * (A * B)) := by
                  have : (36 : Int) * 2 = 72 := rfl
                  calc _ = (36 * 2) * (((9 ^ d : Nat) : Int) * (A * B)) := by ac_rfl
                    _ = _ := by rw [this]
                have e3 : 36 * ((9 ^ d : Nat) : Int) * (B * B) = 36 * (((9 ^ d : Nat) : Int) * (B * B)) := by ac_rfl
                rw [e1, e2, e3]
      have h1 : 4 * (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x) ^ 4)) ≤
          36 * (((9 ^ d : Nat) : Int) * (A * A)) := by
        have hm := Int.mul_le_mul_of_nonneg_left ihU (by omega : (0 : Int) ≤ 4)
        have hA2 : A ^ 2 = A * A := by simp [Int.pow_succ]
        rw [hpow9, hA2] at hm
        have h36 : 4 * (9 * ((9 ^ d : Nat) : Int) * (A * A)) = 36 * (((9 ^ d : Nat) : Int) * (A * A)) := by
          have : (4 : Int) * 9 = 36 := rfl
          calc _ = (4 * 9) * (((9 ^ d : Nat) : Int) * (A * A)) := by ac_rfl
            _ = _ := by rw [this]
        rwa [h36] at hm
      have h2 : 24 * (((2 ^ n : Nat) : Int) * sumCube (fun x => (U x * U x) * (V x * V x))) ≤
          72 * (((9 ^ d : Nat) : Int) * (A * B)) := by
        have hm := Int.mul_le_mul_of_nonneg_left hUV (by omega : (0 : Int) ≤ 24)
        have h72 : 24 * (3 * ((9 ^ d : Nat) : Int) * A * B) = 72 * (((9 ^ d : Nat) : Int) * (A * B)) := by
          have : (24 : Int) * 3 = 72 := rfl
          calc _ = (24 * 3) * (((9 ^ d : Nat) : Int) * (A * B)) := by ac_rfl
            _ = _ := by rw [this]
        rwa [h72] at hm
      have h3 : 4 * (((2 ^ n : Nat) : Int) * sumCube (fun x => (V x) ^ 4)) ≤
          36 * (((9 ^ d : Nat) : Int) * (B * B)) := by
        have hm := Int.mul_le_mul_of_nonneg_left ihV (by omega : (0 : Int) ≤ 4)
        have hB2 : B ^ 2 = B * B := by simp [Int.pow_succ]
        rw [hB2] at hm
        have hB9_nn : 0 ≤ ((9 ^ d : Nat) : Int) * (B * B) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (int_sq_nonneg _)
        omega
      rw [hL, hR]; omega
    omega

/-! ## Exact Degree-1 & Affine Quartic Identities on `{0, 1}^n` (ALL `n : Nat`) -/

/-- Homogeneous linear evaluation `L_a(x) = ∑_i a_i χ_{e_i}(x)`. -/
def linEval {n : Nat} (a : Fin n → Int) (x : BoolVec n) : Int :=
  sumFin (fun i => a i * chi (singletonVec i) x)

theorem linEval_consBit {n : Nat} (a : Fin (n + 1) → Int) (b : Bool) (x : BoolVec n) :
    linEval a (consBit b x) =
      (if b then -a ⟨0, Nat.zero_lt_succ n⟩ else a ⟨0, Nat.zero_lt_succ n⟩) +
      linEval (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) x := by
  unfold linEval
  simp only [sumFin]
  congr 1
  · rw [chi_singleton]
    change a ⟨0, Nat.zero_lt_succ n⟩ * (if b = true then -1 else 1) = _
    cases b <;> simp
  · apply sumFin_congr
    intro i
    rw [chi_singleton, chi_singleton]
    rfl

theorem linEval_sq_sum : {n : Nat} → (a : Fin n → Int) →
    sumCube (fun x => linEval a x * linEval a x) =
      (2 ^ n : Nat) * sumFin (fun i => a i * a i)
  | 0, _ => by simp [sumCube, linEval, sumFin]
  | n + 1, a => by
    let a0 := a ⟨0, Nat.zero_lt_succ n⟩
    let atail : Fin n → Int := fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    simp only [sumCube, sumFin]
    have hsplit : sumCube (fun x => linEval a (consBit false x) * linEval a (consBit false x)) +
        sumCube (fun x => linEval a (consBit true x) * linEval a (consBit true x)) =
        2 * sumCube (fun _ : BoolVec n => a0 * a0) +
        2 * sumCube (fun x => linEval atail x * linEval atail x) := by
      rw [← sumCube_add, ← sumCube_mul_left, ← sumCube_mul_left, ← sumCube_add]
      apply sumCube_congr
      intro x
      rw [linEval_consBit a false x, linEval_consBit a true x]
      simp only [Bool.false_eq_true, ↓reduceIte]
      let g := linEval atail x
      change (a0 + g) * (a0 + g) + (-a0 + g) * (-a0 + g) = 2 * (a0 * a0) + 2 * (g * g)
      have e1 : (a0 + g) * (a0 + g) = a0 * a0 + a0 * g + g * a0 + g * g := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have e2 : (-a0 + g) * (-a0 + g) = a0 * a0 - a0 * g - g * a0 + g * g := by
        have h1 : (-a0 + g) * (-a0 + g) = (-a0) * (-a0) + (-a0) * g + g * (-a0) + g * g := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
        rw [h1, Int.neg_mul_neg, Int.neg_mul, Int.mul_neg]; omega
      rw [e1, e2]; omega
    rw [hsplit, sumCube_const, linEval_sq_sum atail]
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    rw [hpow, Int.mul_add]
    change 2 * (((2 ^ n : Nat) : Int) * (a0 * a0)) + 2 * (((2 ^ n : Nat) : Int) * sumFin (fun i => atail i * atail i)) =
      2 * ((2 ^ n : Nat) : Int) * (a0 * a0) + 2 * ((2 ^ n : Nat) : Int) * sumFin (fun i => atail i * atail i)
    rw [Int.mul_assoc, Int.mul_assoc]

/-- Exact Integer Quartic Identity for Linear Forms on `{0, 1}^n` (ALL `n : Nat`):
    `∑_x (∑_i a_i χ_i(x))^4 = 2^n · (3 (∑_i a_i^2)^2 - 2 ∑_i a_i^4)`. -/
theorem linEval_quartic_identity : {n : Nat} → (a : Fin n → Int) →
    sumCube (fun x => (linEval a x) ^ 4) =
      (2 ^ n : Nat) * (3 * (sumFin (fun i => a i * a i)) ^ 2 - 2 * sumFin (fun i => (a i) ^ 4))
  | 0, _ => by simp [sumCube, linEval, sumFin]
  | n + 1, a => by
    let a0 := a ⟨0, Nat.zero_lt_succ n⟩
    let atail : Fin n → Int := fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    simp only [sumCube]
    have hsplit : sumCube (fun x => (linEval a (consBit false x)) ^ 4) +
        sumCube (fun x => (linEval a (consBit true x)) ^ 4) =
        2 * sumCube (fun _ : BoolVec n => a0 ^ 4) +
        12 * (a0 * a0) * sumCube (fun x => linEval atail x * linEval atail x) +
        2 * sumCube (fun x => (linEval atail x) ^ 4) := by
      rw [← sumCube_add, ← sumCube_mul_left, ← sumCube_mul_left, ← sumCube_mul_left,
          ← sumCube_add, ← sumCube_add]
      apply sumCube_congr
      intro x
      rw [linEval_consBit a false x, linEval_consBit a true x]
      simp only [Bool.false_eq_true, ↓reduceIte]
      let g := linEval atail x
      change (a0 + g) ^ 4 + (-a0 + g) ^ 4 = 2 * a0 ^ 4 + 12 * (a0 * a0) * (g * g) + 2 * g ^ 4
      have hneg : -a0 + g = -(a0 - g) := by omega
      have hneg4 : (-a0 + g) ^ 4 = (a0 - g) ^ 4 := by
        rw [hneg]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
      rw [hneg4]
      have h1 : (a0 + g) * (a0 + g) = (a0 * a0 + g * g) + 2 * (a0 * g) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; have : g * a0 = a0 * g := Int.mul_comm _ _; rw [this]; omega
      have h2 : (a0 - g) * (a0 - g) = (a0 * a0 + g * g) - 2 * (a0 * g) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have : g * a0 = a0 * g := Int.mul_comm _ _; rw [this]; omega
      have h4a : (a0 + g) ^ 4 = ((a0 + g) * (a0 + g)) * ((a0 + g) * (a0 + g)) := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      have h4b : (a0 - g) ^ 4 = ((a0 - g) * (a0 - g)) * ((a0 - g) * (a0 - g)) := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      rw [h4a, h4b, h1, h2]
      let S := a0 * a0 + g * g
      let P := 2 * (a0 * g)
      have hsum4 : (S + P) * (S + P) + (S - P) * (S - P) = 2 * (S * S) + 2 * (P * P) := by
        have e1 : (S + P) * (S + P) = S * S + S * P + P * S + P * P := by
          rw [Int.add_mul, Int.mul_add S S P, Int.mul_add P S P]; omega
        have e2 : (S - P) * (S - P) = S * S - S * P - P * S + P * P := by
          rw [Int.sub_mul, Int.mul_sub S S P, Int.mul_sub P S P]; omega
        rw [e1, e2]; omega
      change (S + P) * (S + P) + (S - P) * (S - P) = _
      rw [hsum4]
      have hS2 : S * S = a0 ^ 4 + 2 * ((a0 * a0) * (g * g)) + g ^ 4 := by
        simp only [S]
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have pa : (a0 * a0) * (a0 * a0) = a0 ^ 4 := by simp [Int.pow_succ]; ac_rfl
        have pg : (g * g) * (g * g) = g ^ 4 := by simp [Int.pow_succ]; ac_rfl
        have pm : (g * g) * (a0 * a0) = (a0 * a0) * (g * g) := Int.mul_comm _ _
        rw [pa, pg, pm]; omega
      have hP2 : P * P = 4 * ((a0 * a0) * (g * g)) := by
        simp only [P]
        have : (2 : Int) * 2 = 4 := rfl
        calc _ = (2 * 2) * ((a0 * a0) * (g * g)) := by ac_rfl
          _ = _ := by rw [this]
      rw [hS2, hP2]
      have h12 : 12 * (a0 * a0) * (g * g) = 12 * ((a0 * a0) * (g * g)) := by ac_rfl
      rw [h12]; omega
    rw [hsplit, sumCube_const, linEval_sq_sum atail, linEval_quartic_identity atail]
    let S2 := sumFin (fun i => atail i * atail i)
    let S4 := sumFin (fun i => (atail i) ^ 4)
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    rw [hpow]
    change 2 * (((2 ^ n : Nat) : Int) * a0 ^ 4) +
        12 * (a0 * a0) * (((2 ^ n : Nat) : Int) * S2) +
        2 * (((2 ^ n : Nat) : Int) * (3 * S2 ^ 2 - 2 * S4)) =
      2 * ((2 ^ n : Nat) : Int) * (3 * (a0 * a0 + S2) ^ 2 - 2 * (a0 ^ 4 + S4))
    have hsq : (a0 * a0 + S2) ^ 2 = a0 ^ 4 + 2 * ((a0 * a0) * S2) + S2 ^ 2 := by
      have h1 : (a0 * a0 + S2) ^ 2 = (a0 * a0 + S2) * (a0 * a0 + S2) := by simp [Int.pow_succ]
      have h2 : S2 ^ 2 = S2 * S2 := by simp [Int.pow_succ]
      have h3 : (a0 * a0) * (a0 * a0) = a0 ^ 4 := by simp [Int.pow_succ]; ac_rfl
      rw [h1, h2, Int.add_mul, Int.mul_add, Int.mul_add, h3]
      have hc : S2 * (a0 * a0) = (a0 * a0) * S2 := Int.mul_comm _ _
      rw [hc]; omega
    rw [hsq]
    have e1 : 2 * (((2 ^ n : Nat) : Int) * a0 ^ 4) = 2 * ((2 ^ n : Nat) : Int) * a0 ^ 4 := by ac_rfl
    have e2 : 12 * (a0 * a0) * (((2 ^ n : Nat) : Int) * S2) =
        2 * ((2 ^ n : Nat) : Int) * (6 * ((a0 * a0) * S2)) := by
      have : (2 : Int) * 6 = 12 := rfl
      calc _ = (2 * 6) * ((2 ^ n : Nat) : Int) * ((a0 * a0) * S2) := by rw [this]; ac_rfl
        _ = _ := by ac_rfl
    have e3 : 2 * (((2 ^ n : Nat) : Int) * (3 * S2 ^ 2 - 2 * S4)) =
        2 * ((2 ^ n : Nat) : Int) * (3 * S2 ^ 2 - 2 * S4) := by ac_rfl
    rw [e1, e2, e3, ← Int.mul_add, ← Int.mul_add]
    congr 1; omega

/-- Odd symmetry of `linEval`: `L_a(x ⊕ 1) = -L_a(x)`. -/
theorem linEval_flip_all {n : Nat} (a : Fin n → Int) (x : BoolVec n) :
    linEval a (xorVec x oneVec) = -linEval a x := by
  unfold linEval
  have hneg : ∀ {m : Nat} (g : Fin m → Int), sumFin (fun i => -g i) = -sumFin g := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro g; simp only [sumFin, ih]; omega
  rw [← hneg]
  apply sumFin_congr
  intro i
  rw [← chi_mul_right, chi_singleton, chi_singleton]
  simp only [oneVec, ↓reduceIte, Int.mul_neg, Int.mul_one]

theorem sumCube_linEval_eq_zero {n : Nat} (a : Fin n → Int) :
    sumCube (fun x => linEval a x) = 0 := by
  have hs := sumCube_xor_shift oneVec (fun x => linEval a x)
  have hneg : sumCube (fun x => linEval a (xorVec x oneVec)) = -sumCube (fun x => linEval a x) := by
    rw [sumCube_congr (fun x => linEval_flip_all a x), sumCube_neg]
  omega

theorem sumCube_linEval_cube_eq_zero {n : Nat} (a : Fin n → Int) :
    sumCube (fun x => (linEval a x) ^ 3) = 0 := by
  have hs := sumCube_xor_shift oneVec (fun x => (linEval a x) ^ 3)
  have hneg : sumCube (fun x => (linEval a (xorVec x oneVec)) ^ 3) =
      -sumCube (fun x => (linEval a x) ^ 3) := by
    have hpt : ∀ x, (linEval a (xorVec x oneVec)) ^ 3 = -((linEval a x) ^ 3) := by
      intro x
      rw [linEval_flip_all a x]
      simp [Int.pow_succ, Int.neg_mul, Int.mul_neg]
    rw [sumCube_congr hpt, sumCube_neg]
  omega

/-- Integer-scaled homogeneous degree-1 part of `f`: `2^n f^{=1}(x) = ∑_i f̂({i}) χ_i(x)`. -/
def deg1Part {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) : Int :=
  linEval (fun i => walsh f (singletonVec i)) x

/-- Integer-scaled degree-`≤ 1` affine part of `f`: `2^n f^{≤ 1}(x) = f̂(∅) + ∑_i f̂({i}) χ_i(x)`. -/
def affPart {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) : Int :=
  walsh f zeroVec + deg1Part f x

/-- Exact Degree-1 Quartic Identity for any `f : {0, 1}^n → ℤ` (ALL `n : Nat`):
    `∑_x (2^n f^{=1}(x))^4 = 2^n · (3 (∑_i f̂({i})^2)^2 - 2 ∑_i f̂({i})^4)`. -/
theorem degree1_quartic_identity {n : Nat} (f : BoolVec n → Int) :
    sumCube (fun x => (deg1Part f x) ^ 4) =
      (2 ^ n : Nat) *
        (3 * (sumFin (fun i => walsh f (singletonVec i) * walsh f (singletonVec i))) ^ 2 -
         2 * sumFin (fun i => (walsh f (singletonVec i)) ^ 4)) :=
  linEval_quartic_identity (fun i => walsh f (singletonVec i))

/-- Exact Affine Quartic Identity for any `f : {0, 1}^n → ℤ` (ALL `n : Nat`):
    `∑_x (2^n f^{≤ 1}(x))^4 = 2^n · (3 (W_0 + W_1)^2 - 2 (f̂(∅)^4 + ∑_i f̂({i})^4))`. -/
theorem affine_quartic_identity {n : Nat} (f : BoolVec n → Int) :
    let a0 := walsh f zeroVec
    let W1 := sumFin (fun i => walsh f (singletonVec i) * walsh f (singletonVec i))
    let F4 := sumFin (fun i => (walsh f (singletonVec i)) ^ 4)
    sumCube (fun x => (affPart f x) ^ 4) =
      (2 ^ n : Nat) * (3 * (a0 * a0 + W1) ^ 2 - 2 * (a0 ^ 4 + F4)) := by
  intro a0 W1 F4
  let a : Fin n → Int := fun i => walsh f (singletonVec i)
  have hexp : ∀ x, (affPart f x) ^ 4 =
      a0 ^ 4 + 4 * (a0 ^ 3) * linEval a x + 6 * (a0 * a0) * (linEval a x * linEval a x) +
      4 * a0 * (linEval a x) ^ 3 + (linEval a x) ^ 4 := by
    intro x
    let L := linEval a x
    change (a0 + L) ^ 4 = a0 ^ 4 + 4 * a0 ^ 3 * L + 6 * (a0 * a0) * (L * L) + 4 * a0 * L ^ 3 + L ^ 4
    have h4 : (a0 + L) ^ 4 = ((a0 + L) * (a0 + L)) * ((a0 + L) * (a0 + L)) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have h2 : (a0 + L) * (a0 + L) = a0 * a0 + 2 * (a0 * L) + L * L := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; have : L * a0 = a0 * L := Int.mul_comm _ _; rw [this]; omega
    rw [h4, h2, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add]
    have p4a : (a0 * a0) * (a0 * a0) = a0 ^ 4 := by simp [Int.pow_succ]; ac_rfl
    have p4L : (L * L) * (L * L) = L ^ 4 := by simp [Int.pow_succ]; ac_rfl
    have p3a1 : (a0 * a0) * (2 * (a0 * L)) = 2 * a0 ^ 3 * L := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have p3a2 : (2 * (a0 * L)) * (a0 * a0) = 2 * a0 ^ 3 * L := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have p3L1 : (2 * (a0 * L)) * (L * L) = 2 * a0 * L ^ 3 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have p3L2 : (L * L) * (2 * (a0 * L)) = 2 * a0 * L ^ 3 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have p2a : (a0 * a0) * (L * L) = (a0 * a0) * (L * L) := rfl
    have p2b : (L * L) * (a0 * a0) = (a0 * a0) * (L * L) := Int.mul_comm _ _
    have p2c : (2 * (a0 * L)) * (2 * (a0 * L)) = 4 * ((a0 * a0) * (L * L)) := by
      have : (2 : Int) * 2 = 4 := rfl
      calc _ = (2 * 2) * ((a0 * a0) * (L * L)) := by ac_rfl
        _ = _ := by rw [this]
    have p4c : 4 * a0 ^ 3 * L = 2 * a0 ^ 3 * L + 2 * a0 ^ 3 * L := by
      have : (4 : Int) * a0 ^ 3 = 2 * a0 ^ 3 + 2 * a0 ^ 3 := by omega
      rw [this, Int.add_mul]
    have p4d : 4 * a0 * L ^ 3 = 2 * a0 * L ^ 3 + 2 * a0 * L ^ 3 := by
      have : (4 : Int) * a0 = 2 * a0 + 2 * a0 := by omega
      rw [this, Int.add_mul]
    have p6 : 6 * (a0 * a0) * (L * L) = 6 * ((a0 * a0) * (L * L)) := by ac_rfl
    rw [p4a, p4L, p3a1, p3a2, p3L1, p3L2, p2b, p2c, p4c, p4d, p6]
    omega
  rw [sumCube_congr hexp, sumCube_add, sumCube_add, sumCube_add, sumCube_add,
      sumCube_const, sumCube_mul_left, sumCube_mul_left, sumCube_mul_left,
      sumCube_linEval_eq_zero a, sumCube_linEval_cube_eq_zero a,
      linEval_sq_sum a, linEval_quartic_identity a]
  have hsq : (a0 * a0 + W1) ^ 2 = a0 ^ 4 + 2 * ((a0 * a0) * W1) + W1 ^ 2 := by
    have h1 : (a0 * a0 + W1) ^ 2 = (a0 * a0 + W1) * (a0 * a0 + W1) := by simp [Int.pow_succ]
    have h2 : W1 ^ 2 = W1 * W1 := by simp [Int.pow_succ]
    have h3 : (a0 * a0) * (a0 * a0) = a0 ^ 4 := by simp [Int.pow_succ]; ac_rfl
    rw [h1, h2, Int.add_mul, Int.mul_add, Int.mul_add, h3]
    have hc : W1 * (a0 * a0) = (a0 * a0) * W1 := Int.mul_comm _ _
    rw [hc]; omega
  rw [hsq]
  have e6 : 6 * (a0 * a0) * (((2 ^ n : Nat) : Int) * W1) =
      ((2 ^ n : Nat) : Int) * (6 * ((a0 * a0) * W1)) := by ac_rfl
  change ((2 ^ n : Nat) : Int) * a0 ^ 4 + 4 * a0 ^ 3 * 0 +
      6 * (a0 * a0) * (((2 ^ n : Nat) : Int) * W1) + 4 * a0 * 0 +
      ((2 ^ n : Nat) : Int) * (3 * W1 ^ 2 - 2 * F4) =
    ((2 ^ n : Nat) : Int) * (3 * (a0 ^ 4 + 2 * ((a0 * a0) * W1) + W1 ^ 2) - 2 * (a0 ^ 4 + F4))
  rw [Int.mul_zero, Int.add_zero, Int.mul_zero, Int.add_zero, e6, ← Int.mul_add, ← Int.mul_add]
  congr 1; omega

/-! ## Universal Quantitative FKN Stability & Exact Degree-1 Dictator Rigidity -/

/-- Exact integer-scaled Fourier energy on weights `|S| > 1`: `4^n · W_{>1}[f] = ∑_{|S|>1} f̂(S)^2`. -/
def highWeightEnergy {n : Nat} (f : BoolVec n → Int) : Int :=
  sumCube (fun S => if weight S > 1 then walsh f S * walsh f S else 0)

/-- Maximum `|f̂(S)|` over all degree `≤ 1` masks `|S| ≤ 1` (constant + singletons). -/
def maxDegLe1Abs {n : Nat} (f : BoolVec n → Int) : Nat :=
  max (walsh f zeroVec).natAbs (maxFin (fun i => (walsh f (singletonVec i)).natAbs))

theorem walsh_affPart {n : Nat} (f : BoolVec n → Int) (S : BoolVec n) :
    walsh (affPart f) S = if weight S ≤ 1 then (2 ^ n : Nat) * walsh f S else 0 := by
  unfold affPart deg1Part linEval
  rw [walsh_add, walsh_const]
  have hlin : walsh (fun x => sumFin (fun i => walsh f (singletonVec i) * chi (singletonVec i) x)) S =
      sumFin (fun i => walsh f (singletonVec i) * walsh (fun x => chi (singletonVec i) x) S) := by
    change sumCube (fun x => sumFin (fun i => walsh f (singletonVec i) * chi (singletonVec i) x) * chi S x) =
      sumFin (fun i => walsh f (singletonVec i) * sumCube (fun x => chi (singletonVec i) x * chi S x))
    have h1 : sumCube (fun x => sumFin (fun i => walsh f (singletonVec i) * chi (singletonVec i) x) * chi S x) =
        sumCube (fun x => sumFin (fun i => walsh f (singletonVec i) * (chi (singletonVec i) x * chi S x))) := by
      apply sumCube_congr
      intro x
      have hmul : ∀ {m : Nat} (g : Fin m → Int) (c : Int),
          sumFin g * c = sumFin (fun i => g i * c) := by
        intro m; induction m with
        | zero => intro _ _; simp [sumFin]
        | succ m ih => intro g c; simp only [sumFin, Int.add_mul, ih]
      rw [hmul]
      exact sumFin_congr (fun i => Int.mul_assoc _ _ _)
    rw [h1, ← sumFin_swap_sumCube]
    exact sumFin_congr (fun i => sumCube_mul_left _ _)
  rw [hlin]
  have hsum_single : ∀ (S : BoolVec n),
      sumFin (fun i => walsh f (singletonVec i) * walsh (fun x => chi (singletonVec i) x) S) =
      if weight S = 1 then (2 ^ n : Nat) * walsh f S else 0 := by
    intro S
    have hpt : ∀ i, walsh f (singletonVec i) * walsh (fun x => chi (singletonVec i) x) S =
        if S = singletonVec i then (2 ^ n : Nat) * walsh f S else 0 := by
      intro i
      rw [walsh_chi]
      by_cases h : S = singletonVec i
      · subst h; simp [Int.mul_comm]
      · simp [h]
    rw [sumFin_congr hpt]
    by_cases hw1 : weight S = 1
    · -- S = singletonVec j for a unique j!
      have hex : ∃ j : Fin n, S = singletonVec j := by
        have hgen : ∀ {m : Nat} (v : BoolVec m), weight v = 1 → ∃ j : Fin m, v = singletonVec j := by
          intro m; induction m with
          | zero => intro v h; simp [weight] at h
          | succ m ih =>
            intro v h
            simp only [weight] at h
            cases hhd : headBit v
            · simp only [hhd, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
              rcases ih (tailBits v) h with ⟨j, hj⟩
              refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_⟩
              rw [singletonVec_succ, ← consBit_head_tail v, hhd, hj]
            · simp only [hhd, ↓reduceIte] at h
              have htlz : tailBits v = zeroVec := (weight_eq_zero_iff _).mp (by omega)
              refine ⟨⟨0, Nat.zero_lt_succ m⟩, ?_⟩
              rw [singletonVec_zero, ← consBit_head_tail v, hhd, htlz]
        exact hgen S hw1
      rcases hex with ⟨j, rfl⟩
      have hdelta : ∀ {m : Nat} (j : Fin m) (c : Int),
          sumFin (fun i : Fin m => if singletonVec j = singletonVec i then c else 0) = c := by
        intro m
        induction m with
        | zero => intro j; exact Fin.elim0 j
        | succ m ih =>
          intro ⟨jv, hjv⟩ c
          simp only [sumFin]
          cases jv with
          | zero =>
            have h0 : singletonVec (⟨0, hjv⟩ : Fin (m + 1)) = singletonVec ⟨0, Nat.zero_lt_succ m⟩ := rfl
            have hrest : sumFin (fun i : Fin m =>
                if singletonVec (⟨0, hjv⟩ : Fin (m + 1)) = singletonVec ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then c else 0) = 0 := by
              calc _ = sumFin (fun (_ : Fin m) => (0 : Int)) := by
                    apply sumFin_congr
                    intro i
                    have hne : singletonVec (⟨0, hjv⟩ : Fin (m + 1)) ≠ singletonVec ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                      intro h; have := congrFun h ⟨0, Nat.zero_lt_succ m⟩; simp [singletonVec] at this
                    exact ite_eq_right_iff.mpr (fun hp => absurd hp hne)
                _ = 0 := sumFin_zero
            rw [h0, hrest]; simp
          | succ j' =>
            have h0 : singletonVec (⟨j' + 1, hjv⟩ : Fin (m + 1)) ≠ singletonVec ⟨0, Nat.zero_lt_succ m⟩ := by
              intro h; have := congrFun h ⟨0, Nat.zero_lt_succ m⟩; simp [singletonVec] at this
            have hrest : sumFin (fun i : Fin m =>
                if singletonVec (⟨j' + 1, hjv⟩ : Fin (m + 1)) = singletonVec ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then c else 0) =
                sumFin (fun i : Fin m => if singletonVec (⟨j', Nat.lt_of_succ_lt_succ hjv⟩ : Fin m) = singletonVec i then c else 0) := by
              apply sumFin_congr
              intro i
              by_cases hi : i.val = j'
              · have h1 : (⟨j' + 1, hjv⟩ : Fin (m + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                  apply Fin.ext; dsimp only; omega
                have h2 : (⟨j', Nat.lt_of_succ_lt_succ hjv⟩ : Fin m) = i := by
                  apply Fin.ext; dsimp only; omega
                rw [h1, h2]; simp
              · have h1 : singletonVec (⟨j' + 1, hjv⟩ : Fin (m + 1)) ≠ singletonVec ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                  intro h; have := congrFun h ⟨j' + 1, hjv⟩
                  have hne : (⟨j' + 1, hjv⟩ : Fin (m + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                    intro heq; apply hi; have hv := congrArg Fin.val heq; simp at hv; exact hv.symm
                  simp [singletonVec, hne] at this
                have h2 : singletonVec (⟨j', Nat.lt_of_succ_lt_succ hjv⟩ : Fin m) ≠ singletonVec i := by
                  intro h; have := congrFun h ⟨j', Nat.lt_of_succ_lt_succ hjv⟩
                  have hne : (⟨j', Nat.lt_of_succ_lt_succ hjv⟩ : Fin m) ≠ i := by
                    intro heq; apply hi; have hv := congrArg Fin.val heq; exact hv.symm
                  simp [singletonVec, hne] at this
                simp [h1, h2]
            rw [hrest, ih ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ c]
            rw [ite_eq_right_iff.mpr (fun hp => absurd hp h0), Int.zero_add]
      rw [hdelta j, weight_singletonVec]; simp
    · simp only [hw1, ↓reduceIte]
      calc _ = sumFin (fun (_ : Fin n) => (0 : Int)) := by
            apply sumFin_congr
            intro i
            have hne : S ≠ singletonVec i := by intro h; rw [h, weight_singletonVec] at hw1; exact hw1 rfl
            simp [hne]
        _ = 0 := sumFin_zero
  rw [hsum_single S]
  by_cases hz : S = zeroVec
  · subst hz; simp
  · have hpos := weight_pos_of_ne_zero hz
    by_cases hw1 : weight S = 1
    · simp [hz, hw1]
    · have hgt : ¬(weight S ≤ 1) := by omega
      simp [hz, hw1, hgt]

theorem sumFin_deg1_eq_sumCube {n : Nat} (f : BoolVec n → Int) :
    walsh f zeroVec * walsh f zeroVec +
      sumFin (fun i => walsh f (singletonVec i) * walsh f (singletonVec i)) +
      highWeightEnergy f =
    sumCube (fun S => walsh f S * walsh f S) := by
  have hW01 : walsh f zeroVec * walsh f zeroVec +
      sumFin (fun i => walsh f (singletonVec i) * walsh f (singletonVec i)) =
      sumCube (fun S => if weight S ≤ 1 then walsh f S * walsh f S else 0) := by
    have hparse := parseval (affPart f)
    have hL : sumCube (fun S => walsh (affPart f) S * walsh (affPart f) S) =
        (4 ^ n : Nat) * sumCube (fun S => if weight S ≤ 1 then walsh f S * walsh f S else 0) := by
      rw [← sumCube_mul_left]
      apply sumCube_congr
      intro S
      rw [walsh_affPart f S]
      have h4 : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
        have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
        exact_mod_cast this
      rw [h4]
      by_cases hle : weight S ≤ 1
      · simp only [hle, ↓reduceIte]; ac_rfl
      · simp [hle]
    have hR : sumCube (fun x => affPart f x * affPart f x) =
        (2 ^ n : Nat) * (walsh f zeroVec * walsh f zeroVec +
          sumFin (fun i => walsh f (singletonVec i) * walsh f (singletonVec i))) := by
      have hexp : ∀ x, affPart f x * affPart f x =
          walsh f zeroVec * walsh f zeroVec +
          2 * walsh f zeroVec * deg1Part f x +
          deg1Part f x * deg1Part f x := by
        intro x
        unfold affPart
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have hc : deg1Part f x * walsh f zeroVec = walsh f zeroVec * deg1Part f x := Int.mul_comm _ _
        have h2 : 2 * walsh f zeroVec * deg1Part f x =
            walsh f zeroVec * deg1Part f x + walsh f zeroVec * deg1Part f x := by
          rw [Int.two_mul, Int.add_mul]
        rw [hc, h2]; omega
      have hlin0_sum : sumCube (fun x => deg1Part f x) = 0 := sumCube_linEval_eq_zero _
      have hlin2_sum : sumCube (fun x => deg1Part f x * deg1Part f x) =
          (2 ^ n : Nat) * sumFin (fun i => walsh f (singletonVec i) * walsh f (singletonVec i)) :=
        linEval_sq_sum _
      rw [sumCube_congr hexp, sumCube_add, sumCube_add, sumCube_const,
          sumCube_mul_left, hlin0_sum, Int.mul_zero, Int.add_zero,
          hlin2_sum, ← Int.mul_add]
    rw [hL, hR] at hparse
    have h4 : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
      have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
      exact_mod_cast this
    rw [← Int.mul_assoc, ← h4] at hparse
    have hpos : (0 : Int) < (4 ^ n : Nat) := by
      have : 0 < 4 ^ n := Nat.pow_pos (by omega : 0 < 4)
      omega
    exact (Int.eq_of_mul_eq_mul_left (by omega) hparse).symm
  rw [hW01]
  unfold highWeightEnergy
  rw [← sumCube_add]
  apply sumCube_congr
  intro S
  by_cases hle : weight S ≤ 1
  · have hgt : ¬(weight S > 1) := by omega
    simp [hle, hgt]
  · have hgt : weight S > 1 := by omega
    simp [hle, hgt]

/-- Degree-2 bound for `(affPart f x)^2 - 4^n`. -/
theorem hasDegLe_affPart_sq_sub {n : Nat} (f : BoolVec n → Int) :
    HasDegLe (fun x => affPart f x * affPart f x - (4 ^ n : Nat)) 2 := by
  intro S hgt
  have hne0 : S ≠ zeroVec := by intro hz; rw [hz, weight_zeroVec] at hgt; omega
  rw [walsh_sub, walsh_const, ite_eq_right_iff.mpr (fun hp => absurd hp hne0), Int.sub_zero]
  -- Expand `affPart f x = a0 + ∑_i a_i χ_i(x)`
  have hexp : ∀ x, affPart f x * affPart f x =
      walsh f zeroVec * walsh f zeroVec +
      2 * walsh f zeroVec * deg1Part f x +
      deg1Part f x * deg1Part f x := by
    intro x; unfold affPart
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : deg1Part f x * walsh f zeroVec = walsh f zeroVec * deg1Part f x := Int.mul_comm _ _
    have h2 : 2 * walsh f zeroVec * deg1Part f x =
        walsh f zeroVec * deg1Part f x + walsh f zeroVec * deg1Part f x := by
      rw [Int.two_mul, Int.add_mul]
    rw [hc, h2]; omega
  rw [walsh_congr hexp S, walsh_add, walsh_add, walsh_const,
      ite_eq_right_iff.mpr (fun hp => absurd hp hne0), Int.zero_add, walsh_mul_left]
  have hlin0 : walsh (deg1Part f) S = 0 := by
    have ha := walsh_affPart f S
    have hnot : ¬(weight S ≤ 1) := by omega
    simp only [hnot, ↓reduceIte] at ha
    unfold affPart at ha
    rw [walsh_add, walsh_const, ite_eq_right_iff.mpr (fun hp => absurd hp hne0), Int.zero_add] at ha
    exact ha
  rw [hlin0, Int.mul_zero, Int.zero_add]
  -- Now prove `walsh (fun x => deg1Part f x * deg1Part f x) S = 0` for `weight S > 2`!
  change sumCube (fun x =>
      sumFin (fun i => walsh f (singletonVec i) * chi (singletonVec i) x) *
      sumFin (fun j => walsh f (singletonVec j) * chi (singletonVec j) x) * chi S x) = 0
  have hmul_fin : ∀ {m : Nat} (g : Fin m → Int) (c : Int),
      sumFin g * c = sumFin (fun i => g i * c) := by
    intro m; induction m with
    | zero => intro _ _; simp [sumFin]
    | succ m ih => intro g c; simp only [sumFin, Int.add_mul, ih]
  have hpt : ∀ x,
      sumFin (fun i => walsh f (singletonVec i) * chi (singletonVec i) x) *
      sumFin (fun j => walsh f (singletonVec j) * chi (singletonVec j) x) * chi S x =
      sumFin (fun i => sumFin (fun j =>
        (walsh f (singletonVec i) * walsh f (singletonVec j)) *
        (chi (xorVec (singletonVec i) (singletonVec j)) x * chi S x))) := by
    intro x
    rw [hmul_fin, hmul_fin]
    apply sumFin_congr
    intro i
    rw [Int.mul_comm _ (sumFin _), hmul_fin, hmul_fin]
    apply sumFin_congr
    intro j
    rw [← chi_mul_left]
    ac_rfl
  rw [sumCube_congr hpt, ← sumFin_swap_sumCube]
  calc _ = sumFin (fun (_ : Fin n) => (0 : Int)) := by
        apply sumFin_congr
        intro i
        rw [← sumFin_swap_sumCube]
        calc _ = sumFin (fun (_ : Fin n) => (0 : Int)) := by
              apply sumFin_congr
              intro j
              rw [sumCube_mul_left]
              change (walsh f (singletonVec i) * walsh f (singletonVec j)) *
                  walsh (fun x => chi (xorVec (singletonVec i) (singletonVec j)) x) S = 0
              rw [walsh_chi]
              have hw_le2 : weight (xorVec (singletonVec i) (singletonVec j)) ≤ 2 := by
                rw [weight_xor_singleton, weight_singletonVec]
                cases singletonVec i j <;> simp
              have hne : S ≠ xorVec (singletonVec i) (singletonVec j) := by
                intro heq; rw [heq] at hgt; omega
              simp [hne]
          _ = 0 := sumFin_zero
    _ = 0 := sumFin_zero

/-- Exact Integer Hölder Interpolation `(∑ Q^2)^3 ≤ (∑ |Q|)^2 · (∑ Q^4)` (ALL `n : Nat`),
    proved from two applications of `cauchy_schwarz_cube`! -/
theorem cube_l2_cubed_le_l1_sq_mul_l4 {n : Nat} (Q : BoolVec n → Int) :
    (sumCube (fun x => Q x * Q x)) ^ 3 ≤
      (sumCube (fun x => ((Q x).natAbs : Int))) ^ 2 * sumCube (fun x => (Q x) ^ 4) := by
  let A := fun x => ((Q x).natAbs : Int)
  have hA_sq : ∀ x, A x * A x = Q x * Q x := by
    intro x; simp only [A]
    cases Q x with
    | ofNat m => simp
    | negSucc m =>
      have : Int.negSucc m * Int.negSucc m = ((m + 1) * (m + 1) : Nat) := rfl
      simp [this]
  have hA4 : ∀ x, (A x * A x) * (A x * A x) = (Q x) ^ 4 := by
    intro x; rw [hA_sq x]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
  let S1 := sumCube A
  let S2 := sumCube (fun x => A x * A x)
  let S3 := sumCube (fun x => A x * (A x * A x))
  let S4 := sumCube (fun x => (A x * A x) * (A x * A x))
  have hS2_eq : sumCube (fun x => Q x * Q x) = S2 := sumCube_congr (fun x => (hA_sq x).symm)
  have hS4_eq : sumCube (fun x => (Q x) ^ 4) = S4 := sumCube_congr (fun x => (hA4 x).symm)
  rw [hS2_eq, hS4_eq]
  change S2 ^ 3 ≤ S1 ^ 2 * S4
  -- Square-root-free proof of `S2^2 <= S1 * S3`: expanding `sum_{x,y} A_x A_y (A_x - A_y)^2 >= 0`
  -- yields `2 * (S1 * S3 - S2^2) >= 0`.
  have h13 : S2 * S2 ≤ S1 * S3 := by
    have hnn : 0 ≤ sumCube (fun x => sumCube (fun y =>
        A x * A y * ((A x - A y) * (A x - A y)))) := by
      apply sumCube_nonneg; intro x
      apply sumCube_nonneg; intro y
      exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (int_sq_nonneg _)
    have hexp : sumCube (fun x => sumCube (fun y =>
        A x * A y * ((A x - A y) * (A x - A y)))) = 2 * (S1 * S3 - S2 * S2) := by
      have hinner : ∀ x, sumCube (fun y => A x * A y * ((A x - A y) * (A x - A y))) =
          (A x * (A x * A x)) * S1 - 2 * (A x * A x) * S2 + A x * S3 := by
        intro x
        have hpt : ∀ y, A x * A y * ((A x - A y) * (A x - A y)) =
            ((A x * (A x * A x)) * A y - (2 * (A x * A x)) * (A y * A y)) +
            A x * (A y * (A y * A y)) := by
          intro y
          have e1 : (A x - A y) * (A x - A y) = A x * A x - 2 * (A x * A y) + A y * A y := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
            have : A y * A x = A x * A y := Int.mul_comm _ _; rw [this]; omega
          rw [e1, Int.mul_add, Int.mul_sub]
          have p1 : A x * A y * (A x * A x) = (A x * (A x * A x)) * A y := by ac_rfl
          have p2 : A x * A y * (2 * (A x * A y)) = (2 * (A x * A x)) * (A y * A y) := by ac_rfl
          have p3 : A x * A y * (A y * A y) = A x * (A y * (A y * A y)) := by ac_rfl
          rw [p1, p2, p3]
        rw [sumCube_congr hpt, sumCube_add, sumCube_sub,
            sumCube_mul_left, sumCube_mul_left, sumCube_mul_left]
      rw [sumCube_congr hinner, sumCube_add, sumCube_sub,
          sumCube_mul_right, sumCube_mul_right, sumCube_mul_right, sumCube_mul_left]
      change S3 * S1 - 2 * S2 * S2 + S1 * S3 = 2 * (S1 * S3 - S2 * S2)
      have hc : S3 * S1 = S1 * S3 := Int.mul_comm _ _
      have ha : 2 * S2 * S2 = 2 * (S2 * S2) := Int.mul_assoc _ _ _
      rw [hc, ha]; omega
    rw [hexp] at hnn; omega
  have h24 : S3 * S3 ≤ S2 * S4 := by
    have hcs := cauchy_schwarz_cube A (fun x => A x * A x)
    have hsq : (sumCube (fun x => A x * (A x * A x))) ^ 2 = S3 * S3 := by simp [Int.pow_succ, S3]
    rw [hsq] at hcs
    exact hcs
  have hS1_nn : 0 ≤ S1 := sumCube_nonneg (fun _ => Int.natCast_nonneg _)
  have hS2_nn : 0 ≤ S2 := sumCube_nonneg (fun _ => int_sq_nonneg _)
  have hS3_nn : 0 ≤ S3 := sumCube_nonneg (fun x => Int.mul_nonneg (Int.natCast_nonneg _) (int_sq_nonneg _))
  by_cases hS2z : S2 = 0
  · rw [hS2z]
    have h03 : (0 : Int) ^ 3 = 0 := rfl
    have hS1_sq : S1 ^ 2 = S1 * S1 := by simp [Int.pow_succ]
    rw [h03, hS1_sq]
    have hS4_nn : 0 ≤ S4 := sumCube_nonneg (fun _ => int_sq_nonneg _)
    exact Int.mul_nonneg (int_sq_nonneg S1) hS4_nn
  · have hS2_pos : 0 < S2 := by omega
    have hstep1 : (S2 * S2) * (S2 * S2) ≤ (S1 * S3) * (S1 * S3) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left h13 (Int.mul_nonneg hS2_nn hS2_nn))
        (Int.mul_le_mul_of_nonneg_right h13 (Int.mul_nonneg hS1_nn hS3_nn))
    have hstep2 : (S1 * S3) * (S1 * S3) ≤ (S1 * S1) * (S2 * S4) := by
      have heq : (S1 * S3) * (S1 * S3) = (S1 * S1) * (S3 * S3) := by ac_rfl
      rw [heq]
      exact Int.mul_le_mul_of_nonneg_left h24 (int_sq_nonneg S1)
    have hcomb := Int.le_trans hstep1 hstep2
    have hL : (S2 * S2) * (S2 * S2) = S2 * (S2 ^ 3) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have hR : (S1 * S1) * (S2 * S4) = S2 * (S1 ^ 2 * S4) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    rw [hL, hR] at hcomb
    by_cases hle : S2 ^ 3 ≤ S1 ^ 2 * S4
    · exact hle
    · exfalso
      have hgt : 0 < S2 ^ 3 - S1 ^ 2 * S4 := by omega
      have hp := Int.mul_pos hS2_pos hgt
      rw [Int.mul_sub] at hp; omega

/-- Universal Quantitative Friedgut-Kalai-Naor (FKN) Stability Theorem (ALL `n : Nat`):
    For EVERY Boolean function `f : {0, 1}^n → {±1}`,
    `max_{|S| ≤ 1} f̂(S)² + 164 · ∑_{|S| > 1} f̂(S)² ≥ 4^n`. -/
theorem fkn_quantitative_stability {n : Nat} {f : BoolVec n → Int} (hf : IsBooleanPM f) :
    ((maxDegLe1Abs f : Int) * (maxDegLe1Abs f : Int)) + 164 * highWeightEnergy f ≥ (4 ^ n : Nat) := by
  let a0 := walsh f zeroVec
  let W1 := sumFin (fun i => walsh f (singletonVec i) * walsh f (singletonVec i))
  let F4 := sumFin (fun i => (walsh f (singletonVec i)) ^ 4)
  let Wgt := highWeightEnergy f
  let M : Int := (maxDegLe1Abs f : Int)
  have hparse : a0 * a0 + W1 + Wgt = (4 ^ n : Nat) := by
    rw [sumFin_deg1_eq_sumCube f, parseval_boolean hf]
  have hWgt_nn : 0 ≤ Wgt := sumCube_nonneg (fun S => by
    by_cases h : weight S > 1
    · simp [h, int_sq_nonneg]
    · simp [h])
  have hW1_nn : 0 ≤ W1 := sumFin_nonneg (fun i => int_sq_nonneg _)
  -- 1. Bound `a0^4 + F4 ≤ M^2 * (a0^2 + W1) ≤ M^2 * 4^n`
  have hM_ge_a0 : a0 * a0 ≤ M * M := by
    have hle : (walsh f zeroVec).natAbs ≤ maxDegLe1Abs f := Nat.le_max_left _ _
    have hI : ((walsh f zeroVec).natAbs : Int) ≤ M := Int.ofNat_le.mpr hle
    have hsq : a0 * a0 = ((walsh f zeroVec).natAbs : Int) * ((walsh f zeroVec).natAbs : Int) := by
      cases h : walsh f zeroVec with
      | ofNat m => simp [a0, h]
      | negSucc m =>
        have : Int.negSucc m * Int.negSucc m = ((m + 1) * (m + 1) : Nat) := rfl
        simp [a0, h, this]
    rw [hsq]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hI (Int.natCast_nonneg _))
      (Int.mul_le_mul_of_nonneg_right hI (Int.natCast_nonneg _))
  have hM_ge_ai : ∀ i : Fin n, walsh f (singletonVec i) * walsh f (singletonVec i) ≤ M * M := by
    intro i
    have h1 : (walsh f (singletonVec i)).natAbs ≤ maxFin (fun j => (walsh f (singletonVec j)).natAbs) :=
      le_maxFin (fun j => (walsh f (singletonVec j)).natAbs) i
    have h2 : maxFin (fun j => (walsh f (singletonVec j)).natAbs) ≤ maxDegLe1Abs f := Nat.le_max_right _ _
    have hI : ((walsh f (singletonVec i)).natAbs : Int) ≤ M := Int.ofNat_le.mpr (Nat.le_trans h1 h2)
    have hsq : walsh f (singletonVec i) * walsh f (singletonVec i) =
        ((walsh f (singletonVec i)).natAbs : Int) * ((walsh f (singletonVec i)).natAbs : Int) := by
      cases h : walsh f (singletonVec i) with
      | ofNat m => simp
      | negSucc m =>
        have : Int.negSucc m * Int.negSucc m = ((m + 1) * (m + 1) : Nat) := rfl
        simp [this]
    rw [hsq]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hI (Int.natCast_nonneg _))
      (Int.mul_le_mul_of_nonneg_right hI (Int.natCast_nonneg _))
  have hF4_le : a0 ^ 4 + F4 ≤ (M * M) * (4 ^ n : Nat) := by
    have ha04 : a0 ^ 4 ≤ (M * M) * (a0 * a0) := by
      have h4 : a0 ^ 4 = (a0 * a0) * (a0 * a0) := by simp [Int.pow_succ]; ac_rfl
      rw [h4]
      exact Int.mul_le_mul_of_nonneg_right hM_ge_a0 (int_sq_nonneg _)
    have hF4_step : F4 ≤ (M * M) * W1 := by
      change sumFin (fun i => (walsh f (singletonVec i)) ^ 4) ≤
        (M * M) * sumFin (fun i => walsh f (singletonVec i) * walsh f (singletonVec i))
      rw [← sumFin_mul_left]
      apply sumFin_le_sumFin
      intro i
      have h4 : (walsh f (singletonVec i)) ^ 4 =
          (walsh f (singletonVec i) * walsh f (singletonVec i)) *
          (walsh f (singletonVec i) * walsh f (singletonVec i)) := by simp [Int.pow_succ]; ac_rfl
      rw [h4]
      exact Int.mul_le_mul_of_nonneg_right (hM_ge_ai i) (int_sq_nonneg _)
    have hW01_le : a0 * a0 + W1 ≤ (4 ^ n : Nat) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hW01_le (int_sq_nonneg M)
    rw [Int.mul_add] at hmul
    omega
  -- 2. Define `Q(x) = affPart f x ^ 2 - 4^n` and `R(x) = 2^n f(x) - affPart f x`
  let Q : BoolVec n → Int := fun x => affPart f x * affPart f x - (4 ^ n : Nat)
  let R : BoolVec n → Int := fun x => (2 ^ n : Nat) * f x - affPart f x
  -- Compute `sumCube (R^2) = 2^n * Wgt` via Parseval on `R`:
  have hR_sq : sumCube (fun x => R x * R x) = (2 ^ n : Nat) * Wgt := by
    have hparseR := parseval R
    have hwR : ∀ S, walsh R S = if weight S > 1 then (2 ^ n : Nat) * walsh f S else 0 := by
      intro S
      unfold R
      rw [walsh_sub, walsh_mul_left, walsh_affPart f S]
      by_cases hgt : weight S > 1
      · have hnot : ¬(weight S ≤ 1) := by omega
        simp [hgt, hnot]
      · have hle : weight S ≤ 1 := by omega
        simp [hgt, hle]
    have hsumR : sumCube (fun S => walsh R S * walsh R S) = (4 ^ n : Nat) * Wgt := by
      unfold Wgt highWeightEnergy
      rw [← sumCube_mul_left]
      apply sumCube_congr
      intro S
      rw [hwR S]
      have h4 : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
        have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
        exact_mod_cast this
      rw [h4]
      by_cases hgt : weight S > 1
      · simp only [hgt, ↓reduceIte]; ac_rfl
      · simp [hgt]
    rw [hsumR] at hparseR
    have h4 : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
      have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
      exact_mod_cast this
    rw [h4, Int.mul_assoc] at hparseR
    have hpos : (0 : Int) < (2 ^ n : Nat) := by
      have : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2); omega
    exact (Int.eq_of_mul_eq_mul_left (by omega) hparseR).symm
  -- Compute `sumCube (affPart^2) = 2^n * (a0^2 + W1)`:
  have hA_sq : sumCube (fun x => affPart f x * affPart f x) = (2 ^ n : Nat) * (a0 * a0 + W1) := by
    have hexp : ∀ x, affPart f x * affPart f x =
        a0 * a0 + 2 * a0 * deg1Part f x + deg1Part f x * deg1Part f x := by
      intro x
      change (a0 + deg1Part f x) * (a0 + deg1Part f x) =
        a0 * a0 + 2 * a0 * deg1Part f x + deg1Part f x * deg1Part f x
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hc : deg1Part f x * a0 = a0 * deg1Part f x := Int.mul_comm _ _
      have h2 : 2 * a0 * deg1Part f x = a0 * deg1Part f x + a0 * deg1Part f x := by
        rw [Int.two_mul, Int.add_mul]
      rw [hc, h2]; omega
    have hlin0_sum : sumCube (fun x => deg1Part f x) = 0 := sumCube_linEval_eq_zero _
    have hlin2_sum : sumCube (fun x => deg1Part f x * deg1Part f x) = (2 ^ n : Nat) * W1 :=
      linEval_sq_sum _
    rw [sumCube_congr hexp, sumCube_add, sumCube_add, sumCube_const,
        sumCube_mul_left, hlin0_sum, Int.mul_zero, Int.add_zero,
        hlin2_sum, ← Int.mul_add]
  -- 3. Upper bound `(∑ |Q|)^2 ≤ (2^n * Wgt) * (4 * 2^n * 4^n)` via Cauchy-Schwarz!
  have hQ_l1_sq : (sumCube (fun x => ((Q x).natAbs : Int))) ^ 2 ≤
      4 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) * Wgt := by
    have hpt_abs : ∀ x, ((Q x).natAbs : Int) =
        ((R x).natAbs : Int) * ((affPart f x + (2 ^ n : Nat) * f x).natAbs : Int) := by
      intro x
      have hfact : Q x = -(R x * (affPart f x + (2 ^ n : Nat) * f x)) := by
        unfold Q R
        have hf2 : ((2 ^ n : Nat) * f x) * ((2 ^ n : Nat) * f x) = (4 ^ n : Nat) := by
          have h4 : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
            have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
            exact_mod_cast this
          calc ((2 ^ n : Nat) * f x) * ((2 ^ n : Nat) * f x)
              = (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) * (f x * f x) := by ac_rfl
            _ = (4 ^ n : Nat) * 1 := by rw [← h4, hf.sq_eq_one x]
            _ = (4 ^ n : Nat) := Int.mul_one _
        rw [← hf2, Int.sub_mul, Int.mul_add, Int.mul_add]
        have hc : ((2 ^ n : Nat) * f x) * affPart f x = affPart f x * ((2 ^ n : Nat) * f x) := Int.mul_comm _ _
        rw [hc]; omega
      rw [hfact, Int.natAbs_neg, Int.natAbs_mul]
      push_cast; rfl
    rw [sumCube_congr hpt_abs]
    have hcs := cauchy_schwarz_cube (fun x => ((R x).natAbs : Int))
      (fun x => ((affPart f x + (2 ^ n : Nat) * f x).natAbs : Int))
    have hsq_abs : ∀ z : Int, ((z.natAbs : Int) * (z.natAbs : Int)) = z * z := by
      intro z; cases z with
      | ofNat m => simp
      | negSucc m =>
        have : Int.negSucc m * Int.negSucc m = ((m + 1) * (m + 1) : Nat) := rfl
        simp [this]
    have hR1 : sumCube (fun x => ((R x).natAbs : Int) * ((R x).natAbs : Int)) = (2 ^ n : Nat) * Wgt := by
      rw [sumCube_congr (fun x => hsq_abs (R x)), hR_sq]
    have hP1 : sumCube (fun x => ((affPart f x + (2 ^ n : Nat) * f x).natAbs : Int) *
        ((affPart f x + (2 ^ n : Nat) * f x).natAbs : Int)) ≤ 4 * ((2 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) := by
      rw [sumCube_congr (fun x => hsq_abs _)]
      have hle2 : ∀ x, (affPart f x + (2 ^ n : Nat) * f x) * (affPart f x + (2 ^ n : Nat) * f x) ≤
          2 * (affPart f x * affPart f x) + 2 * (4 ^ n : Nat) := by
        intro x
        have hdiff : 0 ≤ (affPart f x - (2 ^ n : Nat) * f x) * (affPart f x - (2 ^ n : Nat) * f x) := int_sq_nonneg _
        have hf2 : ((2 ^ n : Nat) * f x) * ((2 ^ n : Nat) * f x) = (4 ^ n : Nat) := by
          have h4 : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
            have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
            exact_mod_cast this
          calc ((2 ^ n : Nat) * f x) * ((2 ^ n : Nat) * f x)
              = (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) * (f x * f x) := by ac_rfl
            _ = (4 ^ n : Nat) * 1 := by rw [← h4, hf.sq_eq_one x]
            _ = (4 ^ n : Nat) := Int.mul_one _
        have hex1 : (affPart f x + (2 ^ n : Nat) * f x) * (affPart f x + (2 ^ n : Nat) * f x) +
            (affPart f x - (2 ^ n : Nat) * f x) * (affPart f x - (2 ^ n : Nat) * f x) =
            2 * (affPart f x * affPart f x) + 2 * (((2 ^ n : Nat) * f x) * ((2 ^ n : Nat) * f x)) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        rw [hf2] at hex1; omega
      have hsum_le := sumCube_le_sumCube hle2
      rw [sumCube_add, sumCube_mul_left, hA_sq, sumCube_const] at hsum_le
      have hW01_le : a0 * a0 + W1 ≤ (4 ^ n : Nat) := by omega
      have h2n_nn : (0 : Int) ≤ (2 ^ n : Nat) := Int.natCast_nonneg _
      have hm := Int.mul_le_mul_of_nonneg_left hW01_le (by omega : 0 ≤ 2 * ((2 ^ n : Nat) : Int))
      have ha1 : 2 * (((2 ^ n : Nat) : Int) * (a0 * a0 + W1)) = 2 * ((2 ^ n : Nat) : Int) * (a0 * a0 + W1) := by ac_rfl
      have ha2 : ((2 ^ n : Nat) : Int) * (2 * ((4 ^ n : Nat) : Int)) = 2 * ((2 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) := by ac_rfl
      have ha3 : 2 * ((2 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) + 2 * ((2 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) =
          4 * ((2 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) := by
        rw [← Int.add_mul]
        have : 2 * ((2 ^ n : Nat) : Int) + 2 * ((2 ^ n : Nat) : Int) = 4 * ((2 ^ n : Nat) : Int) := by omega
        rw [this]
      rw [ha1, ha2] at hsum_le
      omega
    rw [hR1] at hcs
    have hstep := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hP1 (Int.mul_nonneg (Int.natCast_nonneg _) hWgt_nn))
    have h4 : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
      have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
      exact_mod_cast this
    have hR : ((2 ^ n : Nat) : Int) * Wgt * (4 * ((2 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int)) =
        4 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) * Wgt := by
      calc _ = 4 * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) * ((4 ^ n : Nat) : Int) * Wgt := by ac_rfl
        _ = _ := by rw [← h4]
    rwa [hR] at hstep
  -- 4. Combine Bonami (d = 2) on `Q` with `cube_l2_cubed_le_l1_sq_mul_l4`:
  --    `2^n * sumCube (Q^2) ≤ 81 * (sumCube |Q|)^2`!
  have hQ_l2_le : (2 ^ n : Nat) * sumCube (fun x => Q x * Q x) ≤
      81 * (sumCube (fun x => ((Q x).natAbs : Int))) ^ 2 := by
    let SQ2 := sumCube (fun x => Q x * Q x)
    have hSQ2_nn : 0 ≤ SQ2 := sumCube_nonneg (fun _ => int_sq_nonneg _)
    by_cases h0 : SQ2 = 0
    · change (2 ^ n : Nat) * SQ2 ≤ _
      rw [h0, Int.mul_zero]
      have hsq : (sumCube (fun x => ((Q x).natAbs : Int))) ^ 2 =
          sumCube (fun x => ((Q x).natAbs : Int)) * sumCube (fun x => ((Q x).natAbs : Int)) := by
        simp [Int.pow_succ]
      rw [hsq]; exact Int.mul_nonneg (by omega) (int_sq_nonneg _)
    · have hpos : 0 < SQ2 := by omega
      have hpos2 : 0 < SQ2 * SQ2 := Int.mul_pos hpos hpos
      have hbon := bonami_hypercontractivity_4_2 (q := Q) (hasDegLe_affPart_sq_sub f)
      have h92 : ((9 ^ 2 : Nat) : Int) = 81 := rfl
      rw [h92] at hbon
      have hhold := cube_l2_cubed_le_l1_sq_mul_l4 Q
      have hm1 := Int.mul_le_mul_of_nonneg_left hhold (Int.natCast_nonneg (2 ^ n))
      have hL1 : ((2 ^ n : Nat) : Int) * SQ2 ^ 3 = (SQ2 * SQ2) * (((2 ^ n : Nat) : Int) * SQ2) := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      have hR1 : ((2 ^ n : Nat) : Int) * ((sumCube (fun x => ((Q x).natAbs : Int))) ^ 2 * sumCube (fun x => (Q x) ^ 4)) =
          (sumCube (fun x => ((Q x).natAbs : Int))) ^ 2 * (((2 ^ n : Nat) : Int) * sumCube (fun x => (Q x) ^ 4)) := by
        ac_rfl
      have hL1_nn : 0 ≤ (sumCube (fun x => ((Q x).natAbs : Int))) ^ 2 := by
        have hsq : (sumCube (fun x => ((Q x).natAbs : Int))) ^ 2 =
            sumCube (fun x => ((Q x).natAbs : Int)) * sumCube (fun x => ((Q x).natAbs : Int)) := by
          simp [Int.pow_succ]
        rw [hsq]; exact int_sq_nonneg _
      have hm2 := Int.mul_le_mul_of_nonneg_left hbon hL1_nn
      have hcomb := Int.le_trans (hR1 ▸ (hL1 ▸ hm1)) hm2
      have hR2 : (sumCube (fun x => ((Q x).natAbs : Int))) ^ 2 * (81 * SQ2 ^ 2) =
          (SQ2 * SQ2) * (81 * (sumCube (fun x => ((Q x).natAbs : Int))) ^ 2) := by
        have hsq : SQ2 ^ 2 = SQ2 * SQ2 := by simp [Int.pow_succ]
        rw [hsq]; ac_rfl
      rw [hR2] at hcomb
      by_cases hle : ((2 ^ n : Nat) : Int) * SQ2 ≤ 81 * (sumCube (fun x => ((Q x).natAbs : Int))) ^ 2
      · exact hle
      · exfalso
        have hgt : 0 < ((2 ^ n : Nat) : Int) * SQ2 - 81 * (sumCube (fun x => ((Q x).natAbs : Int))) ^ 2 := by omega
        have hp := Int.mul_pos hpos2 hgt
        rw [Int.mul_sub] at hp; omega
  -- 5. Exact evaluation of `sumCube (Q^2)` from `affine_quartic_identity`:
  have hQ_l2_exact : sumCube (fun x => Q x * Q x) =
      (2 ^ n : Nat) *
        (2 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) -
         4 * ((4 ^ n : Nat) : Int) * Wgt + 3 * (Wgt * Wgt) -
         2 * (a0 ^ 4 + F4)) := by
    have hexp : ∀ x, Q x * Q x =
        (affPart f x) ^ 4 - 2 * (4 ^ n : Nat) * (affPart f x * affPart f x) +
        ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) := by
      intro x; unfold Q
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h4 : (affPart f x * affPart f x) * (affPart f x * affPart f x) = (affPart f x) ^ 4 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      have hc : ((4 ^ n : Nat) : Int) * (affPart f x * affPart f x) =
          (affPart f x * affPart f x) * ((4 ^ n : Nat) : Int) := Int.mul_comm _ _
      have h2 : 2 * ((4 ^ n : Nat) : Int) * (affPart f x * affPart f x) =
          (affPart f x * affPart f x) * ((4 ^ n : Nat) : Int) +
          (affPart f x * affPart f x) * ((4 ^ n : Nat) : Int) := by
        rw [Int.two_mul, Int.add_mul, hc]
      rw [h4, hc, h2]; omega
    rw [sumCube_congr hexp, sumCube_add, sumCube_sub,
        affine_quartic_identity f, sumCube_mul_left, hA_sq, sumCube_const]
    have hsub : a0 * a0 + W1 = (4 ^ n : Nat) - Wgt := by omega
    change ((2 ^ n : Nat) : Int) * (3 * (a0 * a0 + W1) ^ 2 - 2 * (a0 ^ 4 + F4)) -
        2 * ((4 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * (a0 * a0 + W1)) +
        ((2 ^ n : Nat) : Int) * (((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int)) = _
    rw [hsub]
    have hsq : (((4 ^ n : Nat) : Int) - Wgt) ^ 2 =
        ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) - 2 * ((4 ^ n : Nat) : Int) * Wgt + Wgt * Wgt := by
      have h2 : (((4 ^ n : Nat) : Int) - Wgt) ^ 2 = (((4 ^ n : Nat) : Int) - Wgt) * (((4 ^ n : Nat) : Int) - Wgt) := by
        simp [Int.pow_succ]
      rw [h2, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc : Wgt * ((4 ^ n : Nat) : Int) = ((4 ^ n : Nat) : Int) * Wgt := Int.mul_comm _ _
      have h2m : 2 * ((4 ^ n : Nat) : Int) * Wgt = ((4 ^ n : Nat) : Int) * Wgt + ((4 ^ n : Nat) : Int) * Wgt := by
        rw [Int.two_mul, Int.add_mul]
      rw [hc, h2m]; omega
    rw [hsq]
    have e2 : 2 * ((4 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * (((4 ^ n : Nat) : Int) - Wgt)) =
        ((2 ^ n : Nat) : Int) * (2 * ((4 ^ n : Nat) : Int) * (((4 ^ n : Nat) : Int) - Wgt)) := by ac_rfl
    rw [e2, ← Int.mul_sub, ← Int.mul_add]
    congr 1
    rw [Int.mul_sub]
    have p1 : 2 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) =
        2 * (((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int)) := by ac_rfl
    have p2 : 2 * ((4 ^ n : Nat) : Int) * Wgt = 2 * (((4 ^ n : Nat) : Int) * Wgt) := by ac_rfl
    have p3 : 4 * ((4 ^ n : Nat) : Int) * Wgt = 4 * (((4 ^ n : Nat) : Int) * Wgt) := by ac_rfl
    rw [p1, p2, p3]
    omega
  -- 6. Put steps 3, 4, 5 together and cancel `4^n * 4^n`!
  have hbound_Q := Int.le_trans hQ_l2_le (Int.mul_le_mul_of_nonneg_left hQ_l1_sq (by omega : (0 : Int) ≤ 81))
  rw [hQ_l2_exact] at hbound_Q
  have h4 : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
    have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
    exact_mod_cast this
  have hL : ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) *
      (2 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) -
       4 * ((4 ^ n : Nat) : Int) * Wgt + 3 * (Wgt * Wgt) -
       2 * (a0 ^ 4 + F4))) =
      ((4 ^ n : Nat) : Int) *
      (2 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) -
       4 * ((4 ^ n : Nat) : Int) * Wgt + 3 * (Wgt * Wgt) -
       2 * (a0 ^ 4 + F4)) := by
    rw [← Int.mul_assoc, ← h4]
  have hR : 81 * (4 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) * Wgt) =
      ((4 ^ n : Nat) : Int) * (324 * ((4 ^ n : Nat) : Int) * Wgt) := by
    have : (81 : Int) * 4 = 324 := rfl
    calc _ = (81 * 4) * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) * Wgt := by ac_rfl
      _ = 324 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) * Wgt := by rw [this]
      _ = _ := by ac_rfl
  rw [hL, hR] at hbound_Q
  have h4pos : (0 : Int) < (4 ^ n : Nat) := by
    have : 0 < 4 ^ n := Nat.pow_pos (by omega : 0 < 4); omega
  have hcancel1 :
      2 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) -
      4 * ((4 ^ n : Nat) : Int) * Wgt + 3 * (Wgt * Wgt) -
      2 * (a0 ^ 4 + F4) ≤ 324 * ((4 ^ n : Nat) : Int) * Wgt := by
    by_cases hle :
        2 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) -
        4 * ((4 ^ n : Nat) : Int) * Wgt + 3 * (Wgt * Wgt) -
        2 * (a0 ^ 4 + F4) ≤ 324 * ((4 ^ n : Nat) : Int) * Wgt
    · exact hle
    · exfalso
      have hgt : 0 < (2 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) -
          4 * ((4 ^ n : Nat) : Int) * Wgt + 3 * (Wgt * Wgt) -
          2 * (a0 ^ 4 + F4)) - 324 * ((4 ^ n : Nat) : Int) * Wgt := by omega
      have hp := Int.mul_pos h4pos hgt
      rw [Int.mul_sub] at hp; omega
  have hWgt2_nn : 0 ≤ Wgt * Wgt := int_sq_nonneg Wgt
  have hstep_M : ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) ≤
      ((4 ^ n : Nat) : Int) * (M * M + 164 * Wgt) := by
    rw [Int.mul_add]
    have hm1 : (M * M) * ((4 ^ n : Nat) : Int) = ((4 ^ n : Nat) : Int) * (M * M) := Int.mul_comm _ _
    have hm2 : ((4 ^ n : Nat) : Int) * (164 * Wgt) = 164 * (((4 ^ n : Nat) : Int) * Wgt) := by ac_rfl
    have hm3 : 2 * ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) =
        2 * (((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int)) := by ac_rfl
    have hm4 : 4 * ((4 ^ n : Nat) : Int) * Wgt = 4 * (((4 ^ n : Nat) : Int) * Wgt) := by ac_rfl
    have hm5 : 324 * ((4 ^ n : Nat) : Int) * Wgt = 324 * (((4 ^ n : Nat) : Int) * Wgt) := by ac_rfl
    rw [hm1] at hF4_le
    rw [hm3, hm4, hm5] at hcancel1
    rw [hm2]
    omega
  by_cases hle : ((4 ^ n : Nat) : Int) ≤ M * M + 164 * Wgt
  · exact hle
  · exfalso
    have hgt : 0 < ((4 ^ n : Nat) : Int) - (M * M + 164 * Wgt) := by omega
    have hp := Int.mul_pos h4pos hgt
    rw [Int.mul_sub] at hp; omega

/-- Helper: there exists a mask `S` of weight `≤ 1` achieving `|f̂(S)| = maxDegLe1Abs f`. -/
theorem exists_degLe1_eq_max {n : Nat} (f : BoolVec n → Int) :
    ∃ S : BoolVec n, weight S ≤ 1 ∧ (walsh f S).natAbs = maxDegLe1Abs f := by
  unfold maxDegLe1Abs
  cases n with
  | zero =>
    refine ⟨zeroVec, by simp, ?_⟩
    simp [maxFin]
  | succ m =>
    rcases exists_eq_maxFin (Nat.zero_lt_succ m)
      (fun i : Fin (m + 1) => (walsh f (singletonVec i)).natAbs) with ⟨i, hi⟩
    by_cases h : (walsh f zeroVec).natAbs ≤ maxFin (fun j : Fin (m + 1) => (walsh f (singletonVec j)).natAbs)
    · refine ⟨singletonVec i, by rw [weight_singletonVec]; exact Nat.le_refl 1, ?_⟩
      rw [hi, Nat.max_eq_right h]
    · refine ⟨zeroVec, by simp, ?_⟩
      rw [Nat.max_eq_left (Nat.le_of_not_le h)]

/-- Hamming distance `|{x : f(x) ≠ g(x)}|` on `{0, 1}^n`. -/
def hammingDist {n : Nat} (f g : BoolVec n → Int) : Nat :=
  countCube (fun x => decide (f x ≠ g x))

theorem two_mul_hammingDist_eq_sub {n : Nat} {f : BoolVec n → Int} (hf : IsBooleanPM f)
    (S : BoolVec n) (s : Int) (hs : s = 1 ∨ s = -1) :
    2 * (hammingDist f (fun x => s * chi S x) : Int) = (2 ^ n : Nat) - s * walsh f S := by
  have hcount : (hammingDist f (fun x => s * chi S x) : Int) =
      sumCube (fun x => if f x ≠ s * chi S x then (1 : Int) else 0) := by
    have hgen : ∀ {m : Nat} (p : BoolVec m → Bool),
        (countCube p : Int) = sumCube (fun x => if p x then (1 : Int) else 0) := by
      intro m; induction m with
      | zero => intro p; simp only [countCube, sumCube]; cases p _ <;> rfl
      | succ m ih => intro p; simp only [countCube, sumCube, Int.natCast_add, ih]
    unfold hammingDist
    rw [hgen]
    apply sumCube_congr
    intro x
    by_cases h : f x = s * chi S x <;> simp [h]
  rw [hcount, ← sumCube_mul_left]
  unfold walsh
  have hconst1 : ((2 ^ n : Nat) : Int) = sumCube (fun (_ : BoolVec n) => (1 : Int)) := by
    rw [sumCube_const, Int.mul_one]
  rw [← sumCube_mul_left, hconst1, ← sumCube_sub]
  apply sumCube_congr
  intro x
  rcases hf x with hfx | hfx <;> rcases hs with rfl | rfl <;> rcases chi_pm S x with hc | hc <;>
    simp [hfx, hc]

/-- Universal Quantitative FKN Hamming Closeness Theorem (ALL `n : Nat`):
    Every Boolean `f : {0, 1}^n → {±1}` is within Hamming fraction `≤ 82 · W_{>1}[f]`
    of a constant (`±1`) or dictator (`±χ_i`):
    `2^n · dist(f, ±χ_S) ≤ 82 · ∑_{|T|>1} f̂(T)²` for some `|S| ≤ 1`. -/
theorem fkn_hamming_closeness {n : Nat} {f : BoolVec n → Int} (hf : IsBooleanPM f) :
    ∃ S : BoolVec n, weight S ≤ 1 ∧ ∃ s : Int, (s = 1 ∨ s = -1) ∧
      (2 ^ n : Nat) * (hammingDist f (fun x => s * chi S x) : Int) ≤ 82 * highWeightEnergy f := by
  rcases exists_degLe1_eq_max f with ⟨S, hSw, hSm⟩
  let s : Int := if 0 ≤ walsh f S then 1 else -1
  have hs : s = 1 ∨ s = -1 := by
    dsimp only [s]; by_cases h : 0 ≤ walsh f S <;> simp [h]
  have hs_val : s * walsh f S = (maxDegLe1Abs f : Int) := by
    rw [← hSm]
    dsimp only [s]
    cases hw : walsh f S with
    | ofNat m => simp
    | negSucc m =>
      have hneg : ¬(0 ≤ Int.negSucc m) := by omega
      simp [hneg]
  refine ⟨S, hSw, s, hs, ?_⟩
  have hdist := two_mul_hammingDist_eq_sub hf S s hs
  rw [hs_val] at hdist
  have hfkn := fkn_quantitative_stability hf
  let M : Int := (maxDegLe1Abs f : Int)
  have hM_nn : 0 ≤ M := Int.natCast_nonneg _
  have h2n_nn : (0 : Int) ≤ (2 ^ n : Nat) := Int.natCast_nonneg _
  have hM_le : M ≤ (2 ^ n : Nat) := by
    have hnn : 0 ≤ (hammingDist f (fun x => s * chi S x) : Int) := Int.natCast_nonneg _
    omega
  have h4 : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
    have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
    exact_mod_cast this
  have hdiff : ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) - M) ≤
      (((2 ^ n : Nat) : Int) + M) * (((2 ^ n : Nat) : Int) - M) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hprod : (((2 ^ n : Nat) : Int) + M) * (((2 ^ n : Nat) : Int) - M) =
      ((4 ^ n : Nat) : Int) - M * M := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, ← h4]
    have hc : M * ((2 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * M := Int.mul_comm _ _
    rw [hc]; omega
  rw [hprod] at hdiff
  have hfknM : ((4 ^ n : Nat) : Int) - M * M ≤ 164 * highWeightEnergy f := by
    change M * M + 164 * highWeightEnergy f ≥ (4 ^ n : Nat) at hfkn
    omega
  have h2dist : ((2 ^ n : Nat) : Int) * (2 * (hammingDist f (fun x => s * chi S x) : Int)) ≤
      164 * highWeightEnergy f := by
    rw [hdist]
    exact Int.le_trans hdiff hfknM
  have hpull : ((2 ^ n : Nat) : Int) * (2 * (hammingDist f (fun x => s * chi S x) : Int)) =
      2 * (((2 ^ n : Nat) : Int) * (hammingDist f (fun x => s * chi S x) : Int)) := by ac_rfl
  rw [hpull] at h2dist
  omega

/-- Exact `ε = 0` FKN Corollary — Universal Degree-`≤ 1` Boolean Dictator/Constant Rigidity (ALL `n : Nat`):
    Every Boolean function `f : {0, 1}^n → {±1}` with `deg(f) ≤ 1` is either a constant (`±1`)
    or a signed dictator (`±χ_{e_i}`). -/
theorem deg_le_one_boolean_rigidity {n : Nat} {f : BoolVec n → Int}
    (hf : IsBooleanPM f) (hdeg : HasDegLe f 1) :
    ∃ S : BoolVec n, weight S ≤ 1 ∧ ∃ s : Int, (s = 1 ∨ s = -1) ∧ ∀ x, f x = s * chi S x := by
  have hWgt0 : highWeightEnergy f = 0 := by
    unfold highWeightEnergy
    calc _ = sumCube (fun (_ : BoolVec n) => (0 : Int)) := by
          apply sumCube_congr
          intro S
          by_cases hgt : weight S > 1
          · rw [hdeg S hgt]; simp [hgt]
          · simp [hgt]
      _ = 0 := sumCube_zero
  rcases fkn_hamming_closeness hf with ⟨S, hSw, s, hs, hdist⟩
  rw [hWgt0, Int.mul_zero] at hdist
  have h2pos : (0 : Int) < (2 ^ n : Nat) := by
    have : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2); omega
  have hd0 : hammingDist f (fun x => s * chi S x) = 0 := by
    by_cases h0 : hammingDist f (fun x => s * chi S x) = 0
    · exact h0
    · exfalso
      have hpos : (0 : Int) < (hammingDist f (fun x => s * chi S x) : Int) := by omega
      have hp := Int.mul_pos h2pos hpos
      omega
  refine ⟨S, hSw, s, hs, fun x => ?_⟩
  have hf_false := (countCube_eq_zero_iff _).mp hd0 x
  by_cases heq : f x = s * chi S x
  · exact heq
  · simp [heq] at hf_false

/-- Explicit Constant-or-Dictator Form of Universal Degree-`≤ 1` Rigidity (ALL `n : Nat`). -/
theorem deg_le_one_const_or_dictator {n : Nat} {f : BoolVec n → Int}
    (hf : IsBooleanPM f) (hdeg : HasDegLe f 1) :
    (∀ x, f x = 1) ∨ (∀ x, f x = -1) ∨
    (∃ i : Fin n, (∀ x, f x = chi (singletonVec i) x) ∨ (∀ x, f x = -chi (singletonVec i) x)) := by
  rcases deg_le_one_boolean_rigidity hf hdeg with ⟨S, hSw, s, hs, hfx⟩
  by_cases hz : S = zeroVec
  · subst hz
    rcases hs with rfl | rfl
    · exact Or.inl (fun x => by rw [hfx x, chi_zero_left]; rfl)
    · exact Or.inr (Or.inl (fun x => by rw [hfx x, chi_zero_left]; rfl))
  · have hw1 : weight S = 1 := by
      have hpos := weight_pos_of_ne_zero hz; omega
    have hex : ∃ i : Fin n, S = singletonVec i := by
      have hgen : ∀ {m : Nat} (v : BoolVec m), weight v = 1 → ∃ i : Fin m, v = singletonVec i := by
        intro m; induction m with
        | zero => intro v h; simp [weight] at h
        | succ m ih =>
          intro v h; simp only [weight] at h
          cases hhd : headBit v
          · simp only [hhd, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
            rcases ih (tailBits v) h with ⟨j, hj⟩
            refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_⟩
            rw [singletonVec_succ, ← consBit_head_tail v, hhd, hj]
          · simp only [hhd, ↓reduceIte] at h
            have htlz : tailBits v = zeroVec := (weight_eq_zero_iff _).mp (by omega)
            refine ⟨⟨0, Nat.zero_lt_succ m⟩, ?_⟩
            rw [singletonVec_zero, ← consBit_head_tail v, hhd, htlz]
      exact hgen S hw1
    rcases hex with ⟨i, rfl⟩
    refine Or.inr (Or.inr ⟨i, ?_⟩)
    rcases hs with rfl | rfl
    · exact Or.inl (fun x => by rw [hfx x, Int.one_mul])
    · exact Or.inr (fun x => by rw [hfx x, Int.neg_one_mul])

end BooleanComplexityQuartet
