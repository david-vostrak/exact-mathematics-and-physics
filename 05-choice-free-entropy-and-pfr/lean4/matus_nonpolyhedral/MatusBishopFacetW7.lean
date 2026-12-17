-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import MatusRobustFacetW7

namespace MatusBishopFacetW7

open MatusTangentBandW7 MatusTangentGlueW7 MatusTangentSymW7 MatusIntegerFacetW7 MatusRobustFacetW7

theorem key_arith_gen (A B c p r j M D sp sn lp ln N : Nat) (hp : 1 ≤ p)
    (hj : j = 16 * A * r + 1) (hM : M = r * (8 * B + 6 * c * N) + 24 * j * r + 1)
    (hsize : sp + sn ≤ M * A + B) (hdir : M * p + r * lp ≤ r * ln + 8 * r) (hD : D = ln - lp) :
    8 * (sp + sn) + 6 * c * N < j * (3 * D) := by
  have hrD : M * p ≤ r * D + 8 * r := by
    rw [hD, Nat.mul_sub]
    have : r * lp ≤ r * ln + 8 * r := by
      have := Nat.le_add_left (r * lp) (M * p)
      omega
    omega
  have hMp : M ≤ M * p := by
    calc M = M * 1 := (Nat.mul_one M).symm
      _ ≤ M * p := Nat.mul_le_mul_left M hp
  have h3 : 3 * j * M ≤ 3 * j * (r * D + 8 * r) := Nat.mul_le_mul_left _ (Nat.le_trans hMp hrD)
  have hjr : 3 * j = 48 * A * r + 3 := by
    rw [hj, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hMA : r * (8 * (M * A)) + M ≤ 3 * j * M := by
    rw [hjr]
    have e1 : (48 * A * r + 3) * M = 48 * (A * r * M) + 3 * M := by
      rw [Nat.add_mul, Nat.mul_assoc 48 A r, Nat.mul_assoc 48 (A * r) M]
    have e2 : r * (8 * (M * A)) = 8 * (A * r * M) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [e1, e2]
    omega
  have hbound : r * (8 * (sp + sn) + 6 * c * N) ≤ r * (8 * (M * A)) + r * (8 * B + 6 * c * N) := by
    have : 8 * (sp + sn) + 6 * c * N ≤ 8 * (M * A) + (8 * B + 6 * c * N) := by omega
    calc r * (8 * (sp + sn) + 6 * c * N) ≤ r * (8 * (M * A) + (8 * B + 6 * c * N)) := Nat.mul_le_mul_left r this
      _ = r * (8 * (M * A)) + r * (8 * B + 6 * c * N) := Nat.mul_add _ _ _
  have hfinal : r * (8 * (sp + sn) + 6 * c * N) < r * (j * (3 * D)) := by
    have e3 : 3 * j * (r * D + 8 * r) = r * (j * (3 * D)) + 24 * j * r := by
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have : r * (8 * (M * A)) + M ≤ r * (j * (3 * D)) + 24 * j * r := by
      rw [← e3]; exact Nat.le_trans hMA h3
    omega
  exact Nat.lt_of_not_le (fun hc => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hfinal (Nat.mul_le_mul_left r hc)))

theorem real_normal_direction_gen (R : RowSeq) (A B c p r : Nat) (hp : 1 ≤ p)
    (hsize : ∀ M, R.sp M + R.sn M ≤ M * A + B)
    (hdir : ∀ M, M * p + r * R.lp M ≤ r * R.ln M + 8 * r)
    (hu : ∀ M, 27 ^ R.sp M * 4 ^ R.wn M ≤ 2 ^ (3 * c) * (27 ^ R.sn M * 4 ^ R.wp M))
    (hv : ∀ M m, 1 ≤ m →
      (3 * m + 1) ^ ((3 * m + 1) * R.sn M) * prodOver ms (fun S => prodS S [m, m, m, 1] ^ R.ap M S) ≤
        2 ^ (c * (3 * m + 1)) * ((3 * m + 1) ^ ((3 * m + 1) * R.sp M) *
          prodOver ms (fun S => prodS S [m, m, m, 1] ^ R.an M S))) :
    False := by
  have hm : 1 ≤ 2 ^ (16 * A * r + 1) := ppos 2 _ (by decide)
  have key := key_arith_gen A B c p r (16 * A * r + 1)
    (r * (8 * B + 6 * c * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1)
    (R.ln (r * (8 * B + 6 * c * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1) -
      R.lp (r * (8 * B + 6 * c * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1))
    (R.sp (r * (8 * B + 6 * c * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1))
    (R.sn (r * (8 * B + 6 * c * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1))
    (R.lp (r * (8 * B + 6 * c * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1))
    (R.ln (r * (8 * B + 6 * c * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1))
    (3 * 2 ^ (16 * A * r + 1) + 1) hp rfl rfl (hsize _) (hdir _) rfl
  generalize r * (8 * B + 6 * c * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1 = M at key
  generalize 16 * A * r + 1 = j at key hm
  have hDpos : 0 < R.ln M - R.lp M := by
    rcases Nat.eq_zero_or_pos (R.ln M - R.lp M) with h | h
    · rw [h, Nat.mul_zero] at key
      omega
    · exact h
  have hD : R.lp M + (R.ln M - R.lp M) ≤ R.ln M := by omega
  apply robust_row_violated (R.ap M) (R.an M) (2 ^ j) c (R.ln M - R.lp M) hm hD (hu M) (hv M (2 ^ j) hm)
  generalize hN : 3 * 2 ^ j + 1 = N at key ⊢
  have h256 : 256 ^ (sumOver ms (R.ap M) + sumOver ms (R.an M)) * 2 ^ (6 * c * N) =
      2 ^ (8 * (R.sp M + R.sn M) + 6 * c * N) := by
    unfold RowSeq.sp RowSeq.sn
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul, ← Nat.pow_add]
  rw [h256]
  have hlt : 2 ^ (8 * (R.sp M + R.sn M) + 6 * c * N) < 2 ^ (j * (3 * (R.ln M - R.lp M))) := pow2_strict _ _ key
  have hjN : 2 ^ j ≤ N := by omega
  have hpow : 2 ^ (j * (3 * (R.ln M - R.lp M))) ≤ N ^ (3 * (R.ln M - R.lp M)) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hjN _
  exact Nat.lt_of_lt_of_le hlt hpow

structure BishopRow where
  z : Nat → Nat → Int
  A : Nat
  bound : ∀ M, sumOver ms (fun S => (z M S).natAbs) ≤ M * A + 15

def BishopRow.seq (a : BishopRow) : RowSeq := ⟨fun M S => (a.z M S).toNat, fun M S => (-(a.z M S)).toNat⟩

def orthH0 (a : BishopRow) : Prop :=
  ∀ M, 27 ^ a.seq.sp M * 4 ^ a.seq.wn M ≤ 2 ^ (3 * 32) * (27 ^ a.seq.sn M * 4 ^ a.seq.wp M)

def nonnegOn (a : BishopRow) (m : Nat) : Prop :=
  ∀ M, (3 * m + 1) ^ ((3 * m + 1) * a.seq.sn M) * prodOver ms (fun S => prodS S [m, m, m, 1] ^ a.seq.ap M S) ≤
    2 ^ (32 * (3 * m + 1)) * ((3 * m + 1) ^ ((3 * m + 1) * a.seq.sp M) *
      prodOver ms (fun S => prodS S [m, m, m, 1] ^ a.seq.an M S))

def negOnL (a : BishopRow) : Prop :=
  ∃ p r, 1 ≤ p ∧ ∀ M, M * p + r * a.seq.lp M ≤ r * a.seq.ln M + 8 * r

theorem sum_parts (a : BishopRow) (M : Nat) : a.seq.sp M + a.seq.sn M = sumOver ms (fun S => (a.z M S).natAbs) := by
  unfold RowSeq.sp RowSeq.sn BishopRow.seq
  rw [← sum_add]
  apply sum_congr
  intro S _
  show (a.z M S).toNat + (-(a.z M S)).toNat = (a.z M S).natAbs
  omega

theorem bishop_corollary_R (a : BishopRow) (h0 : orthH0 a) (hv : ∀ m, 1 ≤ m → nonnegOn a m) : ¬ negOnL a := by
  intro hneg
  obtain ⟨p, r, hp, hdir⟩ := hneg
  exact real_normal_direction_gen a.seq a.A 15 32 p r hp
    (fun M => by rw [sum_parts]; exact a.bound M) hdir (fun M => h0 M) (fun M m hm => hv m hm M)

end MatusBishopFacetW7
