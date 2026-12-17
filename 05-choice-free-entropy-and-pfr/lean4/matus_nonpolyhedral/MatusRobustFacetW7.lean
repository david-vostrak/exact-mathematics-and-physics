-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import MatusIntegerFacetW7

namespace MatusRobustFacetW7

open MatusTangentBandW7 MatusTangentGlueW7 MatusTangentSymW7 MatusIntegerFacetW7

theorem robust_row_violated (ap an : Nat → Nat) (m c D : Nat) (hm : 1 ≤ m)
    (hL : sumOver ms (fun S => lInd S * ap S) + D ≤ sumOver ms (fun S => lInd S * an S))
    (hu : 27 ^ sumOver ms ap * 4 ^ sumOver ms (fun S => qInd S * an S) ≤
      2 ^ (3 * c) * (27 ^ sumOver ms an * 4 ^ sumOver ms (fun S => qInd S * ap S)))
    (hv : (3 * m + 1) ^ ((3 * m + 1) * sumOver ms an) * prodOver ms (fun S => prodS S [m, m, m, 1] ^ ap S) ≤
      2 ^ (c * (3 * m + 1)) * ((3 * m + 1) ^ ((3 * m + 1) * sumOver ms ap) *
        prodOver ms (fun S => prodS S [m, m, m, 1] ^ an S)))
    (hbig : 256 ^ (sumOver ms ap + sumOver ms an) * 2 ^ (6 * c * (3 * m + 1)) < (3 * m + 1) ^ (3 * D)) :
    False := by
  have s1 := prod_le ms 256 (fun S => bigA S m) (fun S => bigB S m) ap (fun S h => (band_AB S m hm h).1)
  have s2 := prod_le ms 256 (fun S => bigB S m) (fun S => bigA S m) an (fun S h => (band_AB S m hm h).2)
  have hA := prodA m ap
  have hA' := prodA m an
  have hB := prodB m ap
  have hB' := prodB m an
  have hE := exp_identity m ap
  have hE' := exp_identity m an
  rw [hA, hB] at s1
  rw [hA', hB'] at s2
  generalize prodOver ms (fun S => prodS S [m, m, m, 1] ^ ap S) = Pp at hv s1
  generalize prodOver ms (fun S => prodS S [m, m, m, 1] ^ an S) = Pn at hv s2
  generalize sumOver ms (fun S => (3 * (3 * m + 1) - 3 * lInd S) * ap S) = Ep at hE s1
  generalize sumOver ms (fun S => (3 * (3 * m + 1) - 3 * lInd S) * an S) = En at hE' s2
  generalize sumOver ms (fun S => lInd S * ap S) = lp at hL hE
  generalize sumOver ms (fun S => lInd S * an S) = ln at hL hE'
  generalize sumOver ms (fun S => qInd S * ap S) = wp at hu s1
  generalize sumOver ms (fun S => qInd S * an S) = wn at hu s2
  generalize sumOver ms ap = sp at hu hv s1 hE hbig
  generalize sumOver ms an = sn at hu hv s2 hE' hbig
  generalize hN : 3 * m + 1 = N at hv s1 s2 hE hE' hbig
  have hNpos : 0 < N := by omega
  have hv3 : N ^ (3 * (N * sn)) * Pp ^ 3 ≤ 2 ^ (3 * (c * N)) * (N ^ (3 * (N * sp)) * Pn ^ 3) := by
    have := Nat.pow_le_pow_left hv 3
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at this
    rw [Nat.mul_comm (N * sn) 3, Nat.mul_comm (c * N) 3, Nat.mul_comm (N * sp) 3] at this
    exact this
  have hu' : 27 ^ (N * sp) * 4 ^ (N * wn) ≤ 2 ^ (3 * c * N) * (27 ^ (N * sn) * 4 ^ (N * wp)) := by
    have := Nat.pow_le_pow_left hu N
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_mul, ← Nat.pow_mul] at this
    rw [Nat.mul_comm sp N, Nat.mul_comm wn N, Nat.mul_comm sn N, Nat.mul_comm wp N] at this
    exact this
  have c1 : N ^ (3 * (N * sn)) * (N ^ Ep * 4 ^ (N * wp)) ≤
      256 ^ sp * 2 ^ (3 * (c * N)) * (N ^ (3 * (N * sp)) * (Pn ^ 3 * 27 ^ (N * sp))) := by
    calc N ^ (3 * (N * sn)) * (N ^ Ep * 4 ^ (N * wp))
        ≤ N ^ (3 * (N * sn)) * (256 ^ sp * (Pp ^ 3 * 27 ^ (N * sp))) := Nat.mul_le_mul_left _ s1
      _ = 256 ^ sp * 27 ^ (N * sp) * (N ^ (3 * (N * sn)) * Pp ^ 3) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ 256 ^ sp * 27 ^ (N * sp) * (2 ^ (3 * (c * N)) * (N ^ (3 * (N * sp)) * Pn ^ 3)) :=
          Nat.mul_le_mul_left _ hv3
      _ = 256 ^ sp * 2 ^ (3 * (c * N)) * (N ^ (3 * (N * sp)) * (Pn ^ 3 * 27 ^ (N * sp))) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have c2 : N ^ (3 * (N * sn)) * (N ^ Ep * 4 ^ (N * wp)) * 27 ^ (N * sn) ≤
      256 ^ sp * 2 ^ (3 * (c * N)) * N ^ (3 * (N * sp)) * 27 ^ (N * sp) * (256 ^ sn * (N ^ En * 4 ^ (N * wn))) := by
    calc N ^ (3 * (N * sn)) * (N ^ Ep * 4 ^ (N * wp)) * 27 ^ (N * sn)
        ≤ 256 ^ sp * 2 ^ (3 * (c * N)) * (N ^ (3 * (N * sp)) * (Pn ^ 3 * 27 ^ (N * sp))) * 27 ^ (N * sn) :=
          Nat.mul_le_mul_right _ c1
      _ = 256 ^ sp * 2 ^ (3 * (c * N)) * N ^ (3 * (N * sp)) * 27 ^ (N * sp) * (Pn ^ 3 * 27 ^ (N * sn)) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ 256 ^ sp * 2 ^ (3 * (c * N)) * N ^ (3 * (N * sp)) * 27 ^ (N * sp) * (256 ^ sn * (N ^ En * 4 ^ (N * wn))) :=
          Nat.mul_le_mul_left _ s2
  have c3 : N ^ (3 * (N * sn)) * N ^ Ep * (27 ^ (N * sn) * 4 ^ (N * wp)) ≤
      256 ^ (sp + sn) * 2 ^ (3 * (c * N)) * N ^ (3 * (N * sp)) * N ^ En * (27 ^ (N * sp) * 4 ^ (N * wn)) := by
    calc N ^ (3 * (N * sn)) * N ^ Ep * (27 ^ (N * sn) * 4 ^ (N * wp))
        = N ^ (3 * (N * sn)) * (N ^ Ep * 4 ^ (N * wp)) * 27 ^ (N * sn) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ _ := c2
      _ = 256 ^ (sp + sn) * 2 ^ (3 * (c * N)) * N ^ (3 * (N * sp)) * N ^ En * (27 ^ (N * sp) * 4 ^ (N * wn)) := by
          rw [Nat.pow_add]
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have c4 : N ^ (3 * (N * sn)) * N ^ Ep * (27 ^ (N * sn) * 4 ^ (N * wp)) ≤
      256 ^ (sp + sn) * 2 ^ (3 * (c * N)) * N ^ (3 * (N * sp)) * N ^ En * (2 ^ (3 * c * N) * (27 ^ (N * sn) * 4 ^ (N * wp))) :=
    Nat.le_trans c3 (Nat.mul_le_mul_left _ hu')
  have hZ : 0 < 27 ^ (N * sn) * 4 ^ (N * wp) := Nat.mul_pos (ppos _ _ (by decide)) (ppos _ _ (by decide))
  have c5 : N ^ (3 * (N * sn)) * N ^ Ep ≤ 256 ^ (sp + sn) * 2 ^ (6 * c * N) * (N ^ (3 * (N * sp)) * N ^ En) := by
    have e : 256 ^ (sp + sn) * 2 ^ (3 * (c * N)) * N ^ (3 * (N * sp)) * N ^ En * (2 ^ (3 * c * N) * (27 ^ (N * sn) * 4 ^ (N * wp))) =
        (256 ^ (sp + sn) * 2 ^ (6 * c * N) * (N ^ (3 * (N * sp)) * N ^ En)) * (27 ^ (N * sn) * 4 ^ (N * wp)) := by
      rw [show 6 * c * N = 3 * (c * N) + 3 * c * N by
        rw [Nat.mul_assoc 3 c N, Nat.mul_assoc 6 c N]; omega, Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.pow_add]
    rw [e] at c4
    exact Nat.le_of_mul_le_mul_right c4 hZ
  rw [← Nat.pow_add, ← Nat.pow_add] at c5
  have hexp : 3 * (N * sn) + Ep = (3 * (N * sp) + En) + 3 * (ln - lp) := by
    have h1 : 3 * N * sp = 3 * (N * sp) := Nat.mul_assoc 3 N sp
    have h2 : 3 * N * sn = 3 * (N * sn) := Nat.mul_assoc 3 N sn
    omega
  rw [hexp, Nat.pow_add] at c5
  have hT : 0 < N ^ (3 * (N * sp) + En) := ppos _ _ hNpos
  have c6 : N ^ (3 * (ln - lp)) ≤ 256 ^ (sp + sn) * 2 ^ (6 * c * N) := by
    have : N ^ (3 * (ln - lp)) * N ^ (3 * (N * sp) + En) ≤
        (256 ^ (sp + sn) * 2 ^ (6 * c * N)) * N ^ (3 * (N * sp) + En) := by
      rw [Nat.mul_comm (N ^ (3 * (ln - lp)))]
      exact c5
    exact Nat.le_of_mul_le_mul_right this hT
  have c7 : N ^ (3 * D) ≤ N ^ (3 * (ln - lp)) := Nat.pow_le_pow_right hNpos (by omega)
  omega

structure RowSeq where
  ap : Nat → Nat → Nat
  an : Nat → Nat → Nat

def RowSeq.sp (R : RowSeq) (M : Nat) : Nat := sumOver ms (R.ap M)
def RowSeq.sn (R : RowSeq) (M : Nat) : Nat := sumOver ms (R.an M)
def RowSeq.wp (R : RowSeq) (M : Nat) : Nat := sumOver ms (fun S => qInd S * R.ap M S)
def RowSeq.wn (R : RowSeq) (M : Nat) : Nat := sumOver ms (fun S => qInd S * R.an M S)
def RowSeq.lp (R : RowSeq) (M : Nat) : Nat := sumOver ms (fun S => lInd S * R.ap M S)
def RowSeq.ln (R : RowSeq) (M : Nat) : Nat := sumOver ms (fun S => lInd S * R.an M S)

theorem key_arith (A p r j M D sp sn lp ln N : Nat) (hp : 1 ≤ p)
    (hj : j = 16 * A * r + 1) (hM : M = r * (64 + 180 * N) + 24 * j * r + 1)
    (hsize : sp + sn ≤ M * A + 8) (hdir : M * p + r * lp ≤ r * ln + 8 * r) (hD : D = ln - lp) :
    8 * (sp + sn) + 180 * N < j * (3 * D) := by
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
  have hbound : r * (8 * (sp + sn) + 180 * N) ≤ r * (8 * (M * A)) + r * (64 + 180 * N) := by
    have : 8 * (sp + sn) + 180 * N ≤ 8 * (M * A) + (64 + 180 * N) := by omega
    calc r * (8 * (sp + sn) + 180 * N) ≤ r * (8 * (M * A) + (64 + 180 * N)) := Nat.mul_le_mul_left r this
      _ = r * (8 * (M * A)) + r * (64 + 180 * N) := Nat.mul_add _ _ _
  have hfinal : r * (8 * (sp + sn) + 180 * N) < r * (j * (3 * D)) := by
    have e3 : 3 * j * (r * D + 8 * r) = r * (j * (3 * D)) + 24 * j * r := by
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have : r * (8 * (M * A)) + M ≤ r * (j * (3 * D)) + 24 * j * r := by
      rw [← e3]; exact Nat.le_trans hMA h3
    omega
  exact Nat.lt_of_not_le (fun hc => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hfinal (Nat.mul_le_mul_left r hc)))

theorem pow2_strict (b d : Nat) (h : b < d) : 2 ^ b < 2 ^ d := by
  have h1 : 2 ^ (b + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) h
  have h2 : 0 < 2 ^ b := ppos 2 b (by decide)
  rw [Nat.pow_succ] at h1
  omega

theorem real_normal_direction (R : RowSeq) (A p r : Nat) (hp : 1 ≤ p)
    (hsize : ∀ M, R.sp M + R.sn M ≤ M * A + 8)
    (hdir : ∀ M, M * p + r * R.lp M ≤ r * R.ln M + 8 * r)
    (hu : ∀ M, 27 ^ R.sp M * 4 ^ R.wn M ≤ 2 ^ (3 * 30) * (27 ^ R.sn M * 4 ^ R.wp M))
    (hv : ∀ M m, 1 ≤ m →
      (3 * m + 1) ^ ((3 * m + 1) * R.sn M) * prodOver ms (fun S => prodS S [m, m, m, 1] ^ R.ap M S) ≤
        2 ^ (30 * (3 * m + 1)) * ((3 * m + 1) ^ ((3 * m + 1) * R.sp M) *
          prodOver ms (fun S => prodS S [m, m, m, 1] ^ R.an M S))) :
    False := by
  have hm : 1 ≤ 2 ^ (16 * A * r + 1) := ppos 2 _ (by decide)
  have key := key_arith A p r (16 * A * r + 1)
    (r * (64 + 180 * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1)
    (R.ln (r * (64 + 180 * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1) -
      R.lp (r * (64 + 180 * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1))
    (R.sp (r * (64 + 180 * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1))
    (R.sn (r * (64 + 180 * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1))
    (R.lp (r * (64 + 180 * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1))
    (R.ln (r * (64 + 180 * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1))
    (3 * 2 ^ (16 * A * r + 1) + 1) hp rfl rfl (hsize _) (hdir _) rfl
  generalize r * (64 + 180 * (3 * 2 ^ (16 * A * r + 1) + 1)) + 24 * (16 * A * r + 1) * r + 1 = M at key
  generalize 16 * A * r + 1 = j at key hm
  have hDpos : 0 < R.ln M - R.lp M := by
    rcases Nat.eq_zero_or_pos (R.ln M - R.lp M) with h | h
    · rw [h, Nat.mul_zero] at key
      omega
    · exact h
  have hD : R.lp M + (R.ln M - R.lp M) ≤ R.ln M := by omega
  apply robust_row_violated (R.ap M) (R.an M) (2 ^ j) 30 (R.ln M - R.lp M) hm hD
    (hu M) (hv M (2 ^ j) hm)
  generalize hN : 3 * 2 ^ j + 1 = N at key ⊢
  have h256 : 256 ^ (sumOver ms (R.ap M) + sumOver ms (R.an M)) * 2 ^ (6 * 30 * N) =
      2 ^ (8 * (R.sp M + R.sn M) + 180 * N) := by
    unfold RowSeq.sp RowSeq.sn
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul, ← Nat.pow_add, show 6 * 30 * N = 180 * N by omega]
  rw [h256]
  have hlt : 2 ^ (8 * (R.sp M + R.sn M) + 180 * N) < 2 ^ (j * (3 * (R.ln M - R.lp M))) := pow2_strict _ _ key
  have hjN : 2 ^ j ≤ N := by omega
  have hpow : 2 ^ (j * (3 * (R.ln M - R.lp M))) ≤ N ^ (3 * (R.ln M - R.lp M)) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hjN _
  exact Nat.lt_of_lt_of_le hlt hpow

end MatusRobustFacetW7
