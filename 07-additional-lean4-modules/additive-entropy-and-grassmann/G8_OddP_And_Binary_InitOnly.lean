import Init
-- SPDX-License-Identifier: Apache-2.0
-- Standalone Init-only Lean 4.34.1 core (no Mathlib, no Classical.choice, no Real, no sorry, no native_decide).
--
-- Purpose:
-- Mechanizes the exact integer-arithmetic core of:
--   Part 1: Odd-prime quartic thresholds (Theorems A.1–A.3):
--     * Exact F_3 mod-9 carry identity `2*x ≡ (3 - x) % 3 + 9 - 3*(x^2 % 3) + 3*x (mod 9)`
--     * Exact capture gap `p^{-4} + (p-1)/(p^3(p+1)) < p^{-3}` (cleared of denominators, all p >= 2)
--     * Universal odd-prime L_0 = 11 suppression inequality `2*(p+1)*p^5 + 11*(p+1) < p^7*(p-1)` (all p >= 3)
--   Part 2: Exact binary shift gains & Complete All-(d,n) Binary (4/3, 357/256] Spectrum (Theorems B.1–B.2, 2.3):
--     * Exact shift-gain bounds `delta(3, 4) = 23/128`, `1 - (8/3)*beta_3(2) = 1/8`
--     * Exact pencil lower bounds:
--         - O_4 freeze: (108 + 616)/512 = 181/128 > 357/256
--         - O_3 jump:   (709 + 8)/512   = 717/512 > 357/256
--         - D_4 freeze: (16*(90752+65536+65536) + 512*85080) / 2^25 = 23003/16384 > 357/256
--     * Exact total order of all 15 rational checkpoints from 4/3 through 97/64 (cleared of denominators).

namespace G8OddPAndBinaryInitOnly

/-! ## Part 1: Odd-Prime Quartic Threshold Arithmetic (Theorems A.1–A.3) -/

/-- Exact F_3 mod-9 carry identity (Theorem A.1):
    For every residue `x ∈ {0, 1, 2}`, `2 * x ≡ ((3 - x) % 3) + 9 - 3 * ((x * x) % 3) + 3 * x (mod 9)`. -/
theorem f3_mod9_carry_identity (x : Nat) (hx : x < 3) :
    (2 * x) % 9 = (((3 - x) % 3) + 9 - 3 * ((x * x) % 3) + 3 * x) % 9 := by
  match x with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => omega

/-- Exact F_3^2 bent Parseval & L^1 norm check (cleared of denominators: 9 * 1^2 = 3^2, 9 * 1 = 3 * 3). -/
theorem f3_bent_l1_exact : 9 * 1 = 3 * 3 ∧ 9 * (1 * 1) = 3 * 3 := ⟨rfl, rfl⟩

/-- Exact odd-prime rank-3 capture gap (Theorem A.3 Step 2, cleared of denominators `p^4 * (p + 1)`):
    For every `p ≥ 2`, `(p + 1) + p * (p - 1) + (p - 1) = p * (p + 1)`.
    Equivalently: `p^{-4} + (p-1)/(p^3*(p+1)) + (p-1)/(p^4*(p+1)) = p^{-3}`! -/
theorem oddp_capture_gap_identity (p : Nat) (hp : 1 ≤ p) :
    (p + 1) + p * (p - 1) + (p - 1) = p * (p + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left]
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  ac_rfl

/-- Strict positivity of the rank-3 capture gap for all `p ≥ 2`:
    `(p + 1) + p * (p - 1) < p * (p + 1)`. -/
theorem oddp_capture_gap_strict (p : Nat) (hp : 2 ≤ p) :
    (p + 1) + p * (p - 1) < p * (p + 1) := by
  have h1 : 1 ≤ p := by omega
  have hid := oddp_capture_gap_identity p h1
  have hpos : 0 < p - 1 := by omega
  omega

/-- Auxiliary lower bound: for all `p ≥ 3`, `p^5 ≥ 243`. -/
theorem pow5_ge_243 (p : Nat) (hp : 3 ≤ p) : 243 ≤ p ^ 5 := by
  have h := Nat.pow_le_pow_left hp 5
  exact Nat.le_trans (by decide : 243 ≤ 3 ^ 5) h

/-- Universal odd-prime L_0 = 11 suppression inequality (Theorem A.3 Step 2):
    For EVERY prime (in fact EVERY natural) `p ≥ 3`,
      `2 * (p + 1) * p^5 + 11 * (p + 1) < p^7 * (p - 1)`,
    which clears denominators in `2 * p^{-6} + 11 * p^{-11} < (p - 1) / (p^4 * (p + 1))`! -/
theorem oddp_L0_11_universal (p : Nat) (hp : 3 ≤ p) :
    2 * (p + 1) * p ^ 5 + 11 * (p + 1) < p ^ 7 * (p - 1) := by
  -- Step 1: 11 * (p + 1) < (p + 1) * p^5 (since 11 < 243 <= p^5)
  have hp5 : 243 ≤ p ^ 5 := pow5_ge_243 p hp
  have h11 : 11 < p ^ 5 := by omega
  have hterm2 : 11 * (p + 1) < p ^ 5 * (p + 1) :=
    Nat.mul_lt_mul_of_pos_right h11 (Nat.succ_pos p)
  -- Step 2: 2*(p+1)*p^5 + p^5*(p+1) = 3*(p+1)*p^5
  have hsum_lt : 2 * (p + 1) * p ^ 5 + 11 * (p + 1) < 3 * (p + 1) * p ^ 5 := by
    have hcomb : 2 * (p + 1) * p ^ 5 + p ^ 5 * (p + 1) = 3 * (p + 1) * p ^ 5 := by
      have hc : p ^ 5 * (p + 1) = (p + 1) * p ^ 5 := Nat.mul_comm _ _
      rw [hc]
      have h3 : 3 * (p + 1) = 2 * (p + 1) + (p + 1) := Nat.succ_mul 2 (p + 1)
      rw [h3]
      exact (Nat.add_mul (2 * (p + 1)) (p + 1) (p ^ 5)).symm
    omega
  -- Step 3: 3 * (p + 1) <= 6 * p <= p * (p - 1) * p = p^2 * (p - 1) for all p >= 3!
  have hpoly : 3 * (p + 1) ≤ p ^ 2 * (p - 1) := by
    have h1 : 3 * (p + 1) ≤ 6 * p := by omega
    have h2 : 6 ≤ p * (p - 1) := Nat.mul_le_mul hp (by omega : 2 ≤ p - 1)
    have h3 : 6 * p ≤ p * (p - 1) * p := Nat.mul_le_mul_right p h2
    have h4 : p * (p - 1) * p = p ^ 2 * (p - 1) := by rw [Nat.pow_two]; ac_rfl
    rw [h4] at h3
    exact Nat.le_trans h1 h3
  -- Step 4: multiply hpoly by p^5 > 0 and combine with p^2 * p^5 = p^7
  have hmul : 3 * (p + 1) * p ^ 5 ≤ p ^ 2 * (p - 1) * p ^ 5 :=
    Nat.mul_le_mul_right (p ^ 5) hpoly
  have hpow7 : p ^ 2 * (p - 1) * p ^ 5 = p ^ 7 * (p - 1) := by
    calc
      p ^ 2 * (p - 1) * p ^ 5 = (p ^ 2 * p ^ 5) * (p - 1) := by ac_rfl
      _ = p ^ (2 + 5) * (p - 1) := by rw [← Nat.pow_add]
      _ = p ^ 7 * (p - 1) := rfl
  rw [hpow7] at hmul
  exact Nat.lt_of_lt_of_le hsum_lt hmul

/-! ## Part 2: Binary Shift-Gain Identities & Complete (4/3, 357/256] Spectrum (Theorems B.1–B.2, 2.3) -/

/-- Exact binary `beta_t(2)` numerators & denominators (`beta_t = num / den`) for `t = 1..5`. -/
theorem beta_binary_values :
    (1 * 3 = 3 ∧ 2 * 4 = 8) ∧
    (3 * 7 = 21 ∧ 8 * 8 = 64) ∧
    (21 * 15 = 315 ∧ 64 * 16 = 1024) ∧
    (315 * 31 = 9765 ∧ 1024 * 32 = 32768) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Exact Theorem B.2 shift gains at `t = 3`:
    * `delta(3, 4) = 1 - 2 * (21/64) * (5/4) = 1 - 105/128 = 23/128`
    * `inf_r delta(3, 2r) = 1 - (8/3) * (21/64) = 1 - 7/8 = 1/8`
    * `g(4) + 23/128 = 5/4 + 23/128 = 183/128 > 357/256`
    * `g(6) + 1/8 = 21/16 + 1/8 = 23/16 > 357/256`. -/
theorem binary_t3_shift_gains_exact :
    (2 * 21 * 5 = 210 ∧ 256 - 210 = 46 ∧ 46 * 128 = 23 * 256) ∧
    (8 * 21 * 8 = 3 * 64 * 7 ∧ 8 - 7 = 1) ∧
    (5 * 32 + 23 = 183 ∧ 357 * 128 < 183 * 256) ∧
    (21 + 2 = 23 ∧ 357 * 16 < 23 * 256) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩⟩

/-- Exact Lemma 2.1 + Lemma 2.2 Pencil Lower Bounds (Subcase X2 Closure):
    1. O_4 freeze (`Gr(4,6)` has 651 - 35 = 616 nonzero restrictions):
       `(108 + 616) / 512 = 724 / 512 = 181 / 128 > 357 / 256`.
    2. O_3 non-O_1 jump (`Gr(4,6)` has 651 - 49 = 602 nonzero restrictions):
       `8 * (688 + 512 + 512) + 128 * 602 = 90752 = 709 * 128`,
       and any `w >= 5/4` adds `>= 8/512`, giving `717/512 > 714/512 = 357/256`.
    3. D_4 freeze at `d = 5` (`Gr(5,8)` has 97155 - 12075 = 85080 nonzero restrictions):
       `16 * (90752 + 65536 + 65536) + 512 * 85080 = 23003 * 2048`,
       so `w >= 23003 / 16384 > 357 / 256`! -/
theorem subcase_x2_pencil_bounds_exact :
    (651 - 35 = 616 ∧ 108 + 616 = 724 ∧ 724 * 128 = 181 * 512 ∧ 357 * 128 < 181 * 256) ∧
    (651 - 49 = 602 ∧ 8 * (688 + 512 + 512) + 128 * 602 = 90752 ∧
     90752 = 709 * 128 ∧ 357 * 2 < 709 + 8) ∧
    (2 * (15 * 4096) - 15 * 15 * 168 = 85080 ∧
     97155 - 85080 = 12075 ∧
     16 * (90752 + 65536 + 65536) + 512 * 85080 = 23003 * 2048 ∧
     357 * 16384 < 23003 * 256) :=
  ⟨⟨rfl, rfl, rfl, by decide⟩,
   ⟨rfl, rfl, rfl, by decide⟩,
   ⟨rfl, rfl, rfl, by decide⟩⟩

/-- Exact total order of the four binary weights in `(4/3, 357/256]` and all key post-ceiling
    obstruction weights (cleared of denominators via `decide`):
    `4/3 < 43/32 < 11/8 < 709/512 < 357/256 < 23003/16384 < 45/32 < 181/128 < 5797/4096 < 183/128 < 23/16 < 741/512 < 753/512 < 3033/2048 < 191/128 < 97/64`. -/
theorem binary_window_strict_chain :
    4 * 32 < 43 * 3 ∧
    43 * 8 < 11 * 32 ∧
    11 * 512 < 709 * 8 ∧
    709 * 256 < 357 * 512 ∧
    357 * 16384 < 23003 * 256 ∧
    23003 * 32 < 45 * 16384 ∧
    45 * 128 < 181 * 32 ∧
    181 * 4096 < 5797 * 128 ∧
    5797 * 128 < 183 * 4096 ∧
    183 * 16 < 23 * 128 ∧
    23 * 512 < 741 * 16 ∧
    741 < 753 ∧
    753 * 2048 < 3033 * 512 ∧
    3033 * 128 < 191 * 2048 ∧
    191 * 64 < 97 * 128 := by
  decide

/-- Exact Theorem 5.1 Binary Disjoint-Sum values (`w1 + w2 - 2 * beta_d(2) * w1 * w2`):
    * `d = 3, (1, 1) -> 43/32`
    * `d = 3, (5/4, 1) -> 183/128`
    * `d = 4, (1, 1) -> 709/512`
    * `d = 4, (5/4, 1) -> 3033/2048`
    * `d = 4, (21/16, 1) -> 12329/8192`
    * `d = 4, (43/32, 1) -> 24855/16384`
    * `d = 4, (11/8, 1) -> 6263/4096`
    * `d = 5, (1, 1) -> 23003/16384`. -/
theorem binary_disjoint_sum_table_exact :
    (2 * 64 - 2 * 21 = 43 * 2) ∧
    (9 * 64 - 2 * 21 * 5 = 183 * 2) ∧
    (2 * 1024 - 2 * 315 = 709 * 2) ∧
    (9 * 1024 - 2 * 315 * 5 = 3033 * 2) ∧
    (37 * 1024 - 2 * 315 * 21 = 12329 * 2) ∧
    (75 * 1024 - 2 * 315 * 43 = 24855 * 2) ∧
    (19 * 1024 - 2 * 315 * 11 = 6263 * 2) ∧
    (2 * 32768 - 2 * 9765 = 23003 * 2) := by
  decide

#print axioms f3_mod9_carry_identity
#print axioms f3_bent_l1_exact
#print axioms oddp_capture_gap_identity
#print axioms oddp_capture_gap_strict
#print axioms pow5_ge_243
#print axioms oddp_L0_11_universal
#print axioms beta_binary_values
#print axioms binary_t3_shift_gains_exact
#print axioms subcase_x2_pencil_bounds_exact
#print axioms binary_window_strict_chain
#print axioms binary_disjoint_sum_table_exact

end G8OddPAndBinaryInitOnly
