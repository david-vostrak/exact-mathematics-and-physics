/-
  G8_Core_InitOnly.lean
  SPDX-License-Identifier: Apache-2.0

  Standalone Init-only Lean 4.34.1 formalization (no Mathlib, no Classical.choice,
  no Real, no sorry, no native_decide) covering:
    1. Exact Nat arithmetic constants and tightened rank/codimension bounds for quartic U^4 thresholds.
    2. Pure-Nat multiplicative pigeonhole and power-cancellation lemmas for the log-free
       proof of the collision threshold bound (pairs with Paper 05 `w10_entropy_bridge` integer AM-GM).
    3. Complete cleared-denominator Nat polynomial inequalities for Theorem 3.1 (General-q Exact First
       Normalized Grassmann Weight Above 1/(1-q^{-2}), including the sharp phase split q = 2 vs q >= 3).

  Pinned toolchain: leanprover/lean4:v4.34.1 (Init-only).
-/

namespace G8CoreInitOnly

/-! ## Section 1: Exact Arithmetic & Tightened Threshold Bounds -/

/-- At rho = 1/3, 2^-10 + (1/3)/4 + (1/6)/16 + 1/128 = 105/1024 < 1/8. -/
theorem threshold_L54_rho_one_third : 105 * 8 < 1 * 1024 := by
  decide

/-- Elementary power comparison: 2^9 = 512 < 729 = 3^6. -/
theorem threshold_L79_pow_bound : 2 ^ 9 < 3 ^ 6 := by
  decide

/-- (27/16)^8 > 16 = 2^4, cleared of denominators in Nat. -/
theorem threshold_L79_amgm_step : 16 * 16 ^ 8 < 27 ^ 8 := by
  decide

/-- Exact codimension sum 19d + 16 + 32(d + 5) = 51d + 176. -/
theorem threshold_codim_orig (d : Nat) :
    (9 * d + 6) + 2 * (d + 1) + 8 * (d + 1) + 32 * (d + 5) = 51 * d + 176 := by
  omega

/-- Phase 2 Repair 2.1(3): tightened codimension sum using L_h <= 2d gives 51d + 168. -/
theorem threshold_codim_tight (d : Nat) :
    9 * d + 2 * d + 8 * (d + 1) + 32 * (d + 5) = 51 * d + 168 := by
  omega

/-- Auxiliary: 1 < 2^(d + 1) for all d : Nat. -/
theorem one_lt_two_pow_succ (d : Nat) : 1 < 2 ^ (d + 1) := by
  induction d with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Phase 2 Repair 2.1(3): 2^-(2d+2) + 2^-(d+1) < 2^-d (cleared by 2^(2d+2): 1 + 2^(d+1) < 2^(d+2)). -/
theorem threshold_L_h_tight_gap (d : Nat) :
    1 + 2 ^ (d + 1) < 2 ^ (d + 2) := by
  have h1 : 1 < 2 ^ (d + 1) := one_lt_two_pow_succ d
  have h2 : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
  omega

/-- For N >= 16, 35/(8N) - 7/(2N^2) > 4/N (cleared by 8N^2). -/
theorem threshold_sharpness_excess (N : Nat) (hN : 16 ≤ N) :
    4 * (8 * N) + 28 < 35 * N := by
  omega

/-! ## Section 2: Pure-Nat Multiplicative Pigeonhole & Power Cancellation -/

/-- List product of Nat values. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Strict monotonicity of Nat multiplication in both arguments (when factors are positive). -/
theorem mul_lt_mul_of_lt_of_lt {a b c d : Nat} (h1 : a < b) (h2 : c < d) :
    a * c < b * d := by
  have hle : a * c ≤ a * d := Nat.mul_le_mul_left a (Nat.le_of_lt h2)
  have hlt : a * d < b * d := Nat.mul_lt_mul_of_pos_right h1 (Nat.lt_of_le_of_lt (Nat.zero_le c) h2)
  exact Nat.lt_of_le_of_lt hle hlt

/-- If every pair (a, b) in a nonempty list satisfies b < a, then prod b < prod a. -/
theorem listProd_lt_of_all_gt :
    ∀ (ps : List (Nat × Nat)),
      ps ≠ [] →
      (∀ p ∈ ps, p.2 < p.1) →
      listProd (ps.map Prod.snd) < listProd (ps.map Prod.fst)
  | [], hne, _ => absurd rfl hne
  | [(a, b)], _, hall => by
    simp [listProd]
    exact hall (a, b) (List.Mem.head [])
  | (a, b) :: p :: rest, _, hall => by
    have hhead : b < a := hall (a, b) (List.Mem.head _)
    have htail : listProd ((p :: rest).map Prod.snd) < listProd ((p :: rest).map Prod.fst) :=
      listProd_lt_of_all_gt (p :: rest) (by simp) (fun q hq => hall q (List.Mem.tail _ hq))
    simp only [List.map_cons, listProd]
    exact mul_lt_mul_of_lt_of_lt hhead htail

/-- Pure-Nat multiplicative pigeonhole (choice-free!):
    if prod a_i <= prod b_i on a nonempty list, then some pair satisfies a_i <= b_i. -/
theorem exists_le_of_listProd_le :
    ∀ (ps : List (Nat × Nat)),
      ps ≠ [] →
      listProd (ps.map Prod.fst) ≤ listProd (ps.map Prod.snd) →
      ∃ p ∈ ps, p.1 ≤ p.2
  | [], hne, _ => absurd rfl hne
  | (a, b) :: rest, _, hprod => by
    by_cases hab : a ≤ b
    · exact ⟨(a, b), List.Mem.head _, hab⟩
    · have hba : b < a := Nat.lt_of_not_ge hab
      cases rest with
      | nil =>
        simp [listProd] at hprod
        exact absurd hprod (Nat.not_le_of_gt hba)
      | cons p tail =>
        have htail_le : listProd ((p :: tail).map Prod.fst) ≤ listProd ((p :: tail).map Prod.snd) := by
          by_cases htl : listProd ((p :: tail).map Prod.fst) ≤ listProd ((p :: tail).map Prod.snd)
          · exact htl
          · have hlt : listProd ((p :: tail).map Prod.snd) < listProd ((p :: tail).map Prod.fst) :=
              Nat.lt_of_not_ge htl
            have hbig : b * listProd ((p :: tail).map Prod.snd) <
                        a * listProd ((p :: tail).map Prod.fst) :=
              mul_lt_mul_of_lt_of_lt hba hlt
            simp only [List.map_cons, listProd] at hprod
            exact absurd hprod (Nat.not_le_of_gt hbig)
        have ⟨q, hqmem, hqle⟩ := exists_le_of_listProd_le (p :: tail) (by simp) htail_le
        exact ⟨q, List.Mem.tail _ hqmem, hqle⟩

/-- Monotonicity cancellation of positive Nat powers: a^k <= b^k with k >= 1 implies a <= b. -/
theorem nat_le_of_pow_le {a b k : Nat} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b < a := Nat.lt_of_not_ge hab
    have hpow : b ^ k < a ^ k := Nat.pow_lt_pow_left hba (Nat.ne_of_gt hk)
    exact absurd h (Nat.not_le_of_gt hpow)

/-! ## Section 3: Exact General-q Inequalities for Theorem 3.1 (First Weight Above 1/(1-q^-2)) -/

/-- Exact binary phase split: w_sum(2) = 43/32 = 344/256 < 357/256 = w_Pf(2). -/
theorem thm31_binary_sum_lt_pf : 43 * 8 < 357 := by
  decide

/-- Exact binary quartic cutoff & next value: 2839/16384 < 23/128. -/
theorem grassmann_quartic_next_lt_cutoff : 2839 * 128 < 23 * 16384 := by
  decide

/-- Auxiliary Nat inequality: for all q >= 2, q^4 + 1 < q^6. -/
theorem q4_add_one_lt_q6 (q : Nat) (hq : 2 ≤ q) : q ^ 4 + 1 < q ^ 6 := by
  have hq2 : 4 ≤ q ^ 2 := by
    have hmul : 2 * 2 ≤ q * q := Nat.mul_le_mul hq hq
    have he : q ^ 2 = q * q := by rw [Nat.pow_succ, Nat.pow_one]
    omega
  have hq4_pos : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
  have hmul : 4 * q ^ 4 ≤ q ^ 2 * q ^ 4 := Nat.mul_le_mul_right (q ^ 4) hq2
  have hexp : q ^ 2 * q ^ 4 = q ^ 6 := by
    rw [← Nat.pow_add]
  omega

/-- Theorem 3.1 (Cutoff < w_Pf(q) for all q >= 2), cleared by q^8 (q^2 - 1):
    q^10 + (q^8 + q^6 + 2q^4 + q^2 + 1) < q^2 * (q^8 + q^6 + 2q^4 + q^2 + 1). -/
theorem thm31_cutoff_lt_w_pf (q : Nat) (hq : 2 ≤ q) :
    q ^ 10 + (q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1)
      < q ^ 2 * (q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1) := by
  have hcore : q ^ 4 + 1 < q ^ 6 := q4_add_one_lt_q6 q hq
  have h10 : q ^ 2 * q ^ 8 = q ^ 10 := by rw [← Nat.pow_add]
  have h8 : q ^ 2 * q ^ 6 = q ^ 8 := by rw [← Nat.pow_add]
  have h6 : q ^ 2 * q ^ 4 = q ^ 6 := by rw [← Nat.pow_add]
  have h4 : q ^ 2 * q ^ 2 = q ^ 4 := by rw [← Nat.pow_add]
  have hexpand :
      q ^ 2 * (q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1)
        = q ^ 10 + q ^ 8 + 2 * q ^ 6 + q ^ 4 + q ^ 2 := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [h10, h8, h4]
    have h26 : q ^ 2 * (2 * q ^ 4) = 2 * q ^ 6 := by
      rw [Nat.mul_left_comm, h6]
    rw [h26]
  rw [hexpand]
  omega

/-- Theorem 3.1 (Cutoff < w_sum(q) for all q >= 2), cleared by q^5 (q^2 - 1):
    q^3 + 2 * q^2 < q^4 + 1. -/
theorem thm31_cutoff_lt_w_sum (q : Nat) (hq : 2 ≤ q) :
    q ^ 3 + 2 * q ^ 2 < q ^ 4 + 1 := by
  by_cases h2 : q = 2
  · subst h2; decide
  · have hq3 : 3 ≤ q := by omega
    have hmul : 3 * q ^ 3 ≤ q * q ^ 3 := Nat.mul_le_mul_right (q ^ 3) hq3
    have hq4 : q * q ^ 3 = q ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    have hq3_ge : 3 * q ^ 2 ≤ q ^ 3 := by
      have hm : 3 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) hq3
      have he : q * q ^ 2 = q ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
      omega
    omega

/-- Theorem 3.1 (Sharp phase split for ALL q >= 3): w_Pf(q) < w_sum(q),
    cleared by q^8 and adding q^3 to avoid Nat subtraction:
    (q^8 + q^6 + 2q^4 + q^2 + 1) + q^3 < q^8 + q^6 + q^5. -/
theorem thm31_w_pf_lt_w_sum_of_three_le (q : Nat) (hq : 3 ≤ q) :
    (q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1) + q ^ 3 < q ^ 8 + q ^ 6 + q ^ 5 := by
  have h5 : 3 * q ^ 4 ≤ q ^ 5 := by
    have hm := Nat.mul_le_mul_right (q ^ 4) hq
    have he : q * q ^ 4 = q ^ 5 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    omega
  have h4 : 3 * q ^ 3 ≤ q ^ 4 := by
    have hm := Nat.mul_le_mul_right (q ^ 3) hq
    have he : q * q ^ 3 = q ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    omega
  have h3 : 3 * q ^ 2 ≤ q ^ 3 := by
    have hm := Nat.mul_le_mul_right (q ^ 2) hq
    have he : q * q ^ 2 = q ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    omega
  have h2 : 9 ≤ q ^ 2 := by
    have hm := Nat.mul_le_mul hq hq
    have he : q ^ 2 = q * q := by rw [Nat.pow_succ, Nat.pow_one]
    omega
  omega

/-- Theorem 3.1 Branch 3a core inequality (all q >= 2):
    q^2 + q < 2 * q^3 (proves (1-q^-1)(1-q^-2)/(1-q^-3) > 1 - q^-1 - q^-2). -/
theorem thm31_branch3a_core (q : Nat) (hq : 2 ≤ q) :
    q ^ 2 + q < 2 * q ^ 3 := by
  have h3 : 2 * q ^ 2 ≤ q ^ 3 := by
    have hm := Nat.mul_le_mul_right (q ^ 2) hq
    have he : q * q ^ 2 = q ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    omega
  have h2 : 2 * q ≤ q ^ 2 := by
    have hm := Nat.mul_le_mul_right q hq
    have he : q * q = q ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
    omega
  omega

/-- Theorem 3.1 Branch 5b non-proportional gain core (all q >= 2): 1/(q^5(q+1)) < 1/q^5. -/
theorem thm31_branch5b_core (q : Nat) (hq : 2 ≤ q) :
    q ^ 5 < q ^ 5 * (q + 1) := by
  have hpos : 0 < q ^ 5 := Nat.pow_pos (by omega)
  have hlt : 1 < q + 1 := by omega
  simpa [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hlt hpos

#print axioms threshold_L54_rho_one_third
#print axioms exists_le_of_listProd_le
#print axioms nat_le_of_pow_le
#print axioms thm31_cutoff_lt_w_pf
#print axioms thm31_w_pf_lt_w_sum_of_three_le


#print axioms threshold_L79_pow_bound
#print axioms threshold_L79_amgm_step
#print axioms threshold_codim_orig
#print axioms threshold_codim_tight
#print axioms one_lt_two_pow_succ
#print axioms threshold_L_h_tight_gap
#print axioms threshold_sharpness_excess
#print axioms mul_lt_mul_of_lt_of_lt
#print axioms listProd_lt_of_all_gt
#print axioms thm31_binary_sum_lt_pf
#print axioms grassmann_quartic_next_lt_cutoff
#print axioms q4_add_one_lt_q6
#print axioms thm31_cutoff_lt_w_sum
#print axioms thm31_branch3a_core
#print axioms thm31_branch5b_core

end G8CoreInitOnly
