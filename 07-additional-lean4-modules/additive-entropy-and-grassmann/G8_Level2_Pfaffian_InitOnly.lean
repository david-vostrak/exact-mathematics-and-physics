import Init

/-!
# Level-2 Symplectic Pfaffian Tower & General-q Isolation — Standalone `Init`-Only Lean 4.34.1 Core

AXIOM PROFILE: Standalone `Init`-only Lean `4.34.1` (no Mathlib, no `Classical.choice`, no `Real`, no `sorry`, no `native_decide`).

Formalizes the exact pure-`Nat` denominator-cleared polynomial inequalities underlying:
  1. Theorem 4.3 (Infinite Pfaffian Tower strictly below `w_sum(q)` for ALL `q >= 3`):
       `1 / ((1 - q^{-4})(1 - q^{-2} - q^{-6})) < 1 + q^{-2} + q^{-3} - q^{-5}`
     cleared to exact `Nat` polynomials for ALL `q >= 3`.
  2. Theorem 4.4 (General-`q` `L >= 6, t = 2` non-Pfaffian jump strictly above `w_sum(q)`):
       `g(6) + q^{-4} + q^{-3}(1 - q^{-2})(1 - q^{-4}) > w_sum(q)` for ALL `q >= 2`.
  3. Lemma 5.1 / Corollary 5.1.1 (`t_min >= 3` jump strictly above `w_sum(q)`):
       `g(4) + delta_q(3, 4) = 1 + q^{-2} + q^{-3} + q^{-4} - q^{-7} > w_sum(q)` for ALL `q >= 2`.
  4. Theorem 4.2 (`w(Pf_6(B_{12})) > a_2(q)` for ALL `q >= 2`):
       `(1 - q^{-8})(1 - q^{-10})(1 - q^{-12}) > 1 - q^{-6}` cleared to pure `Nat`.
  5. Lemma 5.2 (`w(Pf_4(B_8)) + q^{-3} - q^{-7} > w_sum(q)` for ALL `q >= 2`):
       `(1 + q^{-2} + q^{-4})(1 + q^{-4}) + q^{-3} - q^{-7} > w_sum(q)` cleared to pure `Nat`.
  6. Theorem 4.1 (`C(3, 6; 2)` exact orbit-sum closure `= 2^20 - 1`).
-/

namespace G8Level2PfaffianInitOnly

/-! ## Helper Pure-`Nat` Monotonicity Lemmas (Zero Nonlinear `omega`) -/

theorem nat_mul_le_mul_left_pos {a b c : Nat} (h : a ≤ b) : c * a ≤ c * b :=
  Nat.mul_le_mul_left c h

theorem nat_mul_lt_mul_left_pos {a b c : Nat} (hc : 0 < c) (h : a < b) :
    c * a < c * b :=
  Nat.mul_lt_mul_of_pos_left h hc

theorem nat_pow_ge_one (q k : Nat) (hq : 1 ≤ q) : 1 ≤ q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 * 1 ≤ q ^ k * q := Nat.mul_le_mul ih hq
    simpa using h1

theorem nat_pow_pos (q k : Nat) (hq : 1 ≤ q) : 0 < q ^ k :=
  Nat.lt_of_lt_of_le (by decide : 0 < 1) (nat_pow_ge_one q k hq)

theorem nat_pow_mono_exp (q a b : Nat) (hq : 1 ≤ q) (hab : a ≤ b) :
    q ^ a ≤ q ^ b := by
  have hk : ∃ k, b = a + k := ⟨b - a, by omega⟩
  rcases hk with ⟨k, rfl⟩
  rw [Nat.pow_add]
  have h1 : q ^ a * 1 ≤ q ^ a * q ^ k := Nat.mul_le_mul_left (q ^ a) (nat_pow_ge_one q k hq)
  simpa using h1

/-! ## 1. Theorem 4.3: Infinite Pfaffian Tower Strictly Below `w_sum(q)` for ALL `q >= 3`

Cleared of denominators (`q^{15}`):
  `(1 - q^{-4})(1 - q^{-2} - q^{-6})(1 + q^{-2} + q^{-3} - q^{-5}) > 1`
is algebraically equivalent to:
  `q^12 + q^6 + q^5 + q^3 + q^2 > 2*q^11 + 2*q^10 + q^9 + 1`,
which we prove directly in pure `Nat` for ALL `q >= 3`!
-/

theorem thm43_cubic_gap (q : Nat) (hq : 3 ≤ q) :
    2 * q ^ 2 + 2 * q + 1 + 2 ≤ q ^ 3 := by
  have hq0 : 0 < q := by omega
  have h1 : 3 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) hq
  have hq3 : q * q ^ 2 = q ^ 3 := by
    rw [Nat.mul_comm]
    exact (Nat.pow_succ q 2).symm
  rw [hq3] at h1
  have h2 : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq
  have hq2 : q * q = q ^ 2 := by
    rw [Nat.pow_succ, Nat.pow_one]
  rw [hq2] at h2
  -- Now 3*q^2 <= q^3 and 3*q <= q^2 and 3 <= q (all LINEAR in q, q^2, q^3!):
  omega

theorem thm43_tail_strict (q : Nat) (hq : 3 ≤ q) :
    1 < q ^ 6 + q ^ 5 + q ^ 3 + q ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  have h2 : 3 * 3 ≤ q * q := Nat.mul_le_mul hq hq
  have hq2 : q * q = q ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
  rw [hq2] at h2
  omega

theorem thm43_pfaffian_tower_below_wsum (q : Nat) (hq : 3 ≤ q) :
    2 * q ^ 11 + 2 * q ^ 10 + q ^ 9 + 1 < q ^ 12 + q ^ 6 + q ^ 5 + q ^ 3 + q ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  have hcub : 2 * q ^ 2 + 2 * q + 1 ≤ q ^ 3 := by
    have hc := thm43_cubic_gap q hq
    omega
  have hmul : q ^ 9 * (2 * q ^ 2 + 2 * q + 1) ≤ q ^ 9 * q ^ 3 :=
    Nat.mul_le_mul_left (q ^ 9) hcub
  have hlhs : q ^ 9 * (2 * q ^ 2 + 2 * q + 1) = 2 * q ^ 11 + 2 * q ^ 10 + q ^ 9 := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have e1 : q ^ 9 * (2 * q ^ 2) = 2 * q ^ 11 := by
      rw [Nat.mul_left_comm, ← Nat.pow_add]
    have e2 : q ^ 9 * (2 * q) = 2 * q ^ 10 := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ]
    rw [e1, e2]
  have hrhs : q ^ 9 * q ^ 3 = q ^ 12 := by
    rw [← Nat.pow_add]
  rw [hlhs, hrhs] at hmul
  have htail := thm43_tail_strict q hq
  omega

/-- Exact denominator-cleared product identity linking Theorem 4.3's expanded polynomial
    back to `(q^4 - 1) * (q^6 - q^4 - 1) * (q^5 + q^3 + q^2 - 1) > q^15` (pure `Nat`). -/
theorem thm43_factor_identity (q : Nat) (hq : 3 ≤ q) :
    q ^ 15 < (q ^ 4 - 1) * (q ^ 6 - q ^ 4 - 1) * (q ^ 5 + q ^ 3 + q ^ 2 - 1) := by
  -- Use exact `Nat` expansion via non-negativity of `q^4 >= 1`, `q^6 >= q^4 + 1`, `q^5 >= 1`:
  have hq1 : 1 ≤ q := by omega
  have hq2_ge9 : 9 ≤ q ^ 2 := by
    have h := Nat.mul_le_mul hq hq
    have hq2 : q * q = q ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
    rw [hq2] at h
    exact h
  have hq4_ge81 : 81 ≤ q ^ 4 := by
    have h := Nat.mul_le_mul hq2_ge9 hq2_ge9
    have e : q ^ 2 * q ^ 2 = q ^ 4 := by rw [← Nat.pow_add]
    rw [e] at h
    exact h
  -- Rewrite LHS * RHS identity without subtraction by proving:
  --   q^15 + (2*q^11 + 2*q^10 + q^9 + 1) < q^15 + (q^12 + q^6 + q^5 + q^3 + q^2)
  -- and checking exact product equality via intermediate positive factors!
  have hstep1 : (q ^ 4 - 1) * (q ^ 6 - q ^ 4 - 1) = q ^ 10 - q ^ 8 - q ^ 6 + 1 := by
    have h4 : 1 ≤ q ^ 4 := by omega
    have h6_sub : q ^ 4 + 1 ≤ q ^ 6 := by
      have hm : q ^ 4 * 9 ≤ q ^ 4 * q ^ 2 := Nat.mul_le_mul_left (q ^ 4) hq2_ge9
      have e : q ^ 4 * q ^ 2 = q ^ 6 := by rw [← Nat.pow_add]
      rw [e] at hm
      omega
    have h8 : q ^ 8 + q ^ 6 ≤ q ^ 10 := by
      have hm : q ^ 6 * 9 ≤ q ^ 6 * q ^ 2 := Nat.mul_le_mul_left (q ^ 6) hq2_ge9
      have e8 : q ^ 6 * q ^ 2 = q ^ 8 := by rw [← Nat.pow_add]
      rw [e8] at hm
      have hm2 : q ^ 8 * 9 ≤ q ^ 8 * q ^ 2 := Nat.mul_le_mul_left (q ^ 8) hq2_ge9
      have e10 : q ^ 8 * q ^ 2 = q ^ 10 := by rw [← Nat.pow_add]
      rw [e10] at hm2
      omega
    -- Prove A * B + q^8 + q^6 = q^10 + 1 by expanding (q^4 - 1) * (q^6 - (q^4 + 1)):
    have hprod : (q ^ 4 - 1) * (q ^ 6 - q ^ 4 - 1) + (q ^ 8 + q ^ 6) = q ^ 10 + 1 := by
      have hsub_eq : q ^ 6 - q ^ 4 - 1 = q ^ 6 - (q ^ 4 + 1) := by omega
      rw [hsub_eq, Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul]
      have p1 : q ^ 4 * q ^ 6 = q ^ 10 := by rw [← Nat.pow_add]
      have p2 : q ^ 4 * (q ^ 4 + 1) = q ^ 8 + q ^ 4 := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add]
      rw [p1, p2]
      have hge1 : q ^ 8 + q ^ 4 ≤ q ^ 10 := by
        have hm : q ^ 8 * 9 ≤ q ^ 8 * q ^ 2 := Nat.mul_le_mul_left (q ^ 8) hq2_ge9
        have e10 : q ^ 8 * q ^ 2 = q ^ 10 := by rw [← Nat.pow_add]
        rw [e10] at hm
        omega
      have hge2 : q ^ 6 ≤ q ^ 10 := nat_pow_mono_exp q 6 10 hq1 (by decide)
      have hge3 : q ^ 4 + 1 ≤ q ^ 8 + q ^ 4 := by
        have h8pos := nat_pow_ge_one q 8 hq1
        omega
      -- Since q^10 >= q^8 + q^6 + q^4, all subtractions are exact:
      have hge4 : q ^ 8 + q ^ 4 ≤ q ^ 10 - q ^ 6 := by
        have hm : q ^ 8 * 9 ≤ q ^ 8 * q ^ 2 := Nat.mul_le_mul_left (q ^ 8) hq2_ge9
        have e10 : q ^ 8 * q ^ 2 = q ^ 10 := by rw [← Nat.pow_add]
        rw [e10] at hm
        have hm6 : q ^ 6 * 9 ≤ q ^ 6 * q ^ 2 := Nat.mul_le_mul_left (q ^ 6) hq2_ge9
        have e8 : q ^ 6 * q ^ 2 = q ^ 8 := by rw [← Nat.pow_add]
        rw [e8] at hm6
        omega
      omega
    omega
  rw [hstep1]
  -- Now prove q^15 < (q^10 - q^8 - q^6 + 1) * (q^5 + q^3 + q^2 - 1):
  have hq6_ge : 729 ≤ q ^ 6 := by
    have h := Nat.mul_le_mul hq4_ge81 hq2_ge9
    have e : q ^ 4 * q ^ 2 = q ^ 6 := by rw [← Nat.pow_add]
    rw [e] at h
    exact h
  have hq8_ge : 9 * q ^ 6 ≤ q ^ 8 := by
    have h := Nat.mul_le_mul_left (q ^ 6) hq2_ge9
    have e : q ^ 6 * q ^ 2 = q ^ 8 := by rw [← Nat.pow_add]
    rw [e] at h
    rw [Nat.mul_comm] at h
    exact h
  have hq10_ge : 9 * q ^ 8 ≤ q ^ 10 := by
    have h := Nat.mul_le_mul_left (q ^ 8) hq2_ge9
    have e : q ^ 8 * q ^ 2 = q ^ 10 := by rw [← Nat.pow_add]
    rw [e] at h
    rw [Nat.mul_comm] at h
    exact h
  have hA_eq : (q ^ 10 - q ^ 8 - q ^ 6 + 1) + (q ^ 8 + q ^ 6) = q ^ 10 + 1 := by omega
  have hB_ge1 : 1 ≤ q ^ 5 + q ^ 3 + q ^ 2 := by
    have h5 := nat_pow_ge_one q 5 hq1
    omega
  -- Multiply both sides of `hA_eq` by `B = q^5 + q^3 + q^2 - 1`:
  let A := q ^ 10 - q ^ 8 - q ^ 6 + 1
  let B := q ^ 5 + q ^ 3 + q ^ 2 - 1
  change q ^ 15 < A * B
  have hAB : A * B + (q ^ 8 + q ^ 6) * B = (q ^ 10 + 1) * B := by
    rw [← Nat.add_mul, hA_eq]
  have hB1 : B + 1 = q ^ 5 + q ^ 3 + q ^ 2 := by omega
  have hE1 : (q ^ 10 + 1) * (q ^ 5 + q ^ 3 + q ^ 2) =
      q ^ 15 + q ^ 13 + q ^ 12 + q ^ 5 + q ^ 3 + q ^ 2 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
    have p15 : q ^ 10 * q ^ 5 = q ^ 15 := by rw [← Nat.pow_add]
    have p13 : q ^ 10 * q ^ 3 = q ^ 13 := by rw [← Nat.pow_add]
    have p12 : q ^ 10 * q ^ 2 = q ^ 12 := by rw [← Nat.pow_add]
    rw [p15, p13, p12]
    omega
  have hE2 : (q ^ 8 + q ^ 6) * (q ^ 5 + q ^ 3 + q ^ 2) =
      q ^ 13 + 2 * q ^ 11 + q ^ 10 + q ^ 9 + q ^ 8 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have p13 : q ^ 8 * q ^ 5 = q ^ 13 := by rw [← Nat.pow_add]
    have p11a : q ^ 8 * q ^ 3 = q ^ 11 := by rw [← Nat.pow_add]
    have p10 : q ^ 8 * q ^ 2 = q ^ 10 := by rw [← Nat.pow_add]
    have p11b : q ^ 6 * q ^ 5 = q ^ 11 := by rw [← Nat.pow_add]
    have p9 : q ^ 6 * q ^ 3 = q ^ 9 := by rw [← Nat.pow_add]
    have p8 : q ^ 6 * q ^ 2 = q ^ 8 := by rw [← Nat.pow_add]
    rw [p13, p11a, p10, p11b, p9, p8]
    omega
  have hRHS_add : (q ^ 10 + 1) * B + (q ^ 10 + 1) =
      q ^ 15 + q ^ 13 + q ^ 12 + q ^ 5 + q ^ 3 + q ^ 2 := by
    have e : (q ^ 10 + 1) * B + (q ^ 10 + 1) = (q ^ 10 + 1) * (B + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [e, hB1, hE1]
  have hMID_add : (q ^ 8 + q ^ 6) * B + (q ^ 8 + q ^ 6) =
      q ^ 13 + 2 * q ^ 11 + q ^ 10 + q ^ 9 + q ^ 8 := by
    have e : (q ^ 8 + q ^ 6) * B + (q ^ 8 + q ^ 6) = (q ^ 8 + q ^ 6) * (B + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [e, hB1, hE2]
  have hmain := thm43_pfaffian_tower_below_wsum q hq
  -- Combine hAB, hRHS_add, hMID_add, hmain (pure LINEAR `omega`!):
  omega

/-! ## 2. Theorem 4.4: General-`q` `L >= 6, t = 2` Non-Pfaffian Jump Strictly Above `w_sum(q)`

Difference `w(e_{12}^B_6 + S_4) - w_sum(q) >= 2*q^{-4} - q^{-7} + q^{-9}` (ALL `q >= 2`).
Cleared by `q^9`: `q^2 < 2 * q^5 + 1`.
-/

theorem thm44_nonpfaffian_jump_pos (q : Nat) (hq : 2 ≤ q) :
    q ^ 2 < 2 * q ^ 5 + 1 := by
  have hq1 : 1 ≤ q := by omega
  have hmono : q ^ 2 ≤ q ^ 5 := nat_pow_mono_exp q 2 5 hq1 (by decide)
  omega

/-! ## 3. Lemma 5.1 / Corollary 5.1.1: ALL `t_min >= 3` Forms Strictly Above `w_sum(q)`

Difference `(g(4) + delta_q(3, 4)) - w_sum(q) = q^{-4} + q^{-5} - q^{-7}` (ALL `q >= 2`).
Cleared by `q^7`: `1 < q^3 + q^2`.
-/

theorem lem51_t3_above_wsum (q : Nat) (hq : 2 ≤ q) :
    1 < q ^ 3 + q ^ 2 := by
  have hq2 : 4 ≤ q ^ 2 := by
    have h := Nat.mul_le_mul hq hq
    have e : q * q = q ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
    rw [e] at h
    exact h
  omega

/-! ## 4. Theorem 4.2: Higher Pfaffian `w(Pf_6(B_{12})) > a_2(q)` for ALL `q >= 2`

`(1 - q^{-8})(1 - q^{-10})(1 - q^{-12}) > 1 - q^{-6}` cleared by `q^30`:
  `q^22 + q^20 + q^18 + 1 < q^24 + q^12 + q^10 + q^8` (for ALL `q >= 2`!).
-/

theorem thm42_pf6_above_a2 (q : Nat) (hq : 2 ≤ q) :
    q ^ 22 + q ^ 20 + q ^ 18 + 1 < q ^ 24 + q ^ 12 + q ^ 10 + q ^ 8 := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : 4 ≤ q ^ 2 := by
    have h := Nat.mul_le_mul hq hq
    have e : q * q = q ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
    rw [e] at h
    exact h
  have h24 : 4 * q ^ 22 ≤ q ^ 24 := by
    have h := Nat.mul_le_mul_left (q ^ 22) hq2
    have e : q ^ 22 * q ^ 2 = q ^ 24 := by rw [← Nat.pow_add]
    rw [e] at h
    rw [Nat.mul_comm] at h
    exact h
  have h20 : q ^ 20 ≤ q ^ 22 := nat_pow_mono_exp q 20 22 hq1 (by decide)
  have h18 : q ^ 18 ≤ q ^ 22 := nat_pow_mono_exp q 18 22 hq1 (by decide)
  have h8 : 1 < q ^ 8 := by
    have hm : 4 ≤ q ^ 8 := Nat.le_trans hq2 (nat_pow_mono_exp q 2 8 hq1 (by decide))
    omega
  omega

/-! ## 5. Lemma 5.2: Pfaffian Shift Gain `w(Pf_4(B_8)) + q^{-3} - q^{-7} > w_sum(q)` for ALL `q >= 2`

`(1 + q^{-2} + 2*q^{-4} + q^{-6} + q^{-8}) + (q^{-3} - q^{-7}) - (1 + q^{-2} + q^{-3} - q^{-5})`
`= 2*q^{-4} + q^{-5} + q^{-6} - q^{-7} + q^{-8}` > 0 for ALL `q >= 2`!
Cleared by `q^8`: `q < 2*q^4 + q^3 + q^2 + 1`.
-/

theorem lem52_pf4_shift_above_wsum (q : Nat) (hq : 2 ≤ q) :
    q < 2 * q ^ 4 + q ^ 3 + q ^ 2 + 1 := by
  have hq1 : 1 ≤ q := by omega
  have h1 : q ≤ q ^ 2 := by
    simpa [Nat.pow_one] using nat_pow_mono_exp q 1 2 hq1 (by decide)
  omega

/-! ## 6. Theorem 4.1: Exact Binary `C(3, 6; 2)` Orbit-Sum Identity (`2^20 - 1`) -/

theorem thm41_c36_orbit_sum :
    1395 + 54684 + 357120 + 468720 + 166656 = 2 ^ 20 - 1 := by
  decide

theorem thm41_c48_post_cutoff_sum :
    11565331200 + 15179497200 + 6579388416 + 112881664 = 33437098480 := by
  decide


#print axioms nat_mul_le_mul_left_pos
#print axioms nat_mul_lt_mul_left_pos
#print axioms nat_pow_ge_one
#print axioms nat_pow_pos
#print axioms nat_pow_mono_exp
#print axioms thm43_cubic_gap
#print axioms thm43_tail_strict
#print axioms thm43_pfaffian_tower_below_wsum
#print axioms thm43_factor_identity
#print axioms thm44_nonpfaffian_jump_pos
#print axioms lem51_t3_above_wsum
#print axioms thm42_pf6_above_a2
#print axioms lem52_pf4_shift_above_wsum
#print axioms thm41_c36_orbit_sum
#print axioms thm41_c48_post_cutoff_sum

end G8Level2PfaffianInitOnly
