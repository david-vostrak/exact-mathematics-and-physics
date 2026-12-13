import Init

/-!
# Level-3 & Universal All-Levels Pfaffian Rigidity — Standalone `Init`-Only Lean 4.34.1 Core

AXIOM PROFILE: Standalone `Init`-only Lean `4.34.1` (no Mathlib, no `Classical.choice`, no `Real`, no `sorry`, no `native_decide`).

Formalizes the exact pure-`Nat` denominator-cleared polynomial inequalities underlying:
  1. Lemma 7.1 (Closed-form Level-3 Markov shift gain `Delta_q^{(3)} > q^{-3}` for ALL `q >= 2`):
       `q^{10} + q^9 + q^7 + 1 < q^{13} + q^6 + q^4`
     and monotonicity `p_nz(3, 6) > p_nz(3, 4) > p_nz(3, 2)` for ALL `q >= 2`.
  2. Lemma 8.1 (Universal All-`k` Pfaffian shift gain `Delta_q^{(k)} > q^{-3} - 2*q^{-7}`):
       - Monotonicity factor `2*q^{-1} <= 1 + q^{-1} + q^{-2} - q^{-3}` (`2*q^2 + 1 <= q^3 + q^2 + q`) for ALL `q >= 2`
       - Tail bound `q^{-9} + q^{-14}/(1 - q^{-1}) < q^{-7}` cleared to `q^5*(q-1) + 1 < q^7*(q-1)` for ALL `q >= 2`
       - Beats `w_sum(q)` from Level 3+: `(1 + q^{-2} + 2*q^{-4}) + (q^{-3} - 2*q^{-7}) > w_sum(q)` for ALL `q >= 2`.
  3. Theorem 6.1 (Universal disjointness checkpoints `k = 3, 4` and general `q^2 > 2` base):
       - `w(Pf_8(B_{16})) > a_3(q)`: `(1-q^{-10})(1-q^{-12})(1-q^{-14})(1-q^{-16}) > 1 - q^{-8}` via linear lower bound `1 - q^{-10} - q^{-12} - q^{-14} - q^{-16} > 1 - q^{-8}` for ALL `q >= 2`.
-/

namespace G8Level3PfaffianInitOnly

/-! ## Helper Pure-`Nat` Monotonicity Lemmas (Zero Nonlinear `omega`) -/

theorem nat_pow_ge_one (q k : Nat) (hq : 1 ≤ q) : 1 ≤ q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 * 1 ≤ q ^ k * q := Nat.mul_le_mul ih hq
    simpa using h1

theorem nat_pow_mono_exp (q a b : Nat) (hq : 1 ≤ q) (hab : a ≤ b) :
    q ^ a ≤ q ^ b := by
  have hk : ∃ k, b = a + k := ⟨b - a, by omega⟩
  rcases hk with ⟨k, rfl⟩
  rw [Nat.pow_add]
  have h1 : q ^ a * 1 ≤ q ^ a * q ^ k := Nat.mul_le_mul_left (q ^ a) (nat_pow_ge_one q k hq)
  simpa using h1

theorem nat_q2_ge_four (q : Nat) (hq : 2 ≤ q) : 4 ≤ q ^ 2 := by
  have h := Nat.mul_le_mul hq hq
  have e : q * q = q ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
  rw [e] at h
  exact h

theorem nat_q3_ge_eight (q : Nat) (hq : 2 ≤ q) : 8 ≤ q ^ 3 := by
  have h2 := nat_q2_ge_four q hq
  have h := Nat.mul_le_mul h2 hq
  have e : q ^ 2 * q = q ^ 3 := (Nat.pow_succ q 2).symm
  rw [e] at h
  exact h

theorem nat_mul_pow_step (q a : Nat) (hq : 2 ≤ q) :
    2 * q ^ a ≤ q ^ (a + 1) := by
  have h := Nat.mul_le_mul_left (q ^ a) hq
  rw [Nat.mul_comm (q ^ a) 2, ← Nat.pow_succ] at h
  exact h

/-! ## 1. Lemma 7.1: Closed-Form Level-3 Markov Shift Gain `Delta_q^{(3)} > q^{-3}` (ALL `q >= 2`)

Cleared by `q^{18}`:
  `Delta_q^{(3)} - q^{-3} = q^{-5} - q^{-8} - q^{-9} - q^{-11} + q^{-12} + q^{-14} - q^{-18} > 0`
is equivalent to:
  `q^{10} + q^9 + q^7 + 1 < q^{13} + q^6 + q^4`.
-/

theorem lem71_delta3_gt_qinv3 (q : Nat) (hq : 2 ≤ q) :
    q ^ 10 + q ^ 9 + q ^ 7 + 1 < q ^ 13 + q ^ 6 + q ^ 4 := by
  have hq1 : 1 ≤ q := by omega
  have hq3 : 8 ≤ q ^ 3 := nat_q3_ge_eight q hq
  have h13 : 8 * q ^ 10 ≤ q ^ 13 := by
    have h := Nat.mul_le_mul_left (q ^ 10) hq3
    have e : q ^ 10 * q ^ 3 = q ^ 13 := by rw [← Nat.pow_add]
    rw [e, Nat.mul_comm] at h
    exact h
  have h9 : q ^ 9 ≤ q ^ 10 := nat_pow_mono_exp q 9 10 hq1 (by decide)
  have h7 : q ^ 7 ≤ q ^ 10 := nat_pow_mono_exp q 7 10 hq1 (by decide)
  have h4 : 1 < q ^ 4 := by
    have h2 := nat_q2_ge_four q hq
    have hm := nat_pow_mono_exp q 2 4 hq1 (by decide)
    omega
  omega

/-- Monotonicity `p_nz(3, 6) > p_nz(3, 4)` cleared by `q^{14}` for ALL `q >= 2`:
    `q^9 + q^7 + q^4 + q^2 < q^{10} + q^6 + q^5 + q^3 + 1`. -/
theorem lem71_pnz6_gt_pnz4 (q : Nat) (hq : 2 ≤ q) :
    q ^ 9 + q ^ 7 + q ^ 4 + q ^ 2 < q ^ 10 + q ^ 6 + q ^ 5 + q ^ 3 + 1 := by
  have hq1 : 1 ≤ q := by omega
  have h10 : 2 * q ^ 9 ≤ q ^ 10 := nat_mul_pow_step q 9 hq
  have h9_4 : 4 * q ^ 7 ≤ q ^ 9 := by
    have h2 := nat_q2_ge_four q hq
    have h := Nat.mul_le_mul_left (q ^ 7) h2
    have e : q ^ 7 * q ^ 2 = q ^ 9 := by rw [← Nat.pow_add]
    rw [e, Nat.mul_comm] at h
    exact h
  have h4 : q ^ 4 ≤ q ^ 7 := nat_pow_mono_exp q 4 7 hq1 (by decide)
  have h2 : q ^ 2 ≤ q ^ 7 := nat_pow_mono_exp q 2 7 hq1 (by decide)
  omega

/-- Monotonicity `p_nz(3, 4) > p_nz(3, 2)` cleared by `q^{12}` for ALL `q >= 2`:
    `q^9 + q^7 + q^4 + q^2 + q < q^{10} + 2*q^5 + q^3 + 1`. -/
theorem lem71_pnz4_gt_pnz2 (q : Nat) (hq : 2 ≤ q) :
    q ^ 9 + q ^ 7 + q ^ 4 + q ^ 2 + q < q ^ 10 + 2 * q ^ 5 + q ^ 3 + 1 := by
  have hq1 : 1 ≤ q := by omega
  have h10 : 2 * q ^ 9 ≤ q ^ 10 := nat_mul_pow_step q 9 hq
  have h9_4 : 4 * q ^ 7 ≤ q ^ 9 := by
    have h2 := nat_q2_ge_four q hq
    have h := Nat.mul_le_mul_left (q ^ 7) h2
    have e : q ^ 7 * q ^ 2 = q ^ 9 := by rw [← Nat.pow_add]
    rw [e, Nat.mul_comm] at h
    exact h
  have h4 : q ^ 4 ≤ q ^ 7 := nat_pow_mono_exp q 4 7 hq1 (by decide)
  have h2 : q ^ 2 ≤ q ^ 7 := nat_pow_mono_exp q 2 7 hq1 (by decide)
  have h1 : q ≤ q ^ 7 := by
    simpa [Nat.pow_one] using nat_pow_mono_exp q 1 7 hq1 (by decide)
  omega

/-! ## 2. Lemma 8.1: Universal All-`k` Pfaffian Shift Gain `Delta_q^{(k)} > q^{-3} - 2*q^{-7}` -/

/-- Monotonicity factor for `Q_2(k, 2k) <= Q_2(3, 6)` (`u_k + u_3 < 2*x <= 1 + x + x^2 - x^3`):
    cleared by `q^3`: `2 * q^2 + 1 <= q^3 + q^2 + q` for ALL `q >= 2`. -/
theorem lem81_q2_mono_factor (q : Nat) (hq : 2 ≤ q) :
    2 * q ^ 2 + 1 ≤ q ^ 3 + q ^ 2 + q := by
  have h3 : 2 * q ^ 2 ≤ q ^ 3 := nat_mul_pow_step q 2 hq
  omega

/-- Tail bound `q^{-9} + q^{-14}/(1 - q^{-1}) < q^{-7}` cleared by `q^{14}*(q - 1)`:
    `q^5 * (q - 1) + q < q^7 * (q - 1)` for ALL `q >= 2`. -/
theorem lem81_tail_lt_qinv7 (q : Nat) (hq : 2 ≤ q) :
    q ^ 5 * (q - 1) + q < q ^ 7 * (q - 1) := by
  have hq1 : 1 ≤ q := by omega
  have h2 := nat_q2_ge_four q hq
  have h7 : 4 * q ^ 5 ≤ q ^ 7 := by
    have h := Nat.mul_le_mul_left (q ^ 5) h2
    have e : q ^ 5 * q ^ 2 = q ^ 7 := by rw [← Nat.pow_add]
    rw [e, Nat.mul_comm] at h
    exact h
  have hm : (4 * q ^ 5) * (q - 1) ≤ q ^ 7 * (q - 1) := Nat.mul_le_mul_right (q - 1) h7
  have hassoc : (4 * q ^ 5) * (q - 1) = 4 * (q ^ 5 * (q - 1)) := Nat.mul_assoc 4 (q ^ 5) (q - 1)
  rw [hassoc] at hm
  have hq5_ge : q ≤ q ^ 5 := by
    simpa [Nat.pow_one] using nat_pow_mono_exp q 1 5 hq1 (by decide)
  have hpos : q ^ 5 ≤ q ^ 5 * (q - 1) := by
    have h1 : 1 ≤ q - 1 := by omega
    have h := Nat.mul_le_mul_left (q ^ 5) h1
    simpa using h
  omega

/-- Universal All-`k` (`k >= 3`) lower bound beats `w_sum(q)` for ALL `q >= 2`:
    `(1 + q^{-2} + 2*q^{-4}) + (q^{-3} - 2*q^{-7}) > 1 + q^{-2} + q^{-3} - q^{-5}`
    cleared by `q^7`: `2 < 2*q^3 + q^2`. -/
theorem lem81_all_k_beats_wsum (q : Nat) (hq : 2 ≤ q) :
    2 < 2 * q ^ 3 + q ^ 2 := by
  have h2 := nat_q2_ge_four q hq
  omega

/-! ## 3. Theorem 6.1: Universal Disjointness Checkpoints `w(Pf_8(B_{16})) > a_3(q)` & `q^2 > 2` -/

/-- Level-4 start exceeds Level-3 accumulation point: `1 - q^{-10} - q^{-12} - q^{-14} - q^{-16} > 1 - q^{-8}`,
    cleared by `q^{16}`: `q^6 + q^4 + q^2 + 1 < q^8` for ALL `q >= 2`. -/
theorem thm61_pf8_above_a3 (q : Nat) (hq : 2 ≤ q) :
    q ^ 6 + q ^ 4 + q ^ 2 + 1 < q ^ 8 := by
  have hq1 : 1 ≤ q := by omega
  have h2 := nat_q2_ge_four q hq
  have h8 : 4 * q ^ 6 ≤ q ^ 8 := by
    have h := Nat.mul_le_mul_left (q ^ 6) h2
    have e : q ^ 6 * q ^ 2 = q ^ 8 := by rw [← Nat.pow_add]
    rw [e, Nat.mul_comm] at h
    exact h
  have h4 : q ^ 4 ≤ q ^ 6 := nat_pow_mono_exp q 4 6 hq1 (by decide)
  have h2_6 : q ^ 2 ≤ q ^ 6 := nat_pow_mono_exp q 2 6 hq1 (by decide)
  have h6_pos : 1 < q ^ 6 := by
    have hm := nat_pow_mono_exp q 2 6 hq1 (by decide)
    omega
  omega

/-- Universal All-`k` disjointness core `q^{-2}/(1 - q^{-2}) < 1`, i.e. `2 < q^2` for ALL `q >= 2`. -/
theorem thm61_all_k_disjoint_core (q : Nat) (hq : 2 ≤ q) :
    2 < q ^ 2 := by
  have h2 := nat_q2_ge_four q hq
  omega

/-- Exact Level-3 self-dual orbit sanity check for `C(6, 12; 3)`: `|GL_12(3)| / |Sp_12(3)| > 0`
    and `a_2(3) < a_3(3) < w_sum(3)` cleared of denominators (`729/640 < 531441/465920 < 278/243`). -/
theorem thm61_f3_level3_chain :
    729 * 465920 < 531441 * 640 ∧ 531441 * 243 < 278 * 465920 := by
  decide


#print axioms nat_pow_ge_one
#print axioms nat_pow_mono_exp
#print axioms nat_q2_ge_four
#print axioms nat_q3_ge_eight
#print axioms nat_mul_pow_step
#print axioms lem71_delta3_gt_qinv3
#print axioms lem71_pnz6_gt_pnz4
#print axioms lem71_pnz4_gt_pnz2
#print axioms lem81_q2_mono_factor
#print axioms lem81_tail_lt_qinv7
#print axioms lem81_all_k_beats_wsum
#print axioms thm61_pf8_above_a3
#print axioms thm61_all_k_disjoint_core
#print axioms thm61_f3_level3_chain

end G8Level3PfaffianInitOnly
