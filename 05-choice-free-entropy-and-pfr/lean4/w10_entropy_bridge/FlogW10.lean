-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
/-!
# Module 3 (`FlogW10.lean`):
# Dyadic Floor-Logarithm `flog M n d` at Resolution `M` (Lemmas `L0`–`L6` and `T7`)

`flog M n d` is the unique integer `j` satisfying `2^j * d^M ≤ n^M < 2^(j + 1) * d^M`
(cleared of negative powers via `Pow2Le` / `Pow2Gt`).

100% pure `Init`-only Lean 4.34.1:
- ZERO Mathlib, ZERO external dependencies
- ZERO `Classical.choice`, ZERO `Quot.sound`, ZERO `sorry`, ZERO `native_decide`, ZERO `omega`
-/

namespace FlogW10

/-! ## 1. Pure-`Nat` Helpers (`0` `Classical.choice`, `0` `Quot.sound`) -/

theorem nat_lt_of_mul_lt_mul_left {c x y : Nat} (h : c * x < c * y) : x < y := by
  cases Nat.lt_or_ge x y with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_le.mpr h (Nat.mul_le_mul_left c hge))

theorem nat_lt_of_mul_lt_mul_right {c x y : Nat} (h : x * c < y * c) : x < y := by
  rw [Nat.mul_comm x c, Nat.mul_comm y c] at h
  exact nat_lt_of_mul_lt_mul_left h

/-- Fuel-driven constructive binary floor logarithm (structural recursion, 100% kernel-reducible!). -/
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if x ≤ 1 then 0 else natLog2Aux fuel (x / 2) + 1

/-- Constructive binary floor logarithm `natLog2 x = ⌊log_2 x⌋` for `x ≥ 1`. -/
def natLog2 (x : Nat) : Nat := natLog2Aux x x

private theorem natLog2Aux_spec :
    ∀ fuel x : Nat, 1 ≤ x → x ≤ fuel →
      2 ^ natLog2Aux fuel x ≤ x ∧ x < 2 ^ (natLog2Aux fuel x + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx hle
    exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hx hle))
  | succ m ih =>
    intro x hx hle
    unfold natLog2Aux
    split
    · rename_i hle1
      have hx1 : x = 1 := Nat.le_antisymm hle1 hx
      rw [hx1]
      exact ⟨Nat.le_refl 1, Nat.lt_succ_self 1⟩
    · rename_i hgt1
      have h2le : 2 ≤ x := Nat.succ_le_of_lt (Nat.lt_of_not_le hgt1)
      have hdiv_pos : 1 ≤ x / 2 := Nat.div_pos h2le (Nat.succ_pos 1)
      have hdiv_lt : x / 2 < x := Nat.div_lt_self hx (Nat.le_refl 2)
      have hdiv_le_m : x / 2 ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hdiv_lt hle)
      have hrec := ih (x / 2) hdiv_pos hdiv_le_m
      have hdm : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
      have hmod : x % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt x (Nat.succ_pos 1))
      constructor
      · rw [Nat.pow_succ, Nat.mul_comm (2 ^ natLog2Aux m (x / 2)) 2]
        exact Nat.le_trans (Nat.mul_le_mul_left 2 hrec.1) (Nat.mul_div_le x 2)
      · rw [Nat.pow_succ, Nat.mul_comm (2 ^ (natLog2Aux m (x / 2) + 1)) 2]
        have hstep : x / 2 + 1 ≤ 2 ^ (natLog2Aux m (x / 2) + 1) := hrec.2
        have hm := Nat.mul_le_mul_left 2 hstep
        rw [Nat.mul_add, Nat.mul_one] at hm
        have hxlt : x < 2 * (x / 2) + 2 := by
          conv => lhs; rw [← hdm]
          exact Nat.add_lt_add_left (Nat.lt_succ_of_le hmod) (2 * (x / 2))
        exact Nat.lt_of_lt_of_le hxlt hm

theorem natLog2_spec : ∀ x : Nat, 1 ≤ x → 2 ^ natLog2 x ≤ x ∧ x < 2 ^ (natLog2 x + 1) :=
  fun x hx => natLog2Aux_spec x x hx (Nat.le_refl x)

/-! ## 2. Cleared-Denominator Power-of-2 Inequalities `Pow2Le` & `Pow2Gt` -/

/-- `Pow2Le j a b`: `2^j * a ≤ b` (for `j = -(k+1) < 0`, cleared as `a ≤ 2^(k+1) * b`). -/
def Pow2Le : Int → Nat → Nat → Prop
  | Int.ofNat k, a, b => 2 ^ k * a ≤ b
  | Int.negSucc k, a, b => a ≤ 2 ^ (k + 1) * b

/-- `Pow2Gt j a b`: `b < 2^j * a` (for `j = -(k+1) < 0`, cleared as `2^(k+1) * b < a`). -/
def Pow2Gt : Int → Nat → Nat → Prop
  | Int.ofNat k, a, b => b < 2 ^ k * a
  | Int.negSucc k, a, b => 2 ^ (k + 1) * b < a

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (Nat.succ_pos 1)

theorem not_pow2Le_and_pow2Gt {j : Int} {a b : Nat}
    (h1 : Pow2Le j a b) (h2 : Pow2Gt j a b) : False := by
  cases j with
  | ofNat k => exact Nat.not_le.mpr h2 h1
  | negSucc k => exact Nat.not_le.mpr h2 h1

theorem negSucc_add_ofNat (k : Nat) : Int.negSucc k + Int.ofNat (k + 1) = 0 :=
  Int.add_left_neg (Int.ofNat (k + 1))

theorem pow2Le_mono_j {j1 j2 : Int} {a b : Nat}
    (hj : j1 ≤ j2) (h : Pow2Le j2 a b) : Pow2Le j1 a b := by
  cases j1 with
  | ofNat k1 =>
    cases j2 with
    | ofNat k2 =>
      have hk : k1 ≤ k2 := Int.ofNat_le.mp hj
      exact Nat.le_trans (Nat.mul_le_mul_right a (Nat.pow_le_pow_right (Nat.succ_pos 1) hk)) h
    | negSucc k2 =>
      exact False.elim (Int.not_le.mpr (Int.lt_of_lt_of_le (Int.negSucc_lt_zero k2) (Int.natCast_nonneg k1)) hj)
  | negSucc k1 =>
    cases j2 with
    | ofNat k2 =>
      change a ≤ 2 ^ (k1 + 1) * b
      have h1 : a ≤ 2 ^ k2 * a := Nat.le_mul_of_pos_left a (pow2_pos k2)
      have h2 : b ≤ 2 ^ (k1 + 1) * b := Nat.le_mul_of_pos_left b (pow2_pos (k1 + 1))
      exact Nat.le_trans (Nat.le_trans h1 h) h2
    | negSucc k2 =>
      have hk : k2 ≤ k1 := by
        have h1 := Int.add_le_add_right hj (Int.ofNat (k1 + 1) + Int.ofNat (k2 + 1))
        have hL : Int.negSucc k1 + (Int.ofNat (k1 + 1) + Int.ofNat (k2 + 1)) = Int.ofNat (k2 + 1) := by
          rw [← Int.add_assoc, negSucc_add_ofNat, Int.zero_add]
        have hR : Int.negSucc k2 + (Int.ofNat (k1 + 1) + Int.ofNat (k2 + 1)) = Int.ofNat (k1 + 1) := by
          rw [Int.add_comm (Int.ofNat (k1 + 1)) (Int.ofNat (k2 + 1)),
              ← Int.add_assoc, negSucc_add_ofNat, Int.zero_add]
        rw [hL, hR] at h1
        exact Nat.le_of_succ_le_succ (Int.ofNat_le.mp h1)
      have hp : 2 ^ (k2 + 1) ≤ 2 ^ (k1 + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.succ_le_succ hk)
      exact Nat.le_trans h (Nat.mul_le_mul_right b hp)

theorem pow2_le_of_le_gt {j1 j2 : Int} {a b : Nat}
    (h1 : Pow2Le j1 a b) (h2 : Pow2Gt (j2 + 1) a b) : j1 ≤ j2 := by
  if hle : j1 ≤ j2 then exact hle
  else
    have hsucc : j2 + 1 ≤ j1 := Int.lt_of_not_ge hle
    exact False.elim (not_pow2Le_and_pow2Gt (pow2Le_mono_j hsucc h1) h2)

theorem pow2Le_of_le_rhs {j : Int} {a b b' : Nat} (h : Pow2Le j a b) (hbb : b ≤ b') :
    Pow2Le j a b' := by
  cases j with
  | ofNat k => exact Nat.le_trans h hbb
  | negSucc k => exact Nat.le_trans h (Nat.mul_le_mul_left (2 ^ (k + 1)) hbb)

theorem pow2Le_of_ge_lhs {j : Int} {a a' b : Nat} (h : Pow2Le j a b) (haa : a' ≤ a) :
    Pow2Le j a' b := by
  cases j with
  | ofNat k => exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ k) haa) h
  | negSucc k => exact Nat.le_trans haa h

/-- Helper: `Int.ofNat m + Int.negSucc n` split by `m` vs `n + 1`. -/
theorem int_ofNat_add_negSucc_ge {m n : Nat} (h : n + 1 ≤ m) :
    Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
  have heq : m = (m - (n + 1)) + (n + 1) := (Nat.sub_add_cancel h).symm
  conv => lhs; rw [heq]
  have h1 : Int.ofNat ((m - (n + 1)) + (n + 1)) = Int.ofNat (m - (n + 1)) + Int.ofNat (n + 1) := rfl
  rw [h1, Int.add_assoc]
  have h0 : Int.ofNat (n + 1) + Int.negSucc n = 0 := Int.add_right_neg (Int.ofNat (n + 1))
  rw [h0, Int.add_zero]

theorem int_eq_of_add_right {a c b : Int} (h : a + b = c + b) : a = c := by
  have h1 := congrArg (fun x => x + (-b)) h
  rw [Int.add_assoc a b (-b), Int.add_assoc c b (-b), Int.add_right_neg, Int.add_zero, Int.add_zero] at h1
  exact h1

theorem int_ofNat_add_negSucc_lt {m n : Nat} (h : m < n + 1) :
    Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
  have hm : m ≤ n := Nat.le_of_lt_succ h
  have heq : n + 1 = (n - m + 1) + m := by
    rw [Nat.add_comm (n - m) 1, Nat.add_assoc 1 (n - m) m, Nat.sub_add_cancel hm, Nat.add_comm]
  apply int_eq_of_add_right (b := Int.ofNat (n + 1))
  rw [Int.add_assoc, negSucc_add_ofNat, Int.add_zero]
  conv => rhs; rw [heq]
  have h1 : Int.ofNat ((n - m + 1) + m) = Int.ofNat (n - m + 1) + Int.ofNat m := rfl
  rw [h1, ← Int.add_assoc, negSucc_add_ofNat, Int.zero_add]

theorem int_negSucc_add_negSucc (m n : Nat) :
    Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
  apply int_eq_of_add_right (b := Int.ofNat (m + 1) + Int.ofNat (n + 1))
  have hL : Int.negSucc m + Int.negSucc n + (Int.ofNat (m + 1) + Int.ofNat (n + 1)) = 0 := by
    calc Int.negSucc m + Int.negSucc n + (Int.ofNat (m + 1) + Int.ofNat (n + 1))
        = Int.negSucc m + (Int.negSucc n + (Int.ofNat (n + 1) + Int.ofNat (m + 1))) := by
            rw [Int.add_assoc, Int.add_comm (Int.ofNat (m + 1)) (Int.ofNat (n + 1))]
      _ = Int.negSucc m + Int.ofNat (m + 1) := by
            rw [← Int.add_assoc (Int.negSucc n), negSucc_add_ofNat, Int.zero_add]
      _ = 0 := negSucc_add_ofNat m
  have hR : Int.negSucc (m + n + 1) + (Int.ofNat (m + 1) + Int.ofNat (n + 1)) = 0 := by
    have heq : Int.ofNat (m + 1) + Int.ofNat (n + 1) = Int.ofNat (m + n + 1 + 1) := by
      change Int.ofNat ((m + 1) + (n + 1)) = Int.ofNat (m + n + 1 + 1)
      have hnat : (m + 1) + (n + 1) = m + n + 1 + 1 := by
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      rw [hnat]
    rw [heq]
    exact negSucc_add_ofNat (m + n + 1)
  rw [hL, hR]

theorem pow2Le_mul {j1 j2 : Int} {a1 b1 a2 b2 : Nat}
    (h1 : Pow2Le j1 a1 b1) (h2 : Pow2Le j2 a2 b2) :
    Pow2Le (j1 + j2) (a1 * a2) (b1 * b2) := by
  cases j1 with
  | ofNat k1 =>
    cases j2 with
    | ofNat k2 =>
      change 2 ^ (k1 + k2) * (a1 * a2) ≤ b1 * b2
      have hm := Nat.mul_le_mul h1 h2
      have hre : 2 ^ k1 * a1 * (2 ^ k2 * a2) = 2 ^ (k1 + k2) * (a1 * a2) := by
        rw [Nat.pow_add, Nat.mul_assoc (2 ^ k1), ← Nat.mul_assoc a1 (2 ^ k2),
            Nat.mul_comm a1 (2 ^ k2), Nat.mul_assoc (2 ^ k2), ← Nat.mul_assoc (2 ^ k1)]
      rw [hre] at hm; exact hm
    | negSucc k2 =>
      cases Nat.lt_or_ge k1 (k2 + 1) with
      | inr hge =>
        rw [int_ofNat_add_negSucc_ge hge]
        change 2 ^ (k1 - (k2 + 1)) * (a1 * a2) ≤ b1 * b2
        have hm := Nat.mul_le_mul h1 h2
        have hk : k1 = (k2 + 1) + (k1 - (k2 + 1)) := by
          rw [Nat.add_comm, Nat.sub_add_cancel hge]
        have hL : 2 ^ k1 * a1 * a2 = 2 ^ (k2 + 1) * (2 ^ (k1 - (k2 + 1)) * (a1 * a2)) := by
          conv => lhs; rw [hk, Nat.pow_add]
          simp only [Nat.mul_assoc]
        have hR : b1 * (2 ^ (k2 + 1) * b2) = 2 ^ (k2 + 1) * (b1 * b2) := by
          rw [← Nat.mul_assoc b1, Nat.mul_comm b1 (2 ^ (k2 + 1)), Nat.mul_assoc]
        rw [hL, hR] at hm
        exact Nat.le_of_mul_le_mul_left hm (pow2_pos (k2 + 1))
      | inl hlt =>
        rw [int_ofNat_add_negSucc_lt hlt]
        change a1 * a2 ≤ 2 ^ (k2 - k1 + 1) * (b1 * b2)
        have hm := Nat.mul_le_mul h1 h2
        have hk : k2 + 1 = k1 + (k2 - k1 + 1) := by
          have hle : k1 ≤ k2 := Nat.le_of_lt_succ hlt
          rw [← Nat.add_assoc k1 (k2 - k1) 1, Nat.add_comm k1 (k2 - k1), Nat.sub_add_cancel hle]
        have hL : 2 ^ k1 * a1 * a2 = 2 ^ k1 * (a1 * a2) := Nat.mul_assoc _ _ _
        have hR : b1 * (2 ^ (k2 + 1) * b2) = 2 ^ k1 * (2 ^ (k2 - k1 + 1) * (b1 * b2)) := by
          conv => lhs; rw [hk, Nat.pow_add]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [hL, hR] at hm
        exact Nat.le_of_mul_le_mul_left hm (pow2_pos k1)
  | negSucc k1 =>
    cases j2 with
    | ofNat k2 =>
      rw [Int.add_comm]
      cases Nat.lt_or_ge k2 (k1 + 1) with
      | inr hge =>
        rw [int_ofNat_add_negSucc_ge hge]
        change 2 ^ (k2 - (k1 + 1)) * (a1 * a2) ≤ b1 * b2
        have hm := Nat.mul_le_mul h1 h2
        have hk : k2 = (k1 + 1) + (k2 - (k1 + 1)) := by
          rw [Nat.add_comm, Nat.sub_add_cancel hge]
        have hL : a1 * (2 ^ k2 * a2) = 2 ^ (k1 + 1) * (2 ^ (k2 - (k1 + 1)) * (a1 * a2)) := by
          conv => lhs; rw [hk, Nat.pow_add]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hR : 2 ^ (k1 + 1) * b1 * b2 = 2 ^ (k1 + 1) * (b1 * b2) := Nat.mul_assoc _ _ _
        rw [hL, hR] at hm
        exact Nat.le_of_mul_le_mul_left hm (pow2_pos (k1 + 1))
      | inl hlt =>
        rw [int_ofNat_add_negSucc_lt hlt]
        change a1 * a2 ≤ 2 ^ (k1 - k2 + 1) * (b1 * b2)
        have hm := Nat.mul_le_mul h1 h2
        have hk : k1 + 1 = k2 + (k1 - k2 + 1) := by
          have hle : k2 ≤ k1 := Nat.le_of_lt_succ hlt
          rw [← Nat.add_assoc k2 (k1 - k2) 1, Nat.add_comm k2 (k1 - k2), Nat.sub_add_cancel hle]
        have hL : a1 * (2 ^ k2 * a2) = 2 ^ k2 * (a1 * a2) := by
          rw [← Nat.mul_assoc a1, Nat.mul_comm a1 (2 ^ k2), Nat.mul_assoc]
        have hR : 2 ^ (k1 + 1) * b1 * b2 = 2 ^ k2 * (2 ^ (k1 - k2 + 1) * (b1 * b2)) := by
          conv => lhs; rw [hk, Nat.pow_add]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [hL, hR] at hm
        exact Nat.le_of_mul_le_mul_left hm (pow2_pos k2)
    | negSucc k2 =>
      rw [int_negSucc_add_negSucc]
      change a1 * a2 ≤ 2 ^ (k1 + k2 + 1 + 1) * (b1 * b2)
      have hm := Nat.mul_le_mul h1 h2
      have hk : (k1 + 1) + (k2 + 1) = k1 + k2 + 1 + 1 := by
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      have hR : 2 ^ (k1 + 1) * b1 * (2 ^ (k2 + 1) * b2) = 2 ^ (k1 + k2 + 1 + 1) * (b1 * b2) := by
        conv => rhs; rw [← hk, Nat.pow_add]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hR] at hm; exact hm

theorem pow2Gt_mul {j1 j2 : Int} {a1 b1 a2 b2 : Nat}
    (h1 : Pow2Gt j1 a1 b1) (h2 : Pow2Gt j2 a2 b2) :
    Pow2Gt (j1 + j2) (a1 * a2) (b1 * b2) := by
  have nat_mul_lt : ∀ {x1 y1 x2 y2 : Nat}, x1 < y1 → x2 < y2 → x1 * x2 < y1 * y2 := by
    intro x1 y1 x2 y2 hx hy
    have hy1 : 0 < y1 := Nat.lt_of_le_of_lt (Nat.zero_le x1) hx
    have hstep1 : x1 * x2 ≤ y1 * x2 := Nat.mul_le_mul_right x2 (Nat.le_of_lt hx)
    have hstep2 : y1 * x2 < y1 * y2 := Nat.mul_lt_mul_of_pos_left hy hy1
    exact Nat.lt_of_le_of_lt hstep1 hstep2
  cases j1 with
  | ofNat k1 =>
    cases j2 with
    | ofNat k2 =>
      change b1 * b2 < 2 ^ (k1 + k2) * (a1 * a2)
      have hm := nat_mul_lt h1 h2
      have hre : 2 ^ k1 * a1 * (2 ^ k2 * a2) = 2 ^ (k1 + k2) * (a1 * a2) := by
        rw [Nat.pow_add, Nat.mul_assoc (2 ^ k1), ← Nat.mul_assoc a1 (2 ^ k2),
            Nat.mul_comm a1 (2 ^ k2), Nat.mul_assoc (2 ^ k2), ← Nat.mul_assoc (2 ^ k1)]
      rw [hre] at hm; exact hm
    | negSucc k2 =>
      cases Nat.lt_or_ge k1 (k2 + 1) with
      | inr hge =>
        rw [int_ofNat_add_negSucc_ge hge]
        change b1 * b2 < 2 ^ (k1 - (k2 + 1)) * (a1 * a2)
        have hm := nat_mul_lt h1 h2
        have hk : k1 = (k2 + 1) + (k1 - (k2 + 1)) := by
          rw [Nat.add_comm, Nat.sub_add_cancel hge]
        have hL : b1 * (2 ^ (k2 + 1) * b2) = 2 ^ (k2 + 1) * (b1 * b2) := by
          rw [← Nat.mul_assoc b1, Nat.mul_comm b1 (2 ^ (k2 + 1)), Nat.mul_assoc]
        have hR : 2 ^ k1 * a1 * a2 = 2 ^ (k2 + 1) * (2 ^ (k1 - (k2 + 1)) * (a1 * a2)) := by
          conv => lhs; rw [hk, Nat.pow_add]
          simp only [Nat.mul_assoc]
        rw [hL, hR] at hm
        exact nat_lt_of_mul_lt_mul_left hm
      | inl hlt =>
        rw [int_ofNat_add_negSucc_lt hlt]
        change 2 ^ (k2 - k1 + 1) * (b1 * b2) < a1 * a2
        have hm := nat_mul_lt h1 h2
        have hk : k2 + 1 = k1 + (k2 - k1 + 1) := by
          have hle : k1 ≤ k2 := Nat.le_of_lt_succ hlt
          rw [← Nat.add_assoc k1 (k2 - k1) 1, Nat.add_comm k1 (k2 - k1), Nat.sub_add_cancel hle]
        have hL : b1 * (2 ^ (k2 + 1) * b2) = 2 ^ k1 * (2 ^ (k2 - k1 + 1) * (b1 * b2)) := by
          conv => lhs; rw [hk, Nat.pow_add]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hR : 2 ^ k1 * a1 * a2 = 2 ^ k1 * (a1 * a2) := Nat.mul_assoc _ _ _
        rw [hL, hR] at hm
        exact nat_lt_of_mul_lt_mul_left hm
  | negSucc k1 =>
    cases j2 with
    | ofNat k2 =>
      rw [Int.add_comm]
      cases Nat.lt_or_ge k2 (k1 + 1) with
      | inr hge =>
        rw [int_ofNat_add_negSucc_ge hge]
        change b1 * b2 < 2 ^ (k2 - (k1 + 1)) * (a1 * a2)
        have hm := nat_mul_lt h1 h2
        have hk : k2 = (k1 + 1) + (k2 - (k1 + 1)) := by
          rw [Nat.add_comm, Nat.sub_add_cancel hge]
        have hL : 2 ^ (k1 + 1) * b1 * b2 = 2 ^ (k1 + 1) * (b1 * b2) := Nat.mul_assoc _ _ _
        have hR : a1 * (2 ^ k2 * a2) = 2 ^ (k1 + 1) * (2 ^ (k2 - (k1 + 1)) * (a1 * a2)) := by
          conv => lhs; rw [hk, Nat.pow_add]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [hL, hR] at hm
        exact nat_lt_of_mul_lt_mul_left hm
      | inl hlt =>
        rw [int_ofNat_add_negSucc_lt hlt]
        change 2 ^ (k1 - k2 + 1) * (b1 * b2) < a1 * a2
        have hm := nat_mul_lt h1 h2
        have hk : k1 + 1 = k2 + (k1 - k2 + 1) := by
          have hle : k2 ≤ k1 := Nat.le_of_lt_succ hlt
          rw [← Nat.add_assoc k2 (k1 - k2) 1, Nat.add_comm k2 (k1 - k2), Nat.sub_add_cancel hle]
        have hL : 2 ^ (k1 + 1) * b1 * b2 = 2 ^ k2 * (2 ^ (k1 - k2 + 1) * (b1 * b2)) := by
          conv => lhs; rw [hk, Nat.pow_add]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hR : a1 * (2 ^ k2 * a2) = 2 ^ k2 * (a1 * a2) := by
          rw [← Nat.mul_assoc a1, Nat.mul_comm a1 (2 ^ k2), Nat.mul_assoc]
        rw [hL, hR] at hm
        exact nat_lt_of_mul_lt_mul_left hm
    | negSucc k2 =>
      rw [int_negSucc_add_negSucc]
      change 2 ^ (k1 + k2 + 1 + 1) * (b1 * b2) < a1 * a2
      have hm := nat_mul_lt h1 h2
      have hk : (k1 + 1) + (k2 + 1) = k1 + k2 + 1 + 1 := by
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      have hL : 2 ^ (k1 + 1) * b1 * (2 ^ (k2 + 1) * b2) = 2 ^ (k1 + k2 + 1 + 1) * (b1 * b2) := by
        conv => rhs; rw [← hk, Nat.pow_add]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hL] at hm; exact hm

/-! ## 3. Dyadic Floor-Log `flog M n d` & Lemmas `L0`–`L6`, `scale_eq`, `flog_mul_M_band` -/

/-- Dyadic floor-logarithm `flog M n d = ⌊M · log_2(n / d)⌋` (computable, `Init`-only). -/
def flog (M n d : Nat) : Int :=
  let q := n ^ M
  let r := d ^ M
  if r ≤ q then Int.ofNat (natLog2 (q / r))
  else Int.negSucc (natLog2 ((r + q - 1) / q - 1))

/-- **`L0` (`flog_spec`):** Two-sided characterization `2^j d^M ≤ n^M < 2^{j+1} d^M`. -/
theorem flog_spec (M n d : Nat) (hM : 0 < M) (hn : 0 < n) (hd : 0 < d) :
    Pow2Le (flog M n d) (d ^ M) (n ^ M) ∧ Pow2Gt (flog M n d + 1) (d ^ M) (n ^ M) := by
  have _ := hM
  have hq_pos : 0 < n ^ M := Nat.pow_pos hn
  have hr_pos : 0 < d ^ M := Nat.pow_pos hd
  unfold flog
  dsimp only
  split
  · rename_i hrq
    have hdiv_pos : 1 ≤ n ^ M / d ^ M := Nat.div_pos hrq hr_pos
    have hsp := natLog2_spec (n ^ M / d ^ M) hdiv_pos
    constructor
    · change 2 ^ natLog2 (n ^ M / d ^ M) * d ^ M ≤ n ^ M
      have h1 := Nat.mul_le_mul_right (d ^ M) hsp.1
      have h2 : n ^ M / d ^ M * d ^ M ≤ n ^ M := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (n ^ M) (d ^ M)
      exact Nat.le_trans h1 h2
    · change n ^ M < 2 ^ (natLog2 (n ^ M / d ^ M) + 1) * d ^ M
      have hdm : d ^ M * (n ^ M / d ^ M) + n ^ M % d ^ M = n ^ M := Nat.div_add_mod (n ^ M) (d ^ M)
      have hmod : n ^ M % d ^ M < d ^ M := Nat.mod_lt (n ^ M) hr_pos
      have hlt1 : n ^ M < (n ^ M / d ^ M + 1) * d ^ M := by
        conv => lhs; rw [← hdm]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n ^ M / d ^ M) (d ^ M)]
        exact Nat.add_lt_add_left hmod _
      have hle2 : (n ^ M / d ^ M + 1) * d ^ M ≤ 2 ^ (natLog2 (n ^ M / d ^ M) + 1) * d ^ M :=
        Nat.mul_le_mul_right (d ^ M) hsp.2
      exact Nat.lt_of_lt_of_le hlt1 hle2
  · rename_i hnot
    have hqr : n ^ M < d ^ M := Nat.lt_of_not_le hnot
    let q := n ^ M; let r := d ^ M
    let t := (r + q - 1) / q
    have h2q_le : 2 * q ≤ r + q - 1 := by
      have h1 : q + 1 ≤ r := hqr
      have h2 : q + q + 1 ≤ r + q := by
        rw [Nat.add_assoc q q 1, Nat.add_comm q 1, ← Nat.add_assoc q 1 q]
        exact Nat.add_le_add_right h1 q
      have h2q : 2 * q = q + q := by rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
      rw [h2q]
      exact Nat.le_sub_of_add_le h2
    have ht_ge2 : 2 ≤ t := by
      have hdiv := Nat.div_le_div_right (c := q) h2q_le
      rw [Nat.mul_div_cancel 2 hq_pos] at hdiv
      exact hdiv
    have htm1_pos : 1 ≤ t - 1 := Nat.le_sub_of_add_le ht_ge2
    have hsp := natLog2_spec (t - 1) htm1_pos
    let k := natLog2 (t - 1)
    have ht_le : t ≤ 2 ^ (k + 1) := by
      have h1 : t - 1 + 1 ≤ 2 ^ (k + 1) := hsp.2
      rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) ht_ge2)] at h1
      exact h1
    have h2k_lt : 2 ^ k + 1 ≤ t := by
      have h1 := Nat.add_le_add_right hsp.1 1
      rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) ht_ge2)] at h1
      exact h1
    constructor
    · change r ≤ 2 ^ (k + 1) * q
      -- Show r ≤ t * q:
      have hdm : q * t + (r + q - 1) % q = r + q - 1 := Nat.div_add_mod (r + q - 1) q
      have hmod : (r + q - 1) % q ≤ q - 1 := Nat.le_sub_of_add_le (Nat.mod_lt (r + q - 1) hq_pos)
      have hr_le_tq : r ≤ t * q := by
        have h1 : r + q - 1 ≤ q * t + (q - 1) := by
          rw [← hdm]; exact Nat.add_le_add_left hmod (q * t)
        have h2 : (r + q - 1) + 1 ≤ q * t + (q - 1) + 1 := Nat.add_le_add_right h1 1
        have hrq1 : 1 ≤ r + q := Nat.le_trans hq_pos (Nat.le_add_left q r)
        rw [Nat.sub_add_cancel hrq1, Nat.add_assoc (q * t), Nat.sub_add_cancel hq_pos] at h2
        rw [Nat.mul_comm t q]
        exact Nat.le_of_add_le_add_right h2
      exact Nat.le_trans hr_le_tq (Nat.mul_le_mul_right q ht_le)
    · -- Pow2Gt (Int.negSucc k + 1) r q:
      have hstep_lt : 2 ^ k * q < r := by
        have h1 : q * (2 ^ k + 1) ≤ r + q - 1 :=
          Nat.le_trans (Nat.mul_le_mul_left q h2k_lt) (Nat.mul_div_le (r + q - 1) q)
        have hrq1 : 1 ≤ r + q := Nat.le_trans hq_pos (Nat.le_add_left q r)
        have h2 : q * (2 ^ k + 1) < r + q :=
          Nat.lt_of_le_of_lt h1 (Nat.sub_lt hrq1 (Nat.succ_pos 0))
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q (2 ^ k)] at h2
        exact Nat.lt_of_add_lt_add_right h2
      change Pow2Gt (Int.negSucc k + 1) r q
      cases hk : k with
      | zero =>
        change q < 2 ^ 0 * r
        rw [Nat.pow_zero, Nat.one_mul]
        exact hqr
      | succ k' =>
        have hneg : Int.negSucc (k' + 1) + (1 : Int) = Int.negSucc k' := by
          rw [Int.add_comm]
          exact int_ofNat_add_negSucc_lt (Nat.succ_lt_succ (Nat.succ_pos k'))
        rw [hneg]
        change 2 ^ (k' + 1) * q < r
        rw [hk] at hstep_lt
        exact hstep_lt

/-- **`L1` (`flog_unique`):** Any integer `j` satisfying both `Pow2Le` and `Pow2Gt` equals `flog M n d`. -/
theorem flog_unique (M n d : Nat) (j : Int) (hM : 0 < M) (hn : 0 < n) (hd : 0 < d)
    (h1 : Pow2Le j (d ^ M) (n ^ M)) (h2 : Pow2Gt (j + 1) (d ^ M) (n ^ M)) :
    j = flog M n d := by
  have hsp := flog_spec M n d hM hn hd
  exact Int.le_antisymm (pow2_le_of_le_gt h1 hsp.2) (pow2_le_of_le_gt hsp.1 h2)

/-- **`L2` (`flog_mono`):** `n * d' ≤ n' * d → flog M n d ≤ flog M n' d'`. -/
theorem flog_mono {M n d n' d' : Nat} (hM : 0 < M) (hn : 0 < n) (hd : 0 < d) (hn' : 0 < n') (hd' : 0 < d')
    (h : n * d' ≤ n' * d) : flog M n d ≤ flog M n' d' := by
  have hsp1 := flog_spec M n d hM hn hd
  have hsp2 := flog_spec M n' d' hM hn' hd'
  have hpow : n ^ M * d' ^ M ≤ n' ^ M * d ^ M := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left h M
  -- Multiply Pow2Le (flog M n d) (d^M) (n^M) by d'^M on both sides:
  have hle : Pow2Le (flog M n d) (d ^ M * d' ^ M) (n' ^ M * d ^ M) := by
    have h0d' : Pow2Le 0 (d' ^ M) (d' ^ M) := by
      change 2 ^ 0 * d' ^ M ≤ d' ^ M; rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _
    have hmul := pow2Le_mul hsp1.1 h0d'
    rw [Int.add_zero] at hmul
    exact pow2Le_of_le_rhs hmul hpow
  -- Multiply Pow2Gt (flog M n' d' + 1) (d'^M) (n'^M) by d^M:
  have hgt : Pow2Gt (flog M n' d' + 1) (d ^ M * d' ^ M) (n' ^ M * d ^ M) := by
    -- Directly scale Pow2Gt by d^M > 0:
    have hdM : 0 < d ^ M := Nat.pow_pos hd
    cases hj : flog M n' d' + 1 with
    | ofNat k =>
      rw [hj] at hsp2
      change n' ^ M * d ^ M < 2 ^ k * (d ^ M * d' ^ M)
      have h1 := Nat.mul_lt_mul_of_pos_right hsp2.2 hdM
      have hR : 2 ^ k * d' ^ M * d ^ M = 2 ^ k * (d ^ M * d' ^ M) := by
        rw [Nat.mul_assoc, Nat.mul_comm (d' ^ M) (d ^ M)]
      rw [hR] at h1; exact h1
    | negSucc k =>
      rw [hj] at hsp2
      change 2 ^ (k + 1) * (n' ^ M * d ^ M) < d ^ M * d' ^ M
      have h1 := Nat.mul_lt_mul_of_pos_right hsp2.2 hdM
      rw [Nat.mul_assoc, Nat.mul_comm (d' ^ M) (d ^ M)] at h1
      exact h1
  exact pow2_le_of_le_gt hle hgt

/-- **`L3a` (`flog_self`):** `flog M n n = 0`. -/
theorem flog_self (M n : Nat) (hM : 0 < M) (hn : 0 < n) : flog M n n = 0 := by
  symm
  apply flog_unique M n n 0 hM hn hn
  · change 2 ^ 0 * n ^ M ≤ n ^ M; rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _
  · change n ^ M < 2 ^ 1 * n ^ M
    rw [Nat.pow_one, show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos hn)

/-- **`L3b` (`flog_nonneg`):** `d ≤ n → 0 ≤ flog M n d`. -/
theorem flog_nonneg (M n d : Nat) (hM : 0 < M) (hd : 0 < d) (h : d ≤ n) :
    0 ≤ flog M n d := by
  have hn : 0 < n := Nat.lt_of_lt_of_le hd h
  have h1 := flog_mono (M := M) (n := d) (d := d) (n' := n) (d' := d) hM hd hd hn hd
    (Nat.mul_le_mul_right d h)
  rw [flog_self M d hM hd] at h1
  exact h1

/-- **`L3c` (`flog_le_zero`):** `n ≤ d → flog M n d ≤ 0`. -/
theorem flog_le_zero (M n d : Nat) (hM : 0 < M) (hn : 0 < n) (h : n ≤ d) :
    flog M n d ≤ 0 := by
  have hd : 0 < d := Nat.lt_of_lt_of_le hn h
  have h1 := flog_mono (M := M) (n := n) (d := d) (n' := d) (d' := d) hM hn hd hd hd
    (Nat.mul_le_mul_right d h)
  rw [flog_self M d hM hd] at h1
  exact h1

/-- **`scale_eq` (`flog_scale_eq`):** `flog M (k * n) (k * d) = flog M n d`. -/
theorem flog_scale_eq (M n d k : Nat) (hM : 0 < M) (hn : 0 < n) (hd : 0 < d) (hk : 0 < k) :
    flog M (k * n) (k * d) = flog M n d := by
  have hkn : 0 < k * n := Nat.mul_pos hk hn
  have hkd : 0 < k * d := Nat.mul_pos hk hd
  have h1 : k * n * d = n * (k * d) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  exact Int.le_antisymm
    (flog_mono hM hkn hkd hn hd (Nat.le_of_eq h1))
    (flog_mono hM hn hd hkn hkd (Nat.le_of_eq h1.symm))

/-- **`L4` (`flog_mul_ge` — EXACT SUPER-ADDITIVITY):**
    `flog M n d + flog M n' d' ≤ flog M (n * n') (d * d')`. -/
theorem flog_mul_ge (M n d n' d' : Nat)
    (hM : 0 < M) (hn : 0 < n) (hd : 0 < d) (hn' : 0 < n') (hd' : 0 < d') :
    flog M n d + flog M n' d' ≤ flog M (n * n') (d * d') := by
  have h1 := flog_spec M n d hM hn hd
  have h2 := flog_spec M n' d' hM hn' hd'
  have h12 := flog_spec M (n * n') (d * d') hM (Nat.mul_pos hn hn') (Nat.mul_pos hd hd')
  have hprod := pow2Le_mul h1.1 h2.1
  rw [← Nat.mul_pow, ← Nat.mul_pow] at hprod
  exact pow2_le_of_le_gt hprod h12.2

/-- **`L5` (`flog_mul_le` — +1 UPPER ADDITIVITY):**
    `flog M (n * n') (d * d') ≤ flog M n d + flog M n' d' + 1`. -/
theorem flog_mul_le (M n d n' d' : Nat)
    (hM : 0 < M) (hn : 0 < n) (hd : 0 < d) (hn' : 0 < n') (hd' : 0 < d') :
    flog M (n * n') (d * d') ≤ flog M n d + flog M n' d' + 1 := by
  have h1 := flog_spec M n d hM hn hd
  have h2 := flog_spec M n' d' hM hn' hd'
  have h12 := flog_spec M (n * n') (d * d') hM (Nat.mul_pos hn hn') (Nat.mul_pos hd hd')
  have hprod := pow2Gt_mul h1.2 h2.2
  rw [← Nat.mul_pow, ← Nat.mul_pow] at hprod
  have hidx : (flog M n d + 1) + (flog M n' d' + 1) = (flog M n d + flog M n' d' + 1) + 1 := by
    rw [Int.add_assoc (flog M n d) 1 (flog M n' d' + 1),
        ← Int.add_assoc 1 (flog M n' d') 1, Int.add_comm 1 (flog M n' d'),
        Int.add_assoc (flog M n' d') 1 1, ← Int.add_assoc (flog M n d),
        ← Int.add_assoc (flog M n d + flog M n' d') 1 1]
  rw [hidx] at hprod
  exact pow2_le_of_le_gt h12.1 hprod

/-- **`L6` (`flog_pow_ge`):** `(a : Int) * flog M n d ≤ flog M (n ^ a) (d ^ a)`. -/
theorem flog_pow_ge (M n d a : Nat) (hM : 0 < M) (hn : 0 < n) (hd : 0 < d) :
    (a : Int) * flog M n d ≤ flog M (n ^ a) (d ^ a) := by
  induction a with
  | zero =>
    rw [Int.natCast_zero, Int.zero_mul, Nat.pow_zero, Nat.pow_zero, flog_self M 1 hM (Nat.succ_pos 0)]
    exact Int.le_refl 0
  | succ k ih =>
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Nat.pow_succ, Nat.pow_succ]
    have hm := flog_mul_ge M (n ^ k) (d ^ k) n d hM (Nat.pow_pos hn) (Nat.pow_pos hd) hn hd
    exact Int.le_trans (Int.add_le_add_right ih (flog M n d)) hm

/-- **`T7` Core (`flog_mul_M_band` — Cauchy Resolution Scaling):**
    For ALL `k ≥ 1, M ≥ 1, n ≥ 1, d ≥ 1`:
    `k * flog M n d ≤ flog (k * M) n d ∧ flog (k * M) n d ≤ k * flog M n d + (k - 1)`! -/
theorem flog_mul_M_band (k M n d : Nat) (hk : 1 ≤ k) (hM : 0 < M) (hn : 0 < n) (hd : 0 < d) :
    (k : Int) * flog M n d ≤ flog (k * M) n d ∧
    flog (k * M) n d ≤ (k : Int) * flog M n d + ((k - 1 : Nat) : Int) := by
  have hkM : 0 < k * M := Nat.mul_pos hk hM
  have hsp1 := flog_spec M n d hM hn hd
  have hsp2 := flog_spec (k * M) n d hkM hn hd
  -- Raise Pow2Le / Pow2Gt to the k-th power by induction on k!
  have hpowLe : ∀ m : Nat, Pow2Le ((m : Int) * flog M n d) ((d ^ M) ^ m) ((n ^ M) ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [Int.natCast_zero, Int.zero_mul, Nat.pow_zero, Nat.pow_zero]
      change 2 ^ 0 * 1 ≤ 1; rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl 1
    | succ j ih =>
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Nat.pow_succ, Nat.pow_succ]
      exact pow2Le_mul ih hsp1.1
  have hpowGt : ∀ m : Nat, 1 ≤ m →
      Pow2Gt ((m : Int) * (flog M n d + 1)) ((d ^ M) ^ m) ((n ^ M) ^ m) := by
    intro m hm
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero 0 hm)
    | succ j =>
      induction j with
      | zero =>
        rw [Nat.zero_add, Int.natCast_one, Int.one_mul, Nat.pow_one, Nat.pow_one]
        exact hsp1.2
      | succ r ih =>
        have hrec := ih (Nat.succ_pos r)
        rw [show r + 1 + 1 = (r + 1) + 1 from rfl, Int.natCast_add, Int.natCast_one,
            Int.add_mul, Int.one_mul, Nat.pow_succ, Nat.pow_succ]
        exact pow2Gt_mul hrec hsp1.2
  have hL := hpowLe k
  have hR := hpowGt k hk
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm M k] at hL hR
  constructor
  · exact pow2_le_of_le_gt hL hsp2.2
  · have hidx : (k : Int) * (flog M n d + 1) =
        ((k : Int) * flog M n d + ((k - 1 : Nat) : Int)) + 1 := by
      rw [Int.mul_add, Int.mul_one, Int.add_assoc]
      have hk1 : (k : Int) = ((k - 1 : Nat) : Int) + 1 := by
        have hn1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        conv => lhs; rw [hn1]
        rfl
      rw [← hk1]
    rw [hidx] at hR
    exact pow2_le_of_le_gt hsp2.1 hR

end FlogW10
