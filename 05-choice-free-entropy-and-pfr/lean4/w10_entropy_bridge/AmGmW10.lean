-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
/-!
# Module 4 (`AmGmW10.lean`):
# Pure-`Nat` Integer AM-GM Inequality (Lemma `L7`)

Proves `bernoulli_step` and `amgm_list : ys.length ^ ys.length * ys.prod ≤ ys.sum ^ ys.length`
in pure `Nat` arithmetic (ZERO reals, ZERO rationals, ZERO division, ZERO `Classical.choice`,
ZERO `Quot.sound`, ZERO `omega`)!
-/

namespace AmGmW10

/-- Subtraction-free Binomial lower bound: `x^(k + 1) + (k + 1) * x^k * y ≤ (x + y)^(k + 1)`. -/
theorem binomial_add_ge (k x y : Nat) :
    x ^ (k + 1) + (k + 1) * x ^ k * y ≤ (x + y) ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact Nat.le_refl (x + y)
  | succ m ih =>
    rw [Nat.pow_succ (x + y) (m + 1)]
    have hm := Nat.mul_le_mul_right (x + y) ih
    rw [Nat.add_mul, Nat.mul_add (x ^ (m + 1)) x y, Nat.mul_add ((m + 1) * x ^ m * y) x y] at hm
    -- Expand (m+2) * x^(m+1) * y = x^(m+1)*y + (m+1)*x^(m+1)*y:
    have hstep : x ^ (m + 2) + (m + 2) * x ^ (m + 1) * y ≤
        x ^ (m + 1) * x + x ^ (m + 1) * y + ((m + 1) * x ^ m * y * x + (m + 1) * x ^ m * y * y) := by
      have h1 : x ^ (m + 2) = x ^ (m + 1) * x := Nat.pow_succ x (m + 1)
      have h2 : (m + 1) * x ^ m * y * x = (m + 1) * x ^ (m + 1) * y := by
        rw [Nat.mul_assoc ((m + 1) * x ^ m) y x, Nat.mul_comm y x,
            ← Nat.mul_assoc ((m + 1) * x ^ m) x y,
            Nat.mul_assoc (m + 1) (x ^ m) x, ← Nat.pow_succ x m]
      have h3 : (m + 2) * x ^ (m + 1) * y = x ^ (m + 1) * y + (m + 1) * x ^ (m + 1) * y := by
        rw [show m + 2 = 1 + (m + 1) by rw [Nat.add_comm 1 (m + 1)],
            Nat.add_mul, Nat.one_mul, Nat.add_mul]
      rw [h1, h2, h3, ← Nat.add_assoc (x ^ (m + 1) * x) (x ^ (m + 1) * y),
          ← Nat.add_assoc (x ^ (m + 1) * x + x ^ (m + 1) * y)]
      exact Nat.le_add_right _ _
    exact Nat.le_trans hstep hm

/-- Subtraction-free Bernoulli step for `A = B + d`:
    `(B + d)^k * B ≤ B^(k + 1) + k * d * (B + d)^k`. -/
theorem bernoulli_sub_free (k B d : Nat) :
    (B + d) ^ k * B ≤ B ^ (k + 1) + k * d * (B + d) ^ k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_one, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl B
  | succ m ih =>
    have hm := Nat.mul_le_mul_right (B + d) ih
    have hL : (B + d) ^ m * B * (B + d) = (B + d) ^ (m + 1) * B := by
      rw [Nat.mul_assoc, Nat.mul_comm B (B + d), ← Nat.mul_assoc, ← Nat.pow_succ]
    have hR : (B ^ (m + 1) + m * d * (B + d) ^ m) * (B + d) =
        B ^ (m + 2) + d * B ^ (m + 1) + m * d * (B + d) ^ (m + 1) := by
      rw [Nat.add_mul, Nat.mul_add (B ^ (m + 1)) B d, ← Nat.pow_succ B (m + 1),
          Nat.mul_comm (B ^ (m + 1)) d, Nat.mul_assoc (m * d), ← Nat.pow_succ (B + d) m]
    rw [hL, hR] at hm
    have hB_le : B ^ (m + 1) ≤ (B + d) ^ (m + 1) :=
      Nat.pow_le_pow_left (Nat.le_add_right B d) (m + 1)
    have hstep := Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left d hB_le) (B ^ (m + 2)))
      (m * d * (B + d) ^ (m + 1))
    have hfin := Nat.le_trans hm hstep
    have hcol : B ^ (m + 2) + d * (B + d) ^ (m + 1) + m * d * (B + d) ^ (m + 1) =
        B ^ (m + 2) + (m + 1) * d * (B + d) ^ (m + 1) := by
      rw [Nat.add_assoc (B ^ (m + 2)), ← Nat.add_mul d (m * d) ((B + d) ^ (m + 1)),
          Nat.add_comm d (m * d), show m * d + d = (m + 1) * d by rw [Nat.add_mul, Nat.one_mul]]
    rw [hcol] at hfin
    exact hfin

/-- **`L7a` (`bernoulli_step` — Two-Point Weighted Integer AM-GM, ZERO Division!):**
    `(n + 1)^(n + 1) * S^n * b ≤ n^n * (S + b)^(n + 1)` for ALL `n, S, b : Nat`! -/
theorem bernoulli_step (n S b : Nat) :
    (n + 1) ^ (n + 1) * S ^ n * b ≤ n ^ n * (S + b) ^ (n + 1) := by
  cases n with
  | zero =>
    simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    exact Nat.le_add_left b S
  | succ m =>
    let n := m + 1
    have hn_pos : 0 < n := Nat.succ_pos m
    let A := (n + 1) * S
    let B := n * (S + b)
    -- Target multiplied by n is A^n * ((n + 1) * n * b) ≤ B^(n + 1):
    have hcore : A ^ n * ((n + 1) * n * b) ≤ B ^ (n + 1) := by
      cases Nat.lt_or_ge (n * b) S with
      | inr hle =>
        -- Case 1: S ≤ n * b, so B = A + d with d = n * b - S
        let d := n * b - S
        have hB_eq : B = A + d := by
          dsimp only [A, B, d]
          rw [Nat.mul_add n S b, Nat.add_mul n 1 S, Nat.one_mul, Nat.add_assoc (n * S) S,
              Nat.add_comm S (n * b - S), Nat.sub_add_cancel hle]
        have hbin := binomial_add_ge n A d
        rw [← hB_eq] at hbin
        have hfac : A ^ (n + 1) + (n + 1) * A ^ n * d = A ^ n * ((n + 1) * n * b) := by
          rw [Nat.pow_succ A n, Nat.mul_assoc (n + 1) (A ^ n) d,
              Nat.mul_comm (n + 1) (A ^ n * d), Nat.mul_assoc (A ^ n) d (n + 1),
              Nat.mul_comm d (n + 1), ← Nat.mul_add (A ^ n) A ((n + 1) * d)]
          have hlin : A + (n + 1) * d = (n + 1) * n * b := by
            dsimp only [A, d]
            rw [← Nat.mul_add (n + 1) S (n * b - S), Nat.add_comm S (n * b - S),
                Nat.sub_add_cancel hle, Nat.mul_assoc]
          rw [hlin]
        rw [hfac] at hbin
        exact hbin
      | inl hlt =>
        -- Case 2: n * b < S, so A = B + d with d = S - n * b
        let d := S - n * b
        have hA_eq : A = B + d := by
          dsimp only [A, B, d]
          rw [Nat.mul_add n S b, Nat.add_mul n 1 S, Nat.one_mul, Nat.add_assoc (n * S),
              Nat.add_comm (n * b) (S - n * b), Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        have hbern := bernoulli_sub_free n B d
        rw [← hA_eq] at hbern
        have hB_split : B = (n + 1) * n * b + n * d := by
          dsimp only [B, d]
          rw [Nat.mul_add n S b, Nat.add_mul n 1 n, Nat.one_mul, Nat.add_mul (n * n) n b,
              Nat.add_assoc (n * n * b) (n * b) (n * (S - n * b)),
              Nat.add_comm (n * b) (n * (S - n * b)),
              ← Nat.add_assoc (n * n * b) (n * (S - n * b)) (n * b),
              Nat.mul_assoc n n b, ← Nat.mul_add n (n * b) (S - n * b),
              Nat.add_comm (n * b) (S - n * b), Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        have hL : A ^ n * B = A ^ n * ((n + 1) * n * b) + n * d * A ^ n := by
          conv => lhs; rw [hB_split]
          rw [Nat.mul_add, Nat.mul_comm (A ^ n) (n * d)]
        rw [hL] at hbern
        exact Nat.le_of_add_le_add_right hbern
    have hL_eq : A ^ n * ((n + 1) * n * b) = n * ((n + 1) ^ (n + 1) * S ^ n * b) := by
      dsimp only [A]
      rw [Nat.mul_pow, Nat.pow_succ (n + 1) n]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hR_eq : B ^ (n + 1) = n * (n ^ n * (S + b) ^ (n + 1)) := by
      dsimp only [B]
      rw [Nat.mul_pow, Nat.pow_succ n n]
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [hL_eq, hR_eq] at hcore
    exact Nat.le_of_mul_le_mul_left hcore hn_pos

/-- **`L7b` (`amgm_list` — Pure-`Nat` Integer AM-GM for Arbitrary Lists!):**
    `ys.length ^ ys.length * ys.prod ≤ ys.sum ^ ys.length` for EVERY `ys : List Nat`! -/
theorem amgm_list (ys : List Nat) :
    ys.length ^ ys.length * ys.prod ≤ ys.sum ^ ys.length := by
  induction ys with
  | nil => exact Nat.le_refl 1
  | cons b rest ih =>
    let n := rest.length
    let S := rest.sum
    let P := rest.prod
    change (n + 1) ^ (n + 1) * (b * P) ≤ (b + S) ^ (n + 1)
    rw [Nat.add_comm b S]
    cases hrest : rest with
    | nil =>
      simp only [n, S, P, hrest, List.length_nil, List.sum_nil, List.prod_nil,
        Nat.zero_add, Nat.pow_one, Nat.one_mul, Nat.mul_one]
      exact Nat.le_refl b
    | cons c rest' =>
      have hn_eq : n = rest'.length + 1 := by simp [n, hrest]
      rw [hn_eq]
      let m := rest'.length
      have hn_pos : 0 < m + 1 := Nat.succ_pos m
      have hnn_pos : 0 < (m + 1) ^ (m + 1) := Nat.pow_pos hn_pos
      have ih' : (m + 1) ^ (m + 1) * P ≤ S ^ (m + 1) := by
        simpa only [n, S, P, hn_eq] using ih
      have h1 := Nat.mul_le_mul_left ((m + 2) ^ (m + 2) * b) ih'
      have hmid : (m + 2) ^ (m + 2) * b * S ^ (m + 1) =
          (m + 2) ^ (m + 2) * S ^ (m + 1) * b := by
        rw [Nat.mul_assoc, Nat.mul_comm b (S ^ (m + 1)), ← Nat.mul_assoc]
      have hL1 : (m + 2) ^ (m + 2) * b * ((m + 1) ^ (m + 1) * P) =
          (m + 1) ^ (m + 1) * ((m + 2) ^ (m + 2) * (b * P)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hchain : (m + 1) ^ (m + 1) * ((m + 2) ^ (m + 2) * (b * P)) ≤
          (m + 1) ^ (m + 1) * (S + b) ^ (m + 2) := by
        have h1' : (m + 1) ^ (m + 1) * ((m + 2) ^ (m + 2) * (b * P)) ≤
            (m + 2) ^ (m + 2) * S ^ (m + 1) * b := by
          rw [← hL1, ← hmid]; exact h1
        exact Nat.le_trans h1' (bernoulli_step (m + 1) S b)
      exact Nat.le_of_mul_le_mul_left hchain hnn_pos

end AmGmW10
