-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  m7b_star_erratum_rescue.lean

  Self-contained, Init-only (no Mathlib, no Classical.choice, no sorry,
  no native_decide) Lean 4.34.1 formal certificate for the Monograph M7b
  Theorem 3.3(b) Erratum, Exact F_7 Objective Obstruction & 2x Sharper Stability,
  and Seven-Sign Star Rescue (X_7, F_7*, Universal Odd-Hypermetric Theorem,
  and Explicit Rank-5 Integer Degree-4 SoS Dual Q400).

  Pinned toolchain: leanprover/lean4:v4.34.1 (Init-only).
-/

namespace M7bStarErratumRescue

/-! ### Part 0: Constructive Finite Sums, Parity, and Bilinear Helpers -/

def sumFin : (n : Nat) -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

def sumFin2 (n : Nat) (f : Fin n -> Fin n -> Int) : Int :=
  sumFin n (fun i => sumFin n (fun j => f i j))

def dotFin (n : Nat) (u v : Fin n -> Int) : Int :=
  sumFin n (fun i => u i * v i)

def quadForm (n : Nat) (M : Fin n -> Fin n -> Int) (c : Fin n -> Int) : Int :=
  sumFin2 n (fun i j => c i * M i j * c j)

def innerMat (n : Nat) (A B : Fin n -> Fin n -> Int) : Int :=
  sumFin2 n (fun i j => A i j * B i j)

/-- Complete 7-step expansion of `sumFin 7` (fixes single-step `unfold sumFin` stopping at `sumFin 6`). -/
theorem sumFin_7 (f : Fin 7 -> Int) :
    sumFin 7 f =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
      f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ := by
  change 0 + f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
    f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ = _
  rw [Int.zero_add]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h' : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

theorem int_sub_sq (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

theorem int_add_sq (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

theorem int_add3_sq (a b c : Int) :
    (a + b + c) * (a + b + c) =
      a * a + b * b + c * c + 2 * (a * b) + 2 * (a * c) + 2 * (b * c) := by
  have h1 := int_add_sq (a + b) c
  have h2 := int_add_sq a b
  have h3 : (a + b) * c = a * c + b * c := Int.add_mul a b c
  omega

theorem int_mul_neg_one (a : Int) : a * (-1) = -a := by omega

theorem int_neg_one_mul (a : Int) : (-1) * a = -a := by omega

theorem int_mul_three_mul (a : Int) : a * 3 * a = 3 * (a * a) := by
  rw [Int.mul_comm a 3, Int.mul_assoc]

theorem int_sq_mod2 (x : Int) : (x * x) % 2 = x % 2 := by
  have hm := Int.mul_emod x x 2
  have hrem : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hrem with h0 | h1
  · rw [h0] at hm; simp at hm; omega
  · rw [h1] at hm; simp at hm; omega

theorem int_odd_sq_mod4 (x : Int) (hx : x % 2 ≠ 0) : (x * x) % 4 = 1 := by
  have hrem : x % 4 = 1 ∨ x % 4 = 3 := by omega
  have hm := Int.mul_emod x x 4
  rcases hrem with h1 | h3
  · rw [h1] at hm; simp at hm; omega
  · rw [h3] at hm; simp at hm; omega

theorem sumFin_add : ∀ (n : Nat) (f g : Fin n -> Int),
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, g => by
      simp only [sumFin]
      have ih := sumFin_add n (fun i => f i.castSucc) (fun i => g i.castSucc)
      omega

theorem sumFin_mul_left : ∀ (n : Nat) (k : Int) (f : Fin n -> Int),
    sumFin n (fun i => k * f i) = k * sumFin n f
  | 0, k, _ => by simp [sumFin]
  | n + 1, k, f => by
      simp only [sumFin]
      have ih := sumFin_mul_left n k (fun i => f i.castSucc)
      rw [Int.mul_add]
      omega

theorem sumFin_mul_right : ∀ (n : Nat) (f : Fin n -> Int) (k : Int),
    sumFin n (fun i => f i * k) = sumFin n f * k
  | 0, _, k => by simp [sumFin]
  | n + 1, f, k => by
      simp only [sumFin]
      have ih := sumFin_mul_right n (fun i => f i.castSucc) k
      rw [Int.add_mul]
      omega

theorem quadForm_rank1 (n : Nat) (p v : Fin n -> Int) :
    quadForm n (fun i j => p i * p j) v = dotFin n p v * dotFin n p v := by
  unfold quadForm sumFin2 dotFin
  have hinner : ∀ i : Fin n,
      sumFin n (fun j => v i * (p i * p j) * v j) =
        (p i * v i) * sumFin n (fun j => p j * v j) := by
    intro i
    have hpt : ∀ j : Fin n, v i * (p i * p j) * v j = (p i * v i) * (p j * v j) := by
      intro j
      rw [← Int.mul_assoc (v i) (p i) (p j), Int.mul_comm (v i) (p i),
          Int.mul_assoc (p i * v i) (p j) (v j)]
    have hfun : (fun j => v i * (p i * p j) * v j) =
        (fun j => (p i * v i) * (p j * v j)) := funext hpt
    rw [hfun, sumFin_mul_left]
  have houter : (fun i => sumFin n (fun j => v i * (p i * p j) * v j)) =
      (fun i => (p i * v i) * sumFin n (fun j => p j * v j)) := funext hinner
  rw [houter, sumFin_mul_right]

theorem quadForm_add (n : Nat) (A B : Fin n -> Fin n -> Int) (v : Fin n -> Int) :
    quadForm n (fun i j => A i j + B i j) v = quadForm n A v + quadForm n B v := by
  unfold quadForm sumFin2
  have hinner : ∀ i : Fin n,
      sumFin n (fun j => v i * (A i j + B i j) * v j) =
        sumFin n (fun j => v i * A i j * v j) + sumFin n (fun j => v i * B i j * v j) := by
    intro i
    have hpt : ∀ j : Fin n,
        v i * (A i j + B i j) * v j = v i * A i j * v j + v i * B i j * v j := by
      intro j
      rw [Int.mul_add, Int.add_mul]
    rw [show (fun j => v i * (A i j + B i j) * v j) =
          (fun j => v i * A i j * v j + v i * B i j * v j) from funext hpt]
    exact sumFin_add n _ _
  rw [show (fun i => sumFin n (fun j => v i * (A i j + B i j) * v j)) =
        (fun i => sumFin n (fun j => v i * A i j * v j) +
                  sumFin n (fun j => v i * B i j * v j)) from funext hinner]
  exact sumFin_add n _ _

theorem quadForm_scale (n : Nat) (k : Int) (A : Fin n -> Fin n -> Int) (v : Fin n -> Int) :
    quadForm n (fun i j => k * A i j) v = k * quadForm n A v := by
  unfold quadForm sumFin2
  have hinner : ∀ i : Fin n,
      sumFin n (fun j => v i * (k * A i j) * v j) =
        k * sumFin n (fun j => v i * A i j * v j) := by
    intro i
    have hpt : ∀ j : Fin n, v i * (k * A i j) * v j = k * (v i * A i j * v j) := by
      intro j
      rw [← Int.mul_assoc (v i) k (A i j), Int.mul_comm (v i) k,
          Int.mul_assoc k (v i) (A i j), Int.mul_assoc k (v i * A i j) (v j)]
    rw [show (fun j => v i * (k * A i j) * v j) =
          (fun j => k * (v i * A i j * v j)) from funext hpt]
    exact sumFin_mul_left n k _
  rw [show (fun i => sumFin n (fun j => v i * (k * A i j) * v j)) =
        (fun i => k * sumFin n (fun j => v i * A i j * v j)) from funext hinner]
  exact sumFin_mul_left n k _

theorem fin7_cases {P : Fin 7 -> Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩)
    (h6 : P ⟨6, by decide⟩) (x : Fin 7) : P x := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | k + 7 => exact False.elim (Nat.not_le_of_gt hv (Nat.le_add_left 7 k))

theorem fin7_eq_val (x : Fin 7) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨
    x = ⟨3, by decide⟩ ∨ x = ⟨4, by decide⟩ ∨ x = ⟨5, by decide⟩ ∨ x = ⟨6, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  | _ + 7 => omega

def cutMat (s : Fin 7 -> Int) (i j : Fin 7) : Int := s i * s j

def signVecOfMask (m : Fin 128) (i : Fin 7) : Int :=
  if (m.val / (2 ^ i.val)) % 2 = 1 then 1 else -1

/-! ### Part 1: Exact Refutation of Printed `Z_7` (M7b p. 24, Theorem 3.3(b)) -/

/-- Exact integer matrix `F_7` from Monograph M7b p. 24 (Theorem 3.3(b)). -/
def f7Mat (i j : Fin 7) : Int :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => -2
  | 0, 2 | 2, 0 => -1
  | 0, 3 | 3, 0 => -1
  | 0, 6 | 6, 0 => -2
  | 1, 2 | 2, 1 =>  2
  | 1, 3 | 3, 1 => -1
  | 1, 4 | 4, 1 =>  1
  | 1, 5 | 5, 1 => -1
  | 1, 6 | 6, 1 =>  1
  | 2, 3 | 3, 2 => -1
  | 2, 4 | 4, 2 => -2
  | 2, 6 | 6, 2 => -2
  | 3, 4 | 4, 3 => -1
  | 3, 6 | 6, 3 =>  1
  | 4, 5 | 5, 4 =>  1
  | _, _        =>  0

/-- Exact integer matrix `60 * Z_7` printed on Monograph M7b p. 24 (Theorem 3.3(b)). -/
def z7Scaled (i j : Fin 7) : Int :=
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 =>  60
  | 0, 1 | 1, 0 => -47
  | 0, 2 | 2, 0 => -47
  | 0, 3 | 3, 0 => -39
  | 0, 4 | 4, 0 =>  59
  | 0, 5 | 5, 0 =>  59
  | 0, 6 | 6, 0 => -39
  | 1, 2 | 2, 1 =>  59
  | 1, 3 | 3, 1 =>   5
  | 1, 4 | 4, 1 => -47
  | 1, 5 | 5, 1 => -48
  | 1, 6 | 6, 1 =>   6
  | 2, 3 | 3, 2 =>   5
  | 2, 4 | 4, 2 => -47
  | 2, 5 | 5, 2 => -47
  | 2, 6 | 6, 2 =>   5
  | 3, 4 | 4, 3 => -39
  | 3, 5 | 5, 3 => -39
  | 3, 6 | 6, 3 =>  59
  | 4, 5 | 5, 4 =>  59
  | 4, 6 | 6, 4 => -39
  | 5, 6 | 6, 5 => -39
  | _, _        =>   0

/-- Counterexample `c = e_1 + e_2 + e_4` (1-based) = `(1, 1, 0, 1, 0, 0, 0)`. -/
def cRefute124 (i : Fin 7) : Int :=
  match i.val with
  | 0 | 1 | 3 => 1
  | _         => 0

/-- Worst 3-point counterexample `c = e_2 + e_4 + e_6` (1-based) = `(0, 1, 0, 1, 0, 1, 0)`. -/
def cRefute246 (i : Fin 7) : Int :=
  match i.val with
  | 1 | 3 | 5 => 1
  | _         => 0

theorem z7_unit_diag : ∀ i : Fin 7, z7Scaled i i = 60 := by decide

theorem z7_symm : ∀ i j : Fin 7, z7Scaled i j = z7Scaled j i := by decide

/-- Exact refutation of M7b p. 24 Theorem 3.3(b):
    `c = e_1 + e_2 + e_4` has odd sum 3, yet `60 * (c^T Z_7 c) = 18 < 60` (`3/10 < 1`). -/
theorem z7_refutation_e124 :
    sumFin 7 cRefute124 = 3 ∧
    sumFin 7 cRefute124 % 2 ≠ 0 ∧
    quadForm 7 z7Scaled cRefute124 = 18 ∧
    quadForm 7 z7Scaled cRefute124 < 60 := by
  decide

/-- Worst 3-point triangle violation on `Z_7`:
    `c = e_2 + e_4 + e_6` has odd sum 3, yet `60 * (c^T Z_7 c) = 16 < 60` (`4/15 < 1`). -/
theorem z7_refutation_worst_e246 :
    sumFin 7 cRefute246 = 3 ∧
    sumFin 7 cRefute246 % 2 ≠ 0 ∧
    quadForm 7 z7Scaled cRefute246 = 16 ∧
    quadForm 7 z7Scaled cRefute246 < 60 := by
  decide

/-- Confirms printed objective `<F_7, Z_7> = 1228 / 60 = 307 / 15` (`> 20`, matching M7b p. 24). -/
theorem z7_printed_objective : innerMat 7 f7Mat z7Scaled = 1228 := by decide

/-! ### Part 2: Exact 21-Coordinate `F_7` Objective Obstruction & 2x Sharper Stability -/

/-- Unique (up to global sign) cut maximizer `sigma = (+1, -1, -1, -1, +1, +1, -1)`. -/
def sigmaF7 (i : Fin 7) : Int :=
  match i.val with
  | 0 | 4 | 5 =>  1
  | _         => -1

/-- Scaled edge discrepancy `d̃(i, j) = D - sigma_i * sigma_j * X(i, j)` (equals `2*D * d_ij`). -/
def dTilde (D : Int) (X : Fin 7 -> Fin 7 -> Int) (i j : Fin 7) : Int :=
  D - sigmaF7 i * sigmaF7 j * X i j

/-- Scaled triangle slack `t̃(i, j, k) = d̃(i, j) + d̃(j, k) - d̃(i, k)`. -/
def tTilde (D : Int) (X : Fin 7 -> Fin 7 -> Int) (i j k : Fin 7) : Int :=
  dTilde D X i j + dTilde D X j k - dTilde D X i k

/-- The 10-term nonnegative slack sum `Δ̃` (using 0-based indices for 1-based `t_214, t_265, t_354, t_317, t_327`
    and `d_12, d_23, d_35, d_17, d_47`). -/
def f7SlackSum (D : Int) (X : Fin 7 -> Fin 7 -> Int) : Int :=
  tTilde D X ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ +
  tTilde D X ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨4, by decide⟩ +
  tTilde D X ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩ +
  tTilde D X ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨6, by decide⟩ +
  tTilde D X ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩ +
  dTilde D X ⟨0, by decide⟩ ⟨1, by decide⟩ +
  dTilde D X ⟨1, by decide⟩ ⟨2, by decide⟩ +
  dTilde D X ⟨2, by decide⟩ ⟨4, by decide⟩ +
  dTilde D X ⟨0, by decide⟩ ⟨6, by decide⟩ +
  dTilde D X ⟨3, by decide⟩ ⟨6, by decide⟩

/-- Explicit expanded upper-triangular formula for `<F_7, X>` for symmetric `X`. -/
def f7InnerSym (X : Fin 7 -> Fin 7 -> Int) : Int :=
  2 * ( (-2) * X ⟨0, by decide⟩ ⟨1, by decide⟩
      + (-1) * X ⟨0, by decide⟩ ⟨2, by decide⟩
      + (-1) * X ⟨0, by decide⟩ ⟨3, by decide⟩
      + (-2) * X ⟨0, by decide⟩ ⟨6, by decide⟩
      +   2  * X ⟨1, by decide⟩ ⟨2, by decide⟩
      + (-1) * X ⟨1, by decide⟩ ⟨3, by decide⟩
      +   1  * X ⟨1, by decide⟩ ⟨4, by decide⟩
      + (-1) * X ⟨1, by decide⟩ ⟨5, by decide⟩
      +   1  * X ⟨1, by decide⟩ ⟨6, by decide⟩
      + (-1) * X ⟨2, by decide⟩ ⟨3, by decide⟩
      + (-2) * X ⟨2, by decide⟩ ⟨4, by decide⟩
      + (-2) * X ⟨2, by decide⟩ ⟨6, by decide⟩
      + (-1) * X ⟨3, by decide⟩ ⟨4, by decide⟩
      +   1  * X ⟨3, by decide⟩ ⟨6, by decide⟩
      +   1  * X ⟨4, by decide⟩ ⟨5, by decide⟩ )

/-- Repaired v2 (Fixes L2): fully expands `sumFin 7` via `sumFin_7` and reduces all `f7Mat` entries via `dsimp only`. -/
theorem innerMat_f7_eq_sym (X : Fin 7 -> Fin 7 -> Int)
    (hsym : ∀ i j : Fin 7, X i j = X j i) :
    innerMat 7 f7Mat X = f7InnerSym X := by
  simp only [innerMat, sumFin2, sumFin_7, f7InnerSym]
  dsimp only [f7Mat]
  simp only [Int.zero_mul, Int.add_zero, Int.zero_add, Int.one_mul, int_neg_one_mul]
  have h01 := hsym ⟨0, by decide⟩ ⟨1, by decide⟩
  have h02 := hsym ⟨0, by decide⟩ ⟨2, by decide⟩
  have h03 := hsym ⟨0, by decide⟩ ⟨3, by decide⟩
  have h06 := hsym ⟨0, by decide⟩ ⟨6, by decide⟩
  have h12 := hsym ⟨1, by decide⟩ ⟨2, by decide⟩
  have h13 := hsym ⟨1, by decide⟩ ⟨3, by decide⟩
  have h14 := hsym ⟨1, by decide⟩ ⟨4, by decide⟩
  have h15 := hsym ⟨1, by decide⟩ ⟨5, by decide⟩
  have h16 := hsym ⟨1, by decide⟩ ⟨6, by decide⟩
  have h23 := hsym ⟨2, by decide⟩ ⟨3, by decide⟩
  have h24 := hsym ⟨2, by decide⟩ ⟨4, by decide⟩
  have h26 := hsym ⟨2, by decide⟩ ⟨6, by decide⟩
  have h34 := hsym ⟨3, by decide⟩ ⟨4, by decide⟩
  have h36 := hsym ⟨3, by decide⟩ ⟨6, by decide⟩
  have h45 := hsym ⟨4, by decide⟩ ⟨5, by decide⟩
  omega

/-- Exact 21-coordinate polynomial identity for `F_7` (Repaired v2, Fix L3: reduces `sigmaF7` `match` via `dsimp only`). -/
theorem f7_exact_21coord_identity (D : Int) (X : Fin 7 -> Fin 7 -> Int)
    (hsym : ∀ i j : Fin 7, X i j = X j i) :
    20 * D - innerMat 7 f7Mat X = 2 * f7SlackSum D X := by
  rw [innerMat_f7_eq_sym X hsym]
  simp only [f7InnerSym, f7SlackSum, tTilde, dTilde]
  dsimp only [sigmaF7]
  simp only [Int.one_mul, Int.mul_one, int_neg_one_mul, int_mul_neg_one]
  have h10 := hsym ⟨0, by decide⟩ ⟨1, by decide⟩
  have h20 := hsym ⟨0, by decide⟩ ⟨2, by decide⟩
  have h30 := hsym ⟨0, by decide⟩ ⟨3, by decide⟩
  have h60 := hsym ⟨0, by decide⟩ ⟨6, by decide⟩
  have h21 := hsym ⟨1, by decide⟩ ⟨2, by decide⟩
  have h31 := hsym ⟨1, by decide⟩ ⟨3, by decide⟩
  have h41 := hsym ⟨1, by decide⟩ ⟨4, by decide⟩
  have h51 := hsym ⟨1, by decide⟩ ⟨5, by decide⟩
  have h61 := hsym ⟨1, by decide⟩ ⟨6, by decide⟩
  have h32 := hsym ⟨2, by decide⟩ ⟨3, by decide⟩
  have h42 := hsym ⟨2, by decide⟩ ⟨4, by decide⟩
  have h62 := hsym ⟨2, by decide⟩ ⟨6, by decide⟩
  have h43 := hsym ⟨3, by decide⟩ ⟨4, by decide⟩
  have h63 := hsym ⟨3, by decide⟩ ⟨6, by decide⟩
  have h54 := hsym ⟨4, by decide⟩ ⟨5, by decide⟩
  omega

/-- Objective obstruction theorem: under the 5 triangle inequalities and 5 box bounds
    appearing in `f7SlackSum`, `<F_7, X> <= 20 * D`. Thus `SDP+Tri(F_7) <= 20 = CUT(F_7)`
    and NO feasible matrix in `HYP_7` can exceed 20. -/
theorem f7_sdp_tri_upper_bound (D : Int) (X : Fin 7 -> Fin 7 -> Int)
    (hsym : ∀ i j : Fin 7, X i j = X j i)
    (hd : ∀ i j : Fin 7, 0 ≤ dTilde D X i j)
    (ht : ∀ i j k : Fin 7, 0 ≤ tTilde D X i j k) :
    innerMat 7 f7Mat X ≤ 20 * D := by
  have hid := f7_exact_21coord_identity D X hsym
  have h1 := ht ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩
  have h2 := ht ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨4, by decide⟩
  have h3 := ht ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩
  have h4 := ht ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨6, by decide⟩
  have h5 := ht ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩
  have h6 := hd ⟨0, by decide⟩ ⟨1, by decide⟩
  have h7 := hd ⟨1, by decide⟩ ⟨2, by decide⟩
  have h8 := hd ⟨2, by decide⟩ ⟨4, by decide⟩
  have h9 := hd ⟨0, by decide⟩ ⟨6, by decide⟩
  have h10 := hd ⟨3, by decide⟩ ⟨6, by decide⟩
  unfold f7SlackSum at hid
  omega

private def allSign (f : Int → Bool) : Bool :=
  f 1 && f (-1)

theorem allSign_sound {P : Int → Prop} (f : Int → Bool)
    (hf : allSign f = true) (hP : ∀ x, f x = true → P x)
    (x : Int) (hx : x = 1 ∨ x = -1) : P x := by
  unfold allSign at hf
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hf
  cases hx with
  | inl hx1 => rw [hx1]; exact hP 1 h1
  | inr hx2 => rw [hx2]; exact hP (-1) h2

private def checkCut7Bool (f : Int → Int → Int → Int → Int → Int → Int → Bool) : Bool :=
  allSign fun s0 => allSign fun s1 => allSign fun s2 => allSign fun s3 =>
  allSign fun s4 => allSign fun s5 => allSign fun s6 => f s0 s1 s2 s3 s4 s5 s6

theorem checkCut7Bool_sound (f : Int → Int → Int → Int → Int → Int → Int → Bool)
    (hf : checkCut7Bool f = true) (s : Fin 7 → Int)
    (hs : ∀ i : Fin 7, s i = 1 ∨ s i = -1) :
    f (s ⟨0, by decide⟩) (s ⟨1, by decide⟩) (s ⟨2, by decide⟩)
      (s ⟨3, by decide⟩) (s ⟨4, by decide⟩) (s ⟨5, by decide⟩) (s ⟨6, by decide⟩) = true := by
  have h0 := allSign_sound _ hf (fun _ h => h) _ (hs ⟨0, by decide⟩)
  have h1 := allSign_sound _ h0 (fun _ h => h) _ (hs ⟨1, by decide⟩)
  have h2 := allSign_sound _ h1 (fun _ h => h) _ (hs ⟨2, by decide⟩)
  have h3 := allSign_sound _ h2 (fun _ h => h) _ (hs ⟨3, by decide⟩)
  have h4 := allSign_sound _ h3 (fun _ h => h) _ (hs ⟨4, by decide⟩)
  have h5 := allSign_sound _ h4 (fun _ h => h) _ (hs ⟨5, by decide⟩)
  exact allSign_sound _ h5 (fun _ h => h) _ (hs ⟨6, by decide⟩)

private def f7CutEval (s0 s1 s2 s3 s4 s5 s6 : Int) : Int :=
  2 * ( (-2) * (s0 * s1) + (-1) * (s0 * s2) + (-1) * (s0 * s3) + (-2) * (s0 * s6)
      +   2  * (s1 * s2) + (-1) * (s1 * s3) +   1  * (s1 * s4) + (-1) * (s1 * s5) + 1 * (s1 * s6)
      + (-1) * (s2 * s3) + (-2) * (s2 * s4) + (-2) * (s2 * s6)
      + (-1) * (s3 * s4) +   1  * (s3 * s6) +   1  * (s4 * s5) )

theorem innerMat_f7_cut_eq (s : Fin 7 → Int) :
    innerMat 7 f7Mat (cutMat s) =
      f7CutEval (s ⟨0, by decide⟩) (s ⟨1, by decide⟩) (s ⟨2, by decide⟩)
        (s ⟨3, by decide⟩) (s ⟨4, by decide⟩) (s ⟨5, by decide⟩) (s ⟨6, by decide⟩) := by
  rw [innerMat_f7_eq_sym (cutMat s) (fun i j => Int.mul_comm (s i) (s j))]
  rfl

theorem f7_cut_all_ok :
    checkCut7Bool (fun s0 s1 s2 s3 s4 s5 s6 => decide (f7CutEval s0 s1 s2 s3 s4 s5 s6 ≤ 20)) = true := by
  decide

theorem signVecOfMask_pm1 (m : Fin 128) (i : Fin 7) :
    signVecOfMask m i = 1 ∨ signVecOfMask m i = -1 := by
  unfold signVecOfMask
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exhaustive cut verification: `CUT(F_7) = 20`, attained by `sigmaF7`. -/
theorem f7_cut_exact :
    innerMat 7 f7Mat (cutMat sigmaF7) = 20 ∧
    (∀ m : Fin 128, innerMat 7 f7Mat (cutMat (signVecOfMask m)) ≤ 20) := by
  refine ⟨by decide, fun m => ?_⟩
  rw [innerMat_f7_cut_eq]
  exact of_decide_eq_true (checkCut7Bool_sound _ f7_cut_all_ok _ (signVecOfMask_pm1 m))

/-- Symmetry of `dTilde` when `X` is symmetric. -/
theorem dTilde_symm (D : Int) (X : Fin 7 -> Fin 7 -> Int)
    (hsym : ∀ i j : Fin 7, X i j = X j i) (i j : Fin 7) :
    dTilde D X i j = dTilde D X j i := by
  unfold dTilde
  rw [hsym i j, Int.mul_comm (sigmaF7 i) (sigmaF7 j)]

/-- 2x Sharper Stability Theorem for `F_7`:
    For EVERY symmetric `X` satisfying unit-diagonal box bounds (`d̃ >= 0`) and
    triangle inequalities (`t̃ >= 0`), EVERY entry `(i, j)` satisfies
      `2 * (D - sigma_i * sigma_j * X_ij) <= 20 * D - <F_7, X>`,
    i.e., `|X_ij/D - sigma_i * sigma_j| <= (20 - <F_7, X>/D) / 2`. -/
theorem f7_sharpened_stability_all_pairs (D : Int) (X : Fin 7 -> Fin 7 -> Int)
    (hsym : ∀ i j : Fin 7, X i j = X j i)
    (hdiag : ∀ i : Fin 7, X i i = D)
    (hd : ∀ i j : Fin 7, 0 ≤ dTilde D X i j)
    (ht : ∀ i j k : Fin 7, 0 ≤ tTilde D X i j k)
    (i j : Fin 7) :
    2 * dTilde D X i j ≤ 20 * D - innerMat 7 f7Mat X := by
  rw [f7_exact_21coord_identity D X hsym]
  suffices h : dTilde D X i j ≤ f7SlackSum D X by omega
  let v0 : Fin 7 := ⟨0, by decide⟩
  let v1 : Fin 7 := ⟨1, by decide⟩
  let v2 : Fin 7 := ⟨2, by decide⟩
  let v3 : Fin 7 := ⟨3, by decide⟩
  let v4 : Fin 7 := ⟨4, by decide⟩
  let v5 : Fin 7 := ⟨5, by decide⟩
  let v6 : Fin 7 := ⟨6, by decide⟩
  have ht1 := ht v1 v0 v3
  have ht2 := ht v1 v5 v4
  have ht3 := ht v2 v4 v3
  have ht4 := ht v2 v0 v6
  have ht5 := ht v2 v1 v6
  have hd01 := hd v0 v1; have hd12 := hd v1 v2; have hd24 := hd v2 v4
  have hd06 := hd v0 v6; have hd36 := hd v3 v6
  dsimp only [v0, v1, v2, v3, v4, v5, v6] at *
  have hR_le : dTilde D X ⟨3, by decide⟩ ⟨6, by decide⟩ + dTilde D X ⟨0, by decide⟩ ⟨6, by decide⟩ +
               dTilde D X ⟨0, by decide⟩ ⟨1, by decide⟩ + dTilde D X ⟨1, by decide⟩ ⟨2, by decide⟩ +
               dTilde D X ⟨2, by decide⟩ ⟨4, by decide⟩ ≤ f7SlackSum D X := by
    unfold f7SlackSum; omega
  have htri : ∀ a b c : Fin 7, dTilde D X a c ≤ dTilde D X a b + dTilde D X b c := by
    intro a b c; have := ht a b c; unfold tTilde at this; omega
  have hsigma_sq : ∀ a : Fin 7, sigmaF7 a * sigmaF7 a = 1 := by decide
  have hdd0 : ∀ a : Fin 7, dTilde D X a a = 0 := by
    intro a; unfold dTilde; rw [hdiag a, hsigma_sq a]; omega
  have h_d02 : dTilde D X v0 v2 ≤ dTilde D X v0 v1 + dTilde D X v1 v2 := htri v0 v1 v2
  have h_d04 : dTilde D X v0 v4 ≤ dTilde D X v0 v2 + dTilde D X v2 v4 := htri v0 v2 v4
  have h_d14 : dTilde D X v1 v4 ≤ dTilde D X v1 v2 + dTilde D X v2 v4 := htri v1 v2 v4
  have h_d03 : dTilde D X v0 v3 ≤ dTilde D X v0 v6 + dTilde D X v6 v3 := htri v0 v6 v3
  have h_d16 : dTilde D X v1 v6 ≤ dTilde D X v1 v0 + dTilde D X v0 v6 := htri v1 v0 v6
  have h_d13 : dTilde D X v1 v3 ≤ dTilde D X v1 v6 + dTilde D X v6 v3 := htri v1 v6 v3
  have h_d26 : dTilde D X v2 v6 ≤ dTilde D X v2 v1 + dTilde D X v1 v6 := htri v2 v1 v6
  have h_d23 : dTilde D X v2 v3 ≤ dTilde D X v2 v6 + dTilde D X v6 v3 := htri v2 v6 v3
  have h_d46 : dTilde D X v4 v6 ≤ dTilde D X v4 v2 + dTilde D X v2 v6 := htri v4 v2 v6
  have h_d34 : dTilde D X v3 v4 ≤ dTilde D X v3 v6 + dTilde D X v6 v4 := htri v3 v6 v4
  have h_sum15_54 : dTilde D X v1 v5 + dTilde D X v5 v4 =
      tTilde D X v1 v5 v4 + dTilde D X v1 v4 := by
    unfold tTilde; omega
  have hd15 := hd v1 v5; have hd54 := hd v5 v4
  have h_d15 : dTilde D X v1 v5 ≤ tTilde D X v1 v5 v4 + dTilde D X v1 v2 + dTilde D X v2 v4 := by
    omega
  have h_d54 : dTilde D X v5 v4 ≤ tTilde D X v1 v5 v4 + dTilde D X v1 v2 + dTilde D X v2 v4 := by
    omega
  have h_d05 : dTilde D X v0 v5 ≤ dTilde D X v0 v1 + dTilde D X v1 v5 := htri v0 v1 v5
  have h_d56 : dTilde D X v5 v6 ≤ dTilde D X v5 v0 + dTilde D X v0 v6 := htri v5 v0 v6
  have h_d35 : dTilde D X v3 v5 ≤ dTilde D X v3 v6 + dTilde D X v6 v5 := htri v3 v6 v5
  have h_d25_a : dTilde D X v2 v5 ≤ dTilde D X v2 v1 + dTilde D X v1 v5 := htri v2 v1 v5
  have h_d25_b : dTilde D X v2 v5 ≤ dTilde D X v2 v4 + dTilde D X v4 v5 := htri v2 v4 v5
  have hs : ∀ a b : Fin 7, dTilde D X a b = dTilde D X b a := dTilde_symm D X hsym
  have hs01 := hs v0 v1; have hs02 := hs v0 v2; have hs03 := hs v0 v3
  have hs04 := hs v0 v4; have hs05 := hs v0 v5; have hs06 := hs v0 v6
  have hs12 := hs v1 v2; have hs13 := hs v1 v3; have hs14 := hs v1 v4
  have hs15 := hs v1 v5; have hs16 := hs v1 v6; have hs23 := hs v2 v3
  have hs24 := hs v2 v4; have hs25 := hs v2 v5; have hs26 := hs v2 v6
  have hs34 := hs v3 v4; have hs35 := hs v3 v5; have hs36 := hs v3 v6
  have hs45 := hs v4 v5; have hs46 := hs v4 v6; have hs56 := hs v5 v6
  have hd00 := hdd0 v0; have hd11 := hdd0 v1; have hd22 := hdd0 v2
  have hd33 := hdd0 v3; have hd44 := hdd0 v4; have hd55 := hdd0 v5; have hd66 := hdd0 v6
  clear hsym hdiag hd ht htri hsigma_sq hdd0 hs hd15 hd54
  dsimp only [v0, v1, v2, v3, v4, v5, v6] at *
  unfold f7SlackSum at *
  rcases fin7_eq_val i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin7_eq_val j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  omega

/-! ### Part 3: Seven-Sign Star Rescue (`X_7`, `F_7*`, Universal Odd-Hypermetric Theorem, & Rank-5 SoS4 Dual `Q400`) -/

/-- Exact integer matrix `3 * X_7` for the seven-sign star witness (`k = 5`).
    Pure `match i.val, j.val` reduces directly via `dsimp only [x7Scaled]` (Fix L4). -/
def x7Scaled (i j : Fin 7) : Int :=
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 =>  3
  | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 2, 3 | 2, 4 | 2, 5 | 2, 6 => -1
  | 3, 1 | 4, 1 | 5, 1 | 6, 1 | 3, 2 | 4, 2 | 5, 2 | 6, 2 => -1
  | _, _ => 1

theorem x7_unit_diag : ∀ i : Fin 7, x7Scaled i i = 3 := by decide

theorem x7_symm : ∀ i j : Fin 7, x7Scaled i j = x7Scaled j i := by decide

def sum7 (c : Fin 7 -> Int) : Int :=
  c ⟨0, by decide⟩ + c ⟨1, by decide⟩ + c ⟨2, by decide⟩ +
  c ⟨3, by decide⟩ + c ⟨4, by decide⟩ + c ⟨5, by decide⟩ + c ⟨6, by decide⟩

def sumSq7 (c : Fin 7 -> Int) : Int :=
  c ⟨0, by decide⟩ * c ⟨0, by decide⟩ +
  c ⟨1, by decide⟩ * c ⟨1, by decide⟩ +
  c ⟨2, by decide⟩ * c ⟨2, by decide⟩ +
  c ⟨3, by decide⟩ * c ⟨3, by decide⟩ +
  c ⟨4, by decide⟩ * c ⟨4, by decide⟩ +
  c ⟨5, by decide⟩ * c ⟨5, by decide⟩ +
  c ⟨6, by decide⟩ * c ⟨6, by decide⟩

/-- Repaired v2 (Fix L1): complete 7-step expansion via `sumFin_7`. -/
theorem sum7_eq_sumFin (c : Fin 7 -> Int) : sum7 c = sumFin 7 c := by
  unfold sum7
  rw [sumFin_7]

/-- Raw 7-variable integer quadratic identity for `3 * X_7` (Fix L4: plain `Int` args + explicit `rw` canonicalization). -/
theorem x7_quad_raw (c0 c1 c2 c3 c4 c5 c6 : Int) :
    (c0 * 3 * c0 + c0 * 1 * c1 + c0 * 1 * c2 + c0 * 1 * c3 + c0 * 1 * c4 + c0 * 1 * c5 + c0 * 1 * c6) +
    (c1 * 1 * c0 + c1 * 3 * c1 + c1 * 1 * c2 + c1 * (-1) * c3 + c1 * (-1) * c4 + c1 * (-1) * c5 + c1 * (-1) * c6) +
    (c2 * 1 * c0 + c2 * 1 * c1 + c2 * 3 * c2 + c2 * (-1) * c3 + c2 * (-1) * c4 + c2 * (-1) * c5 + c2 * (-1) * c6) +
    (c3 * 1 * c0 + c3 * (-1) * c1 + c3 * (-1) * c2 + c3 * 3 * c3 + c3 * 1 * c4 + c3 * 1 * c5 + c3 * 1 * c6) +
    (c4 * 1 * c0 + c4 * (-1) * c1 + c4 * (-1) * c2 + c4 * 1 * c3 + c4 * 3 * c4 + c4 * 1 * c5 + c4 * 1 * c6) +
    (c5 * 1 * c0 + c5 * (-1) * c1 + c5 * (-1) * c2 + c5 * 1 * c3 + c5 * 1 * c4 + c5 * 3 * c5 + c5 * 1 * c6) +
    (c6 * 1 * c0 + c6 * (-1) * c1 + c6 * (-1) * c2 + c6 * 1 * c3 + c6 * 1 * c4 + c6 * 1 * c5 + c6 * 3 * c6) =
      2 * (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6) +
      (c0 + c1 + c2 + c3 + c4 + c5 + c6) * (c0 + c1 + c2 + c3 + c4 + c5 + c6) -
      4 * ((c1 + c2) * (c3 + c4 + c5 + c6)) := by
  have hB2 : (c1 + c2) * (c1 + c2) = c1 * c1 + 2 * (c1 * c2) + c2 * c2 := int_add_sq c1 c2
  have hC2 : (c3 + c4 + c5 + c6) * (c3 + c4 + c5 + c6) =
      c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6 +
      2 * (c3 * c4) + 2 * (c3 * c5) + 2 * (c3 * c6) +
      2 * (c4 * c5) + 2 * (c4 * c6) + 2 * (c5 * c6) := by
    have h34 := int_add_sq c3 c4
    have h56 := int_add_sq c5 c6
    have h_all := int_add_sq (c3 + c4) (c5 + c6)
    have h_cr : (c3 + c4) * (c5 + c6) = c3 * c5 + c3 * c6 + c4 * c5 + c4 * c6 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hCeq : c3 + c4 + c5 + c6 = (c3 + c4) + (c5 + c6) := by omega
    rw [hCeq, h_all, h34, h56, h_cr]; omega
  have hBC : (c1 + c2) * (c3 + c4 + c5 + c6) =
      c1 * c3 + c1 * c4 + c1 * c5 + c1 * c6 +
      c2 * c3 + c2 * c4 + c2 * c5 + c2 * c6 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  have hc0B : c0 * (c1 + c2) = c0 * c1 + c0 * c2 := Int.mul_add c0 c1 c2
  have hc0C : c0 * (c3 + c4 + c5 + c6) = c0 * c3 + c0 * c4 + c0 * c5 + c0 * c6 := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
  have hS : c0 + c1 + c2 + c3 + c4 + c5 + c6 = c0 + (c1 + c2) + (c3 + c4 + c5 + c6) := by omega
  have hS2 : (c0 + c1 + c2 + c3 + c4 + c5 + c6) * (c0 + c1 + c2 + c3 + c4 + c5 + c6) =
      c0 * c0 + (c1 + c2) * (c1 + c2) + (c3 + c4 + c5 + c6) * (c3 + c4 + c5 + c6) +
      2 * (c0 * (c1 + c2)) + 2 * (c0 * (c3 + c4 + c5 + c6)) + 2 * ((c1 + c2) * (c3 + c4 + c5 + c6)) := by
    rw [hS]; exact int_add3_sq c0 (c1 + c2) (c3 + c4 + c5 + c6)
  rw [hS2, hB2, hC2, hc0B, hc0C, hBC]
  simp only [Int.mul_one, int_mul_neg_one, Int.neg_mul, int_mul_three_mul]
  rw [Int.mul_comm c1 c0, Int.mul_comm c2 c0, Int.mul_comm c3 c0,
      Int.mul_comm c4 c0, Int.mul_comm c5 c0, Int.mul_comm c6 c0,
      Int.mul_comm c2 c1, Int.mul_comm c3 c1, Int.mul_comm c4 c1, Int.mul_comm c5 c1, Int.mul_comm c6 c1,
      Int.mul_comm c3 c2, Int.mul_comm c4 c2, Int.mul_comm c5 c2, Int.mul_comm c6 c2,
      Int.mul_comm c4 c3, Int.mul_comm c5 c3, Int.mul_comm c6 c3,
      Int.mul_comm c5 c4, Int.mul_comm c6 c4, Int.mul_comm c6 c5]
  omega

/-- Exact block quadratic-form identity for `3 * X_7` (Repaired v2, Fix L4). -/
theorem x7_quad_block_identity (c : Fin 7 -> Int) :
    quadForm 7 x7Scaled c =
      2 * sumSq7 c + sum7 c * sum7 c -
      4 * ((c ⟨1, by decide⟩ + c ⟨2, by decide⟩) *
           (c ⟨3, by decide⟩ + c ⟨4, by decide⟩ + c ⟨5, by decide⟩ + c ⟨6, by decide⟩)) := by
  simp only [quadForm, sumFin2, sumFin_7, sumSq7, sum7]
  dsimp only [x7Scaled]
  exact x7_quad_raw
    (c ⟨0, by decide⟩) (c ⟨1, by decide⟩) (c ⟨2, by decide⟩)
    (c ⟨3, by decide⟩) (c ⟨4, by decide⟩) (c ⟨5, by decide⟩) (c ⟨6, by decide⟩)

/-- Raw 7-variable 10-square SOS identity (Repaired v2, Fix L5: explicit `rw` eliminates all `B*C` atom mismatches). -/
theorem x7_30_sos_raw (c0 c1 c2 c3 c4 c5 c6 : Int) :
    30 * (2 * (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6) +
          (c0 + c1 + c2 + c3 + c4 + c5 + c6) * (c0 + c1 + c2 + c3 + c4 + c5 + c6) -
          4 * ((c1 + c2) * (c3 + c4 + c5 + c6))) =
      30 * ((c1 - c2) * (c1 - c2)) +
      15 * ((c3 - c4) * (c3 - c4) + (c3 - c5) * (c3 - c5) + (c3 - c6) * (c3 - c6) +
            (c4 - c5) * (c4 - c5) + (c4 - c6) * (c4 - c6) + (c5 - c6) * (c5 - c6)) +
      10 * ((3 * c0 + (c1 + c2) + (c3 + c4 + c5 + c6)) * (3 * c0 + (c1 + c2) + (c3 + c4 + c5 + c6))) +
      2 * ((5 * (c1 + c2) - 4 * (c3 + c4 + c5 + c6)) * (5 * (c1 + c2) - 4 * (c3 + c4 + c5 + c6))) +
      3 * ((c3 + c4 + c5 + c6) * (c3 + c4 + c5 + c6)) := by
  let B := c1 + c2
  let C := c3 + c4 + c5 + c6
  have hS : c0 + c1 + c2 + c3 + c4 + c5 + c6 = c0 + B + C := by omega
  have hS2 : (c0 + c1 + c2 + c3 + c4 + c5 + c6) * (c0 + c1 + c2 + c3 + c4 + c5 + c6) =
      c0 * c0 + B * B + C * C + 2 * (c0 * B) + 2 * (c0 * C) + 2 * (B * C) := by
    rw [hS]; exact int_add3_sq c0 B C
  have hB_diff : (c1 - c2) * (c1 - c2) = 2 * (c1 * c1 + c2 * c2) - B * B := by
    have h1 := int_sub_sq c1 c2
    have h2 := int_add_sq c1 c2
    change (c1 - c2) * (c1 - c2) = 2 * (c1 * c1 + c2 * c2) - (c1 + c2) * (c1 + c2)
    omega
  have hC_diff :
      (c3 - c4) * (c3 - c4) + (c3 - c5) * (c3 - c5) + (c3 - c6) * (c3 - c6) +
      (c4 - c5) * (c4 - c5) + (c4 - c6) * (c4 - c6) + (c5 - c6) * (c5 - c6) =
        4 * (c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6) - C * C := by
    have s34 := int_sub_sq c3 c4; have s35 := int_sub_sq c3 c5; have s36 := int_sub_sq c3 c6
    have s45 := int_sub_sq c4 c5; have s46 := int_sub_sq c4 c6; have s56 := int_sub_sq c5 c6
    have hC2 : C * C =
        c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6 +
        2 * (c3 * c4) + 2 * (c3 * c5) + 2 * (c3 * c6) +
        2 * (c4 * c5) + 2 * (c4 * c6) + 2 * (c5 * c6) := by
      have h34 := int_add_sq c3 c4
      have h56 := int_add_sq c5 c6
      have h_all := int_add_sq (c3 + c4) (c5 + c6)
      have h_cr : (c3 + c4) * (c5 + c6) = c3 * c5 + c3 * c6 + c4 * c5 + c4 * c6 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have hCeq : C = (c3 + c4) + (c5 + c6) := by omega
      rw [hCeq, h_all, h34, h56, h_cr]; omega
    omega
  have hT1 : (3 * c0 + B + C) * (3 * c0 + B + C) =
      9 * (c0 * c0) + B * B + C * C + 6 * (c0 * B) + 6 * (c0 * C) + 2 * (B * C) := by
    have h := int_add3_sq (3 * c0) B C
    have h9 : (3 * c0) * (3 * c0) = 9 * (c0 * c0) := by
      rw [Int.mul_assoc 3 c0 (3 * c0), ← Int.mul_assoc c0 3 c0, Int.mul_comm c0 3,
          Int.mul_assoc 3 c0 c0, ← Int.mul_assoc 3 3 (c0 * c0)]
      omega
    have h3B : (3 * c0) * B = 3 * (c0 * B) := Int.mul_assoc 3 c0 B
    have h3C : (3 * c0) * C = 3 * (c0 * C) := Int.mul_assoc 3 c0 C
    rw [h9, h3B, h3C] at h
    omega
  have hT2 : (5 * B - 4 * C) * (5 * B - 4 * C) =
      25 * (B * B) - 40 * (B * C) + 16 * (C * C) := by
    have h := int_sub_sq (5 * B) (4 * C)
    have h25 : (5 * B) * (5 * B) = 25 * (B * B) := by
      rw [Int.mul_assoc 5 B (5 * B), ← Int.mul_assoc B 5 B, Int.mul_comm B 5,
          Int.mul_assoc 5 B B, ← Int.mul_assoc 5 5 (B * B)]
      omega
    have h16 : (4 * C) * (4 * C) = 16 * (C * C) := by
      rw [Int.mul_assoc 4 C (4 * C), ← Int.mul_assoc C 4 C, Int.mul_comm C 4,
          Int.mul_assoc 4 C C, ← Int.mul_assoc 4 4 (C * C)]
      omega
    have h20 : (5 * B) * (4 * C) = 20 * (B * C) := by
      rw [Int.mul_assoc 5 B (4 * C), ← Int.mul_assoc B 4 C, Int.mul_comm B 4,
          Int.mul_assoc 4 B C, ← Int.mul_assoc 5 4 (B * C)]
      omega
    rw [h25, h16, h20] at h
    omega
  change
    30 * (2 * (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6) +
          (c0 + c1 + c2 + c3 + c4 + c5 + c6) * (c0 + c1 + c2 + c3 + c4 + c5 + c6) -
          4 * (B * C)) =
      30 * ((c1 - c2) * (c1 - c2)) +
      15 * ((c3 - c4) * (c3 - c4) + (c3 - c5) * (c3 - c5) + (c3 - c6) * (c3 - c6) +
            (c4 - c5) * (c4 - c5) + (c4 - c6) * (c4 - c6) + (c5 - c6) * (c5 - c6)) +
      10 * ((3 * c0 + B + C) * (3 * c0 + B + C)) +
      2 * ((5 * B - 4 * C) * (5 * B - 4 * C)) +
      3 * (C * C)
  rw [hS2, hB_diff, hC_diff, hT1, hT2]
  omega

/-- Exact 10-square sum-of-squares decomposition proving `X_7` is positive semidefinite
    universally over `Z^7` (zero eigenvalues, zero real numbers; Repaired v2, Fix L5). -/
theorem x7_30_sos_identity (c : Fin 7 -> Int) :
    let c0 := c ⟨0, by decide⟩
    let c1 := c ⟨1, by decide⟩
    let c2 := c ⟨2, by decide⟩
    let c3 := c ⟨3, by decide⟩
    let c4 := c ⟨4, by decide⟩
    let c5 := c ⟨5, by decide⟩
    let c6 := c ⟨6, by decide⟩
    let B := c1 + c2
    let C := c3 + c4 + c5 + c6
    30 * quadForm 7 x7Scaled c =
      30 * ((c1 - c2) * (c1 - c2)) +
      15 * ((c3 - c4) * (c3 - c4) + (c3 - c5) * (c3 - c5) + (c3 - c6) * (c3 - c6) +
            (c4 - c5) * (c4 - c5) + (c4 - c6) * (c4 - c6) + (c5 - c6) * (c5 - c6)) +
      10 * ((3 * c0 + B + C) * (3 * c0 + B + C)) +
      2 * ((5 * B - 4 * C) * (5 * B - 4 * C)) +
      3 * (C * C) := by
  dsimp only
  rw [x7_quad_block_identity c]
  unfold sumSq7 sum7
  exact x7_30_sos_raw
    (c ⟨0, by decide⟩) (c ⟨1, by decide⟩) (c ⟨2, by decide⟩)
    (c ⟨3, by decide⟩) (c ⟨4, by decide⟩) (c ⟨5, by decide⟩) (c ⟨6, by decide⟩)

/-- Universal PSD certificate for `X_7`: `0 <= c^T (3 X_7) c` for all `c : Fin 7 -> Int`. -/
theorem x7_psd (c : Fin 7 -> Int) : 0 ≤ quadForm 7 x7Scaled c := by
  have h := x7_30_sos_identity c
  dsimp only at h
  have s0 := int_sq_nonneg (c ⟨1, by decide⟩ - c ⟨2, by decide⟩)
  have s1 := int_sq_nonneg (c ⟨3, by decide⟩ - c ⟨4, by decide⟩)
  have s2 := int_sq_nonneg (c ⟨3, by decide⟩ - c ⟨5, by decide⟩)
  have s3 := int_sq_nonneg (c ⟨3, by decide⟩ - c ⟨6, by decide⟩)
  have s4 := int_sq_nonneg (c ⟨4, by decide⟩ - c ⟨5, by decide⟩)
  have s5 := int_sq_nonneg (c ⟨4, by decide⟩ - c ⟨6, by decide⟩)
  have s6 := int_sq_nonneg (c ⟨5, by decide⟩ - c ⟨6, by decide⟩)
  have s7 := int_sq_nonneg (3 * c ⟨0, by decide⟩ + (c ⟨1, by decide⟩ + c ⟨2, by decide⟩) +
                            (c ⟨3, by decide⟩ + c ⟨4, by decide⟩ + c ⟨5, by decide⟩ + c ⟨6, by decide⟩))
  have s8 := int_sq_nonneg (5 * (c ⟨1, by decide⟩ + c ⟨2, by decide⟩) -
                            4 * (c ⟨3, by decide⟩ + c ⟨4, by decide⟩ + c ⟨5, by decide⟩ + c ⟨6, by decide⟩))
  have s9 := int_sq_nonneg (c ⟨3, by decide⟩ + c ⟨4, by decide⟩ + c ⟨5, by decide⟩ + c ⟨6, by decide⟩)
  omega

/-- Parity congruence: `sumSq7 c % 2 = sum7 c % 2`. -/
theorem sumSq7_mod2_eq (c : Fin 7 -> Int) : sumSq7 c % 2 = sum7 c % 2 := by
  unfold sumSq7 sum7
  have h0 := int_sq_mod2 (c ⟨0, by decide⟩)
  have h1 := int_sq_mod2 (c ⟨1, by decide⟩)
  have h2 := int_sq_mod2 (c ⟨2, by decide⟩)
  have h3 := int_sq_mod2 (c ⟨3, by decide⟩)
  have h4 := int_sq_mod2 (c ⟨4, by decide⟩)
  have h5 := int_sq_mod2 (c ⟨5, by decide⟩)
  have h6 := int_sq_mod2 (c ⟨6, by decide⟩)
  omega

/-- Universal Odd-Hypermetric Theorem for `X_7`:
    For EVERY `c : Fin 7 -> Int` with odd coordinate sum (`(sumFin 7 c) % 2 ≠ 0`),
    `3 <= c^T (3 X_7) c`, i.e., `c^T X_7 c >= 1` (so `X_7 in HYP_7` under eq. (3.1)!). -/
theorem x7_universal_odd_hypermetric (c : Fin 7 -> Int) (hodd : sumFin 7 c % 2 ≠ 0) :
    3 ≤ quadForm 7 x7Scaled c := by
  have hpsd := x7_psd c
  have hblk := x7_quad_block_identity c
  have hsum_eq := sum7_eq_sumFin c
  have hodd7 : sum7 c % 2 ≠ 0 := by omega
  have hsq_odd : sumSq7 c % 2 = 1 := by
    have hm := sumSq7_mod2_eq c
    omega
  have hS2_mod4 : (sum7 c * sum7 c) % 4 = 1 := int_odd_sq_mod4 (sum7 c) hodd7
  have hmod4 : quadForm 7 x7Scaled c % 4 = 3 := by omega
  omega

/-- Exact integer zero-diagonal objective `F_7* = 200 * M_5` for the seven-sign star rescue. -/
def f7StarMat (i j : Fin 7) : Int :=
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => 0
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 => 95
  | 1, 2 | 2, 1 => -25
  | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 3, 0 | 4, 0 | 5, 0 | 6, 0 => 52
  | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 2, 3 | 2, 4 | 2, 5 | 2, 6 => -30
  | 3, 1 | 4, 1 | 5, 1 | 6, 1 | 3, 2 | 4, 2 | 5, 2 | 6, 2 => -30
  | _, _ => -8

/-- Optimal cut sign vector `sigma* = (+1, -1, +1, +1, +1, +1, +1)` attaining `370`. -/
def sigmaF7Star (i : Fin 7) : Int :=
  if i.val = 1 then -1 else 1

/-- Exact value of the seven-sign star witness: `3 * <F_7*, X_7> = 1130` (i.e., `1130 / 3`). -/
theorem f7Star_x7_value : innerMat 7 f7StarMat x7Scaled = 1130 := by decide

private def f7StarCutEval (s0 s1 s2 s3 s4 s5 s6 : Int) : Int :=
  2 * (  95 * (s0 * s1) + 95 * (s0 * s2) + 52 * (s0 * s3) + 52 * (s0 * s4) + 52 * (s0 * s5) + 52 * (s0 * s6)
      + (-25) * (s1 * s2) + (-30) * (s1 * s3) + (-30) * (s1 * s4) + (-30) * (s1 * s5) + (-30) * (s1 * s6)
      + (-30) * (s2 * s3) + (-30) * (s2 * s4) + (-30) * (s2 * s5) + (-30) * (s2 * s6)
      + (-8) * (s3 * s4) + (-8) * (s3 * s5) + (-8) * (s3 * s6)
      + (-8) * (s4 * s5) + (-8) * (s4 * s6) + (-8) * (s5 * s6) )

theorem innerMat_f7Star_cut_eq (s : Fin 7 → Int) :
    innerMat 7 f7StarMat (cutMat s) =
      f7StarCutEval (s ⟨0, by decide⟩) (s ⟨1, by decide⟩) (s ⟨2, by decide⟩)
        (s ⟨3, by decide⟩) (s ⟨4, by decide⟩) (s ⟨5, by decide⟩) (s ⟨6, by decide⟩) := by
  simp only [innerMat, sumFin2, sumFin_7, cutMat, f7StarCutEval]
  dsimp only [f7StarMat]
  simp only [Int.zero_mul, Int.add_zero, Int.zero_add]
  have c10 : s ⟨1, by decide⟩ * s ⟨0, by decide⟩ = s ⟨0, by decide⟩ * s ⟨1, by decide⟩ := Int.mul_comm _ _
  have c20 : s ⟨2, by decide⟩ * s ⟨0, by decide⟩ = s ⟨0, by decide⟩ * s ⟨2, by decide⟩ := Int.mul_comm _ _
  have c30 : s ⟨3, by decide⟩ * s ⟨0, by decide⟩ = s ⟨0, by decide⟩ * s ⟨3, by decide⟩ := Int.mul_comm _ _
  have c40 : s ⟨4, by decide⟩ * s ⟨0, by decide⟩ = s ⟨0, by decide⟩ * s ⟨4, by decide⟩ := Int.mul_comm _ _
  have c50 : s ⟨5, by decide⟩ * s ⟨0, by decide⟩ = s ⟨0, by decide⟩ * s ⟨5, by decide⟩ := Int.mul_comm _ _
  have c60 : s ⟨6, by decide⟩ * s ⟨0, by decide⟩ = s ⟨0, by decide⟩ * s ⟨6, by decide⟩ := Int.mul_comm _ _
  have c21 : s ⟨2, by decide⟩ * s ⟨1, by decide⟩ = s ⟨1, by decide⟩ * s ⟨2, by decide⟩ := Int.mul_comm _ _
  have c31 : s ⟨3, by decide⟩ * s ⟨1, by decide⟩ = s ⟨1, by decide⟩ * s ⟨3, by decide⟩ := Int.mul_comm _ _
  have c41 : s ⟨4, by decide⟩ * s ⟨1, by decide⟩ = s ⟨1, by decide⟩ * s ⟨4, by decide⟩ := Int.mul_comm _ _
  have c51 : s ⟨5, by decide⟩ * s ⟨1, by decide⟩ = s ⟨1, by decide⟩ * s ⟨5, by decide⟩ := Int.mul_comm _ _
  have c61 : s ⟨6, by decide⟩ * s ⟨1, by decide⟩ = s ⟨1, by decide⟩ * s ⟨6, by decide⟩ := Int.mul_comm _ _
  have c32 : s ⟨3, by decide⟩ * s ⟨2, by decide⟩ = s ⟨2, by decide⟩ * s ⟨3, by decide⟩ := Int.mul_comm _ _
  have c42 : s ⟨4, by decide⟩ * s ⟨2, by decide⟩ = s ⟨2, by decide⟩ * s ⟨4, by decide⟩ := Int.mul_comm _ _
  have c52 : s ⟨5, by decide⟩ * s ⟨2, by decide⟩ = s ⟨2, by decide⟩ * s ⟨5, by decide⟩ := Int.mul_comm _ _
  have c62 : s ⟨6, by decide⟩ * s ⟨2, by decide⟩ = s ⟨2, by decide⟩ * s ⟨6, by decide⟩ := Int.mul_comm _ _
  have c43 : s ⟨4, by decide⟩ * s ⟨3, by decide⟩ = s ⟨3, by decide⟩ * s ⟨4, by decide⟩ := Int.mul_comm _ _
  have c53 : s ⟨5, by decide⟩ * s ⟨3, by decide⟩ = s ⟨3, by decide⟩ * s ⟨5, by decide⟩ := Int.mul_comm _ _
  have c63 : s ⟨6, by decide⟩ * s ⟨3, by decide⟩ = s ⟨3, by decide⟩ * s ⟨6, by decide⟩ := Int.mul_comm _ _
  have c54 : s ⟨5, by decide⟩ * s ⟨4, by decide⟩ = s ⟨4, by decide⟩ * s ⟨5, by decide⟩ := Int.mul_comm _ _
  have c64 : s ⟨6, by decide⟩ * s ⟨4, by decide⟩ = s ⟨4, by decide⟩ * s ⟨6, by decide⟩ := Int.mul_comm _ _
  have c65 : s ⟨6, by decide⟩ * s ⟨5, by decide⟩ = s ⟨5, by decide⟩ * s ⟨6, by decide⟩ := Int.mul_comm _ _
  rw [c10, c20, c30, c40, c50, c60, c21, c31, c41, c51, c61, c32, c42, c52, c62, c43, c53, c63, c54, c64, c65]
  omega

theorem f7Star_cut_all_ok :
    checkCut7Bool (fun s0 s1 s2 s3 s4 s5 s6 => decide (f7StarCutEval s0 s1 s2 s3 s4 s5 s6 ≤ 370)) = true := by
  decide

/-- Exhaustive cut verification: `CUT(F_7*) = 370`, attained by `sigmaF7Star`. -/
theorem f7Star_cut_exact :
    innerMat 7 f7StarMat (cutMat sigmaF7Star) = 370 ∧
    (∀ m : Fin 128, innerMat 7 f7StarMat (cutMat (signVecOfMask m)) ≤ 370) := by
  refine ⟨by decide, fun m => ?_⟩
  rw [innerMat_f7Star_cut_eq]
  exact of_decide_eq_true (checkCut7Bool_sound _ f7Star_cut_all_ok _ (signVecOfMask_pm1 m))

/-! #### Explicit Rank-5 Integer Degree-4 SoS Dual Certificate `Q400` on `Fin 22` -/

/-- The 21 unordered pairs `(i, j)` with `0 <= i < j <= 6`, mapped to indices `1..21` in `Fin 22`
    (index `0` is the constant monomial `1`). -/
def pairIdx (i j : Fin 7) : Fin 22 :=
  let a := if i.val ≤ j.val then i.val else j.val
  let b := if i.val ≤ j.val then j.val else i.val
  match a, b with
  | 0, 1 => ⟨1,  by decide⟩ | 0, 2 => ⟨2,  by decide⟩ | 0, 3 => ⟨3,  by decide⟩
  | 0, 4 => ⟨4,  by decide⟩ | 0, 5 => ⟨5,  by decide⟩ | 0, 6 => ⟨6,  by decide⟩
  | 1, 2 => ⟨7,  by decide⟩ | 1, 3 => ⟨8,  by decide⟩ | 1, 4 => ⟨9,  by decide⟩
  | 1, 5 => ⟨10, by decide⟩ | 1, 6 => ⟨11, by decide⟩ | 2, 3 => ⟨12, by decide⟩
  | 2, 4 => ⟨13, by decide⟩ | 2, 5 => ⟨14, by decide⟩ | 2, 6 => ⟨15, by decide⟩
  | 3, 4 => ⟨16, by decide⟩ | 3, 5 => ⟨17, by decide⟩ | 3, 6 => ⟨18, by decide⟩
  | 4, 5 => ⟨19, by decide⟩ | 4, 6 => ⟨20, by decide⟩ | 5, 6 => ⟨21, by decide⟩
  | _, _ => ⟨0,  by decide⟩

/-- First integer Gram vector `P0 = 20 * g0` on the 22-monomial basis. -/
def p0Vec (a : Fin 22) : Int :=
  match a.val with
  | 0 => -11
  | 1 | 2 | 7 => 5
  | 3 | 4 | 5 | 6 => 4
  | _ => 0

/-- Four star-leaf integer Gram vectors `P_r = D * e_{r+3}` (`r = 0, 1, 2, 3`). -/
def pLeafVec (r : Fin 4) (a : Fin 22) : Int :=
  match a.val with
  | 0 => 2
  | 1 | 2 => -1
  | k =>
    if k = r.val + 3 then -2
    else if k = r.val + 8 then 1
    else if k = r.val + 12 then 1
    else 0

/-- Exact rank-5 integer degree-4 SoS dual matrix:
    `Q400 = P0 P0^T + 10 * (P1 P1^T + P2 P2^T + P3 P3^T + P4 P4^T)`. -/
def q400Mat (a b : Fin 22) : Int :=
  p0Vec a * p0Vec b +
  10 * (pLeafVec ⟨0, by decide⟩ a * pLeafVec ⟨0, by decide⟩ b +
        pLeafVec ⟨1, by decide⟩ a * pLeafVec ⟨1, by decide⟩ b +
        pLeafVec ⟨2, by decide⟩ a * pLeafVec ⟨2, by decide⟩ b +
        pLeafVec ⟨3, by decide⟩ a * pLeafVec ⟨3, by decide⟩ b)

/-- Universal PSD certificate for `Q400`:
    For EVERY `v : Fin 22 -> Int`, `v^T Q400 v >= 0` as an explicit sum of 5 squares. -/
theorem q400_psd (v : Fin 22 -> Int) : 0 ≤ quadForm 22 q400Mat v := by
  have hexpand : quadForm 22 q400Mat v =
      dotFin 22 p0Vec v * dotFin 22 p0Vec v +
      10 * (dotFin 22 (pLeafVec ⟨0, by decide⟩) v * dotFin 22 (pLeafVec ⟨0, by decide⟩) v +
            dotFin 22 (pLeafVec ⟨1, by decide⟩) v * dotFin 22 (pLeafVec ⟨1, by decide⟩) v +
            dotFin 22 (pLeafVec ⟨2, by decide⟩) v * dotFin 22 (pLeafVec ⟨2, by decide⟩) v +
            dotFin 22 (pLeafVec ⟨3, by decide⟩) v * dotFin 22 (pLeafVec ⟨3, by decide⟩) v) := by
    unfold q400Mat
    rw [quadForm_add, quadForm_scale, quadForm_add, quadForm_add, quadForm_add,
        quadForm_rank1, quadForm_rank1, quadForm_rank1, quadForm_rank1, quadForm_rank1]
  rw [hexpand]
  have s0 := int_sq_nonneg (dotFin 22 p0Vec v)
  have s1 := int_sq_nonneg (dotFin 22 (pLeafVec ⟨0, by decide⟩) v)
  have s2 := int_sq_nonneg (dotFin 22 (pLeafVec ⟨1, by decide⟩) v)
  have s3 := int_sq_nonneg (dotFin 22 (pLeafVec ⟨2, by decide⟩) v)
  have s4 := int_sq_nonneg (dotFin 22 (pLeafVec ⟨3, by decide⟩) v)
  omega

/-- Exact trace: `Tr(Q400) = 740 = 2 * 370`, certifying `SoS_4(F_7*) <= 370`. -/
theorem q400_trace_eq_740 : sumFin 22 (fun a => q400Mat a a) = 740 := by decide

/-- Exact M7b eq. (3.4) check on all 21 unordered pairs `j < k`:
    `Q400[0, {j,k}] + sum_{i != j,k} Q400[{i,j}, {i,k}] = -2 * F_7*[j, k]`. -/
theorem q400_eq34_all_21_pairs :
    ∀ j k : Fin 7, j.val < k.val ->
      q400Mat ⟨0, by decide⟩ (pairIdx j k) +
      sumFin 7 (fun i =>
        if i = j ∨ i = k then 0
        else q400Mat (pairIdx i j) (pairIdx i k)) =
      -2 * f7StarMat j k := by
  decide

/-- Explicit 35-element list of all strictly increasing 4-tuples in `Fin 7` (Fix L6: avoids 2,401-branch kernel check). -/
def all35Quads : List (Fin 7 × Fin 7 × Fin 7 × Fin 7) :=
  [ (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩),
    (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩),
    (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩),
    (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩),
    (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
    (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩),
    (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩),
    (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩),
    (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
    (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩),
    (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩),
    (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩),
    (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩),
    (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
    (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩),
    (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩),
    (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩),
    (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩),
    (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩),
    (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩) ]

def eq35Check (q : Fin 7 × Fin 7 × Fin 7 × Fin 7) : Bool :=
  let (i, j, k, l) := q
  (q400Mat (pairIdx i j) (pairIdx k l) +
   q400Mat (pairIdx i k) (pairIdx j l) +
   q400Mat (pairIdx i l) (pairIdx j k)) == 0

/-- Only 35 evaluations of `q400Mat` in kernel (70x fewer than `7^4 = 2401`). -/
theorem q400_eq35_list_check : all35Quads.all eq35Check = true := by decide

/-- Exhaustive membership of all strictly increasing 4-tuples in `all35Quads` (no `q400Mat` calls). -/
theorem mem_all35Quads (i j k l : Fin 7) (hij : i.val < j.val) (hjk : j.val < k.val) (hkl : k.val < l.val) :
    (i, j, k, l) ∈ all35Quads := by
  rcases fin7_eq_val i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin7_eq_val j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (try (exfalso; revert hij; decide)) <;>
  rcases fin7_eq_val k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (try (exfalso; revert hjk; decide)) <;>
  rcases fin7_eq_val l with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (try (exfalso; revert hkl; decide)) <;>
  decide

/-- Exact M7b eq. (3.5) check on all 35 unordered 4-tuples `i < j < k < l` (Repaired v2, Fix L6). -/
theorem q400_eq35_all_35_quads :
    ∀ i j k l : Fin 7, i.val < j.val -> j.val < k.val -> k.val < l.val ->
      q400Mat (pairIdx i j) (pairIdx k l) +
      q400Mat (pairIdx i k) (pairIdx j l) +
      q400Mat (pairIdx i l) (pairIdx j k) = 0 := by
  intro i j k l hij hjk hkl
  have hmem := mem_all35Quads i j k l hij hjk hkl
  have htrue : eq35Check (i, j, k, l) = true := List.all_eq_true.mp q400_eq35_list_check _ hmem
  unfold eq35Check at htrue
  exact beq_iff_eq.mp htrue

/-- Main Seven-Sign Star Separation Summary:
    `X_7` satisfies EVERY odd-parity hypermetric inequality (`c^T X_7 c >= 1`),
    `Q400` certifies `SoS_4(F_7*) = CUT(F_7*) = 370` (`Tr(Q400) = 740 = 2 * 370`, PSD,
    all 21 eq. (3.4) & all 35 eq. (3.5) exact), and `3 * 370 = 1110 < 1130 = 3 * <F_7*, X_7>`
    (exact strict separation ratio `113 / 111`). -/
theorem m7b_seven_sign_star_separation :
    (∀ c : Fin 7 -> Int, sumFin 7 c % 2 ≠ 0 -> 3 ≤ quadForm 7 x7Scaled c) ∧
    (∀ v : Fin 22 -> Int, 0 ≤ quadForm 22 q400Mat v) ∧
    sumFin 22 (fun a => q400Mat a a) = 740 ∧
    innerMat 7 f7StarMat x7Scaled = 1130 ∧
    3 * 370 < innerMat 7 f7StarMat x7Scaled := by
  refine ⟨x7_universal_odd_hypermetric, q400_psd, q400_trace_eq_740, f7Star_x7_value, ?_⟩
  rw [f7Star_x7_value]
  omega

end M7bStarErratumRescue

/-! ### Part 4: Axiom Audit (`#print axioms` — expect zero `Classical.choice`, zero `sorryAx`) -/

#print axioms M7bStarErratumRescue.sumFin_7
#print axioms M7bStarErratumRescue.int_sq_nonneg
#print axioms M7bStarErratumRescue.int_sub_sq
#print axioms M7bStarErratumRescue.int_add_sq
#print axioms M7bStarErratumRescue.int_add3_sq
#print axioms M7bStarErratumRescue.int_mul_neg_one
#print axioms M7bStarErratumRescue.int_neg_one_mul
#print axioms M7bStarErratumRescue.int_mul_three_mul
#print axioms M7bStarErratumRescue.int_sq_mod2
#print axioms M7bStarErratumRescue.int_odd_sq_mod4
#print axioms M7bStarErratumRescue.sumFin_add
#print axioms M7bStarErratumRescue.sumFin_mul_left
#print axioms M7bStarErratumRescue.sumFin_mul_right
#print axioms M7bStarErratumRescue.quadForm_rank1
#print axioms M7bStarErratumRescue.quadForm_add
#print axioms M7bStarErratumRescue.quadForm_scale
#print axioms M7bStarErratumRescue.fin7_cases
#print axioms M7bStarErratumRescue.fin7_eq_val
#print axioms M7bStarErratumRescue.z7_unit_diag
#print axioms M7bStarErratumRescue.z7_symm
#print axioms M7bStarErratumRescue.z7_refutation_e124
#print axioms M7bStarErratumRescue.z7_refutation_worst_e246
#print axioms M7bStarErratumRescue.z7_printed_objective
#print axioms M7bStarErratumRescue.innerMat_f7_eq_sym
#print axioms M7bStarErratumRescue.f7_exact_21coord_identity
#print axioms M7bStarErratumRescue.f7_sdp_tri_upper_bound
#print axioms M7bStarErratumRescue.allSign_sound
#print axioms M7bStarErratumRescue.checkCut7Bool_sound
#print axioms M7bStarErratumRescue.innerMat_f7_cut_eq
#print axioms M7bStarErratumRescue.f7_cut_all_ok
#print axioms M7bStarErratumRescue.signVecOfMask_pm1
#print axioms M7bStarErratumRescue.f7_cut_exact
#print axioms M7bStarErratumRescue.dTilde_symm
#print axioms M7bStarErratumRescue.f7_sharpened_stability_all_pairs
#print axioms M7bStarErratumRescue.x7_unit_diag
#print axioms M7bStarErratumRescue.x7_symm
#print axioms M7bStarErratumRescue.sum7_eq_sumFin
#print axioms M7bStarErratumRescue.x7_quad_raw
#print axioms M7bStarErratumRescue.x7_quad_block_identity
#print axioms M7bStarErratumRescue.x7_30_sos_raw
#print axioms M7bStarErratumRescue.x7_30_sos_identity
#print axioms M7bStarErratumRescue.x7_psd
#print axioms M7bStarErratumRescue.sumSq7_mod2_eq
#print axioms M7bStarErratumRescue.x7_universal_odd_hypermetric
#print axioms M7bStarErratumRescue.f7Star_x7_value
#print axioms M7bStarErratumRescue.innerMat_f7Star_cut_eq
#print axioms M7bStarErratumRescue.f7Star_cut_all_ok
#print axioms M7bStarErratumRescue.f7Star_cut_exact
#print axioms M7bStarErratumRescue.q400_psd
#print axioms M7bStarErratumRescue.q400_trace_eq_740
#print axioms M7bStarErratumRescue.q400_eq34_all_21_pairs
#print axioms M7bStarErratumRescue.q400_eq35_list_check
#print axioms M7bStarErratumRescue.mem_all35Quads
#print axioms M7bStarErratumRescue.q400_eq35_all_35_quads
#print axioms M7bStarErratumRescue.m7b_seven_sign_star_separation
