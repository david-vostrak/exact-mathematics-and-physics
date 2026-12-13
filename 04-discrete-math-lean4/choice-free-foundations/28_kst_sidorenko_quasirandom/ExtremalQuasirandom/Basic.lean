/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

  ExtremalQuasirandom/Basic.lean
  Choice-free, Init-only foundation for Bipartite Extremal & Quasirandom Graph Theory:
  - Finite sums over `Fin n` in `Nat` and `Int` (linearity, Fubini, monotonicity)
  - Exact finite Cauchy-Schwarz (`Nat` & `Int`), Jensen, Chebyshev, and Power-Mean (`Nat`)
  - Binomial coefficients (`choose`), factorials (`fact`), falling factorials (`fallingFact`)
  - Symmetric and simple finite graphs on `Fin n`, degrees, codegrees, matrix powers, walks, traces
-/

namespace ExtremalQuasirandom

/-! ### 1. Finite Sums over `Fin n` in `Nat` -/

def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFinNat_zero (f : Fin 0 → Nat) : sumFinNat 0 f = 0 := rfl

theorem sumFinNat_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    sumFinNat (n + 1) f = sumFinNat n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFinNat_const (n c : Nat) : sumFinNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih, Nat.succ_mul]

theorem sumFinNat_add (n : Nat) (f g : Fin n → Nat) :
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih]
    omega

theorem sumFinNat_mul_left (n c : Nat) (f : Fin n → Nat) :
    sumFinNat n (fun i => c * f i) = c * sumFinNat n f := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih, Nat.mul_add]

theorem sumFinNat_mul_right (n c : Nat) (f : Fin n → Nat) :
    sumFinNat n (fun i => f i * c) = sumFinNat n f * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih, Nat.add_mul]

theorem sumFinNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinNat n f ≤ sumFinNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFinNat]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFinNat_comm (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFinNat m (fun i => sumFinNat n (fun j => f i j)) =
    sumFinNat n (fun j => sumFinNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinNat]
    symm
    have h0 : sumFinNat n (fun _ => 0) = n * 0 := sumFinNat_const n 0
    rw [h0, Nat.mul_zero]
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFinNat_add]

theorem sumFinNat_mul_sumFinNat (m n : Nat) (f : Fin m → Nat) (g : Fin n → Nat) :
    sumFinNat m f * sumFinNat n g =
    sumFinNat m (fun i => sumFinNat n (fun j => f i * g j)) := by
  induction m with
  | zero => simp [sumFinNat]
  | succ m ih =>
    simp only [sumFinNat]
    rw [Nat.add_mul, ih, sumFinNat_mul_left]

theorem sumFinNat_single_le {n : Nat} (f : Fin n → Nat) (k : Fin n) :
    f k ≤ sumFinNat n f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFinNat]
    refine Fin.lastCases ?_ ?_ k
    · exact Nat.le_add_left _ _
    · intro j
      exact Nat.le_trans (ih (fun i => f i.castSucc) j) (Nat.le_add_right _ _)

theorem sumFinNat_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    sumFinNat n f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [sumFinNat]
    constructor
    · intro h i
      have h1 : sumFinNat n (fun j => f j.castSucc) = 0 := by omega
      have h2 : f (Fin.last n) = 0 := by omega
      exact Fin.lastCases h2 (fun j => (ih (fun j => f j.castSucc)).mp h1 j) i
    · intro h
      have h1 : sumFinNat n (fun j => f j.castSucc) = 0 :=
        (ih (fun j => f j.castSucc)).mpr (fun j => h j.castSucc)
      rw [h1, h (Fin.last n)]

theorem sumFinNat_sub_le (n : Nat) (f g : Fin n → Nat) :
    sumFinNat n f - sumFinNat n g ≤ sumFinNat n (fun i => f i - g i) := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih =>
    simp only [sumFinNat]
    have h := ih (fun i => f i.castSucc) (fun i => g i.castSucc)
    omega

/-! ### 2. Counting Predicates over `Fin n` -/

def countFin (n : Nat) (p : Fin n → Bool) : Nat :=
  sumFinNat n (fun i => if p i then 1 else 0)

theorem countFin_le (n : Nat) (p : Fin n → Bool) : countFin n p ≤ n := by
  unfold countFin
  have h1 : sumFinNat n (fun i => if p i then 1 else 0) ≤ sumFinNat n (fun _ => 1) :=
    sumFinNat_le (fun i => by cases p i <;> decide)
  rw [sumFinNat_const, Nat.mul_one] at h1
  exact h1

/-! ### 3. Finite Sums over `Fin n` in `Int` -/

def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFinInt_zero (f : Fin 0 → Int) : sumFinInt 0 f = 0 := rfl

theorem sumFinInt_succ (n : Nat) (f : Fin (n + 1) → Int) :
    sumFinInt (n + 1) f = sumFinInt n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFinInt_const (n : Nat) (c : Int) : sumFinInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih]
    have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.natCast_succ n
    rw [hn, Int.add_mul, Int.one_mul]

theorem sumFinInt_add (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih]
    omega

theorem sumFinInt_neg (n : Nat) (f : Fin n → Int) :
    sumFinInt n (fun i => -f i) = -sumFinInt n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih]
    omega

theorem sumFinInt_sub (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i - g i) = sumFinInt n f - sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih]
    omega

theorem sumFinInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih, Int.mul_add]

theorem sumFinInt_mul_right (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => f i * c) = sumFinInt n f * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih, Int.add_mul]

theorem sumFinInt_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFinInt n f ≤ sumFinInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFinInt]
    exact Int.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFinInt_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinInt n f := by
  have h0 : sumFinInt n (fun _ => (0 : Int)) = 0 := by
    rw [sumFinInt_const, Int.mul_zero]
  rw [← h0]
  exact sumFinInt_le h

theorem sumFinInt_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFinInt m (fun i => sumFinInt n (fun j => f i j)) =
    sumFinInt n (fun j => sumFinInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinInt]
    symm
    rw [sumFinInt_const, Int.mul_zero]
  | succ m ih =>
    simp only [sumFinInt]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFinInt_add]

theorem sumFinInt_mul_sumFinInt (m n : Nat) (f : Fin m → Int) (g : Fin n → Int) :
    sumFinInt m f * sumFinInt n g =
    sumFinInt m (fun i => sumFinInt n (fun j => f i * g j)) := by
  induction m with
  | zero => simp [sumFinInt]
  | succ m ih =>
    simp only [sumFinInt]
    rw [Int.add_mul, ih, sumFinInt_mul_left]

theorem sumFinInt_ofNat (n : Nat) (f : Fin n → Nat) :
    sumFinInt n (fun i => (f i : Int)) = (sumFinNat n f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt, sumFinNat]
    rw [ih, Int.natCast_add]

/-! ### 4. Exact Finite Cauchy-Schwarz, Chebyshev, and Power-Mean Inequalities -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    rw [← h2]
    exact Int.mul_nonneg h1 h1

/-- Exact Lagrange identity in `Int`:
    `2 * ((∑ a_i^2)(∑ b_j^2) - (∑ a_i b_i)^2) = ∑_i ∑_j (a_i b_j - a_j b_i)^2`. -/
theorem lagrange_identity_int (n : Nat) (a b : Fin n → Int) :
    sumFinInt n (fun i => sumFinInt n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
    2 * (sumFinInt n (fun i => a i * a i) * sumFinInt n (fun j => b j * b j) -
         sumFinInt n (fun i => a i * b i) * sumFinInt n (fun j => a j * b j)) := by
  have hexp : ∀ i j : Fin n,
      (a i * b j - a j * b i) * (a i * b j - a j * b i) =
      (a i * a i) * (b j * b j) + (b i * b i) * (a j * a j) - 2 * ((a i * b i) * (a j * b j)) := by
    intro i j
    have h1 : (a i * b j - a j * b i) * (a i * b j - a j * b i) =
              (a i * b j) * (a i * b j) - (a i * b j) * (a j * b i) -
              ((a j * b i) * (a i * b j) - (a j * b i) * (a j * b i)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h2 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (b j) (a i) (b j)]
    have h3 : (a j * b i) * (a j * b i) = (b i * b i) * (a j * a j) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_comm (a j) (b i * (a j * b i))]
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (a j) (b i) (a j)]
    have h4 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (b j) (a j) (b i)]
      rw [Int.mul_comm (b j) (b i)]
      rw [Int.mul_left_comm (a j) (b i) (b j)]
    have h5 : (a j * b i) * (a i * b j) = (a i * b i) * (a j * b j) := by
      rw [Int.mul_comm (a j * b i) (a i * b j), h4]
    rw [h1, h2, h3, h4, h5]
    omega
  rw [sumFinInt_congr (fun i => sumFinInt_congr (fun j => hexp i j))]
  simp only [sumFinInt_sub, sumFinInt_add]
  have h1 : sumFinInt n (fun i => sumFinInt n (fun j => (a i * a i) * (b j * b j))) =
            sumFinInt n (fun i => a i * a i) * sumFinInt n (fun j => b j * b j) :=
    (sumFinInt_mul_sumFinInt n n (fun i => a i * a i) (fun j => b j * b j)).symm
  have h2 : sumFinInt n (fun i => sumFinInt n (fun j => (b i * b i) * (a j * a j))) =
            sumFinInt n (fun i => a i * a i) * sumFinInt n (fun j => b j * b j) := by
    rw [← sumFinInt_mul_sumFinInt n n (fun i => b i * b i) (fun j => a j * a j), Int.mul_comm]
  have h3 : sumFinInt n (fun i => sumFinInt n (fun j => 2 * ((a i * b i) * (a j * b j)))) =
            2 * (sumFinInt n (fun i => a i * b i) * sumFinInt n (fun j => a j * b j)) := by
    rw [sumFinInt_congr (fun i => sumFinInt_mul_left n 2 (fun j => (a i * b i) * (a j * b j)))]
    rw [sumFinInt_mul_left]
    rw [← sumFinInt_mul_sumFinInt n n (fun i => a i * b i) (fun j => a j * b j)]
  rw [h1, h2, h3]
  omega

/-- Universal finite Cauchy-Schwarz inequality over `Int`. -/
theorem cauchy_schwarz_int (n : Nat) (a b : Fin n → Int) :
    sumFinInt n (fun i => a i * b i) * sumFinInt n (fun i => a i * b i) ≤
    sumFinInt n (fun i => a i * a i) * sumFinInt n (fun i => b i * b i) := by
  have hnn : 0 ≤ sumFinInt n (fun i => sumFinInt n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    sumFinInt_nonneg (fun i => sumFinInt_nonneg (fun j => int_sq_nonneg _))
  rw [lagrange_identity_int] at hnn
  omega

/-- Universal finite Cauchy-Schwarz inequality over `Nat`. -/
theorem cauchy_schwarz_nat (n : Nat) (a b : Fin n → Nat) :
    sumFinNat n (fun i => a i * b i) * sumFinNat n (fun i => a i * b i) ≤
    sumFinNat n (fun i => a i * a i) * sumFinNat n (fun i => b i * b i) := by
  have h := cauchy_schwarz_int n (fun i => (a i : Int)) (fun i => (b i : Int))
  have h1 : sumFinInt n (fun i => (a i : Int) * (b i : Int)) =
            (sumFinNat n (fun i => a i * b i) : Int) := by
    rw [← sumFinInt_ofNat]
    exact sumFinInt_congr (fun i => (Int.natCast_mul (a i) (b i)).symm)
  have h2 : sumFinInt n (fun i => (a i : Int) * (a i : Int)) =
            (sumFinNat n (fun i => a i * a i) : Int) := by
    rw [← sumFinInt_ofNat]
    exact sumFinInt_congr (fun i => (Int.natCast_mul (a i) (a i)).symm)
  have h3 : sumFinInt n (fun i => (b i : Int) * (b i : Int)) =
            (sumFinNat n (fun i => b i * b i) : Int) := by
    rw [← sumFinInt_ofNat]
    exact sumFinInt_congr (fun i => (Int.natCast_mul (b i) (b i)).symm)
  rw [h1, h2, h3] at h
  rw [← Int.natCast_mul, ← Int.natCast_mul] at h
  exact Int.ofNat_le.mp h

/-- Finite Jensen / quadratic mean inequality over `Nat`: `(∑ a_i)^2 ≤ n * ∑ a_i^2`. -/
theorem sum_sq_ge_sq_sum_nat (n : Nat) (a : Fin n → Nat) :
    sumFinNat n a * sumFinNat n a ≤ n * sumFinNat n (fun i => a i * a i) := by
  have h := cauchy_schwarz_nat n (fun _ => 1) a
  have h1 : sumFinNat n (fun i => 1 * a i) = sumFinNat n a :=
    sumFinNat_congr (fun i => Nat.one_mul (a i))
  have h2 : sumFinNat n (fun _ => 1 * 1) = n := by
    rw [sumFinNat_const, Nat.mul_one]
  rw [h1, h2] at h
  exact h

/-- Chebyshev identity in `Int` for monotone pairs `f, g`. -/
theorem chebyshev_nat (n : Nat) (f g : Fin n → Nat)
    (hmono : ∀ i j : Fin n, ((f i : Int) - (f j : Int)) * ((g i : Int) - (g j : Int)) ≥ 0) :
    sumFinNat n f * sumFinNat n g ≤ n * sumFinNat n (fun i => f i * g i) := by
  have hnn : 0 ≤ sumFinInt n (fun i => sumFinInt n (fun j =>
      ((f i : Int) - (f j : Int)) * ((g i : Int) - (g j : Int)))) :=
    sumFinInt_nonneg (fun i => sumFinInt_nonneg (fun j => hmono i j))
  have hexp : ∀ i j : Fin n,
      ((f i : Int) - (f j : Int)) * ((g i : Int) - (g j : Int)) =
      (f i : Int) * (g i : Int) + (f j : Int) * (g j : Int) -
      (f i : Int) * (g j : Int) - (f j : Int) * (g i : Int) := by
    intro i j
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [sumFinInt_congr (fun i => sumFinInt_congr (fun j => hexp i j))] at hnn
  simp only [sumFinInt_sub, sumFinInt_add] at hnn
  have hA : sumFinInt n (fun i => sumFinInt n (fun _ => (f i : Int) * (g i : Int))) =
            (n : Int) * sumFinInt n (fun i => (f i : Int) * (g i : Int)) := by
    rw [sumFinInt_congr (fun i => sumFinInt_const n ((f i : Int) * (g i : Int)))]
    rw [sumFinInt_mul_left]
  have hB : sumFinInt n (fun _ => sumFinInt n (fun j => (f j : Int) * (g j : Int))) =
            (n : Int) * sumFinInt n (fun j => (f j : Int) * (g j : Int)) :=
    sumFinInt_const n _
  have hC : sumFinInt n (fun i => sumFinInt n (fun j => (f i : Int) * (g j : Int))) =
            sumFinInt n (fun i => (f i : Int)) * sumFinInt n (fun j => (g j : Int)) :=
    (sumFinInt_mul_sumFinInt n n (fun i => (f i : Int)) (fun j => (g j : Int))).symm
  have hD : sumFinInt n (fun i => sumFinInt n (fun j => (f j : Int) * (g i : Int))) =
            sumFinInt n (fun i => (f i : Int)) * sumFinInt n (fun j => (g j : Int)) := by
    rw [sumFinInt_comm]
    exact (sumFinInt_mul_sumFinInt n n (fun j => (f j : Int)) (fun i => (g i : Int))).symm
  rw [hA, hB, hC, hD] at hnn
  have hfg : sumFinInt n (fun i => (f i : Int) * (g i : Int)) =
             (sumFinNat n (fun i => f i * g i) : Int) := by
    rw [← sumFinInt_ofNat]
    exact sumFinInt_congr (fun i => (Int.natCast_mul (f i) (g i)).symm)
  rw [hfg, sumFinInt_ofNat, sumFinInt_ofNat] at hnn
  have hle : (sumFinNat n f : Int) * (sumFinNat n g : Int) ≤
             (n : Int) * (sumFinNat n (fun i => f i * g i) : Int) := by omega
  rw [← Int.natCast_mul, ← Int.natCast_mul] at hle
  exact Int.ofNat_le.mp hle

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem nat_chebyshev_pow_term (a b k : Nat) :
    ((a : Int) - (b : Int)) * (((a ^ k : Nat) : Int) - ((b ^ k : Nat) : Int)) ≥ 0 := by
  cases Nat.le_total a b with
  | inl hab =>
    have hpk : a ^ k ≤ b ^ k := nat_pow_le_pow_left hab k
    have h1 : 0 ≤ (b : Int) - (a : Int) := by omega
    have h2 : 0 ≤ ((b ^ k : Nat) : Int) - ((a ^ k : Nat) : Int) := by omega
    have h3 : ((a : Int) - (b : Int)) * (((a ^ k : Nat) : Int) - ((b ^ k : Nat) : Int)) =
              ((b : Int) - (a : Int)) * (((b ^ k : Nat) : Int) - ((a ^ k : Nat) : Int)) := by
      have : (a : Int) - (b : Int) = -((b : Int) - (a : Int)) := by omega
      have : ((a ^ k : Nat) : Int) - ((b ^ k : Nat) : Int) =
             -(((b ^ k : Nat) : Int) - ((a ^ k : Nat) : Int)) := by omega
      rw [‹(a : Int) - (b : Int) = _›, ‹((a ^ k : Nat) : Int) - _ = _›, Int.neg_mul_neg]
    rw [h3]
    exact Int.mul_nonneg h1 h2
  | inr hba =>
    have hpk : b ^ k ≤ a ^ k := nat_pow_le_pow_left hba k
    have h1 : 0 ≤ (a : Int) - (b : Int) := by omega
    have h2 : 0 ≤ ((a ^ k : Nat) : Int) - ((b ^ k : Nat) : Int) := by omega
    exact Int.mul_nonneg h1 h2

/-- Universal Discrete Power-Mean Inequality over `Nat` (for ALL `n, k >= 1`, zero reals):
    `(∑_i a_i)^k ≤ n^(k-1) * ∑_i a_i^k`. -/
theorem power_mean_nat (n : Nat) (a : Fin n → Nat) :
    ∀ k : Nat, 1 ≤ k → (sumFinNat n a) ^ k ≤ n ^ (k - 1) * sumFinNat n (fun i => (a i) ^ k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul]
      rw [Nat.pow_one]
      have h1 : sumFinNat n (fun i => a i ^ 1) = sumFinNat n a :=
        sumFinNat_congr (fun i => Nat.pow_one (a i))
      rw [h1]
      exact Nat.le_refl _
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hih := ih hk1
      have hcheb : sumFinNat n (fun i => (a i) ^ (k + 1)) * sumFinNat n a ≤
                   n * sumFinNat n (fun i => (a i) ^ (k + 1) * a i) := by
        have h := chebyshev_nat n a (fun i => (a i) ^ (k + 1)) (fun i j => nat_chebyshev_pow_term (a i) (a j) (k + 1))
        rw [Nat.mul_comm (sumFinNat n a)] at h
        have hcongr : sumFinNat n (fun i => a i * (a i) ^ (k + 1)) =
                      sumFinNat n (fun i => (a i) ^ (k + 1) * a i) :=
          sumFinNat_congr (fun i => Nat.mul_comm _ _)
        rw [hcongr] at h
        exact h
      calc (sumFinNat n a) ^ (k + 2)
          = (sumFinNat n a) ^ (k + 1) * sumFinNat n a := Nat.pow_succ _ _
        _ ≤ (n ^ k * sumFinNat n (fun i => (a i) ^ (k + 1))) * sumFinNat n a :=
            Nat.mul_le_mul_right _ hih
        _ = n ^ k * (sumFinNat n (fun i => (a i) ^ (k + 1)) * sumFinNat n a) :=
            Nat.mul_assoc _ _ _
        _ ≤ n ^ k * (n * sumFinNat n (fun i => (a i) ^ (k + 1) * a i)) :=
            Nat.mul_le_mul_left _ hcheb
        _ = (n ^ k * n) * sumFinNat n (fun i => (a i) ^ (k + 2)) := by
            rw [Nat.mul_assoc]
            rw [sumFinNat_congr (fun i => (Nat.pow_succ (a i) (k + 1)).symm)]
        _ = n ^ (k + 1) * sumFinNat n (fun i => (a i) ^ (k + 2)) := by
            rw [Nat.pow_succ]

/-- Monotonicity cancellation of positive `Nat` powers: `a^k ≤ b^k → k ≥ 1 → a ≤ b`. -/
theorem nat_le_of_pow_le_pow {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    cases Nat.eq_or_lt_of_le hba with
    | inl heq => exact heq ▸ Nat.le_refl a
    | inr hlt =>
      exfalso
      have hstrict : ∀ m : Nat, 1 ≤ m → b ^ m < a ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero => simpa using hlt
          | succ m =>
            rw [Nat.pow_succ, Nat.pow_succ]
            have h1 := ihm (Nat.succ_le_succ (Nat.zero_le m))
            have hpos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le b) hlt
            have hle1 : b ^ (m + 1) * b ≤ b ^ (m + 1) * a := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
            have hlt2 : b ^ (m + 1) * a < a ^ (m + 1) * a := Nat.mul_lt_mul_of_pos_right h1 hpos
            exact Nat.lt_of_le_of_lt hle1 hlt2
      exact Nat.not_lt_of_ge h (hstrict k hk)

/-! ### 5. Binomial Coefficients, Factorials, and Falling Factorials -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def fallingFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => fallingFact n k * (n - k)

theorem fact_pos (k : Nat) : 0 < fact k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, choose_zero_right, ih]
    omega

theorem choose_two_right (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, choose_one_right, Nat.mul_add]
    rw [ih]
    cases n with
    | zero => rfl
    | succ m =>
      have hs1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      have hs2 : m + 1 + 1 - 1 = m + 1 := Nat.add_sub_cancel (m + 1) 1
      rw [hs1, hs2]
      calc 2 * (m + 1) + (m + 1) * m
          = (m + 1) * 2 + (m + 1) * m := by rw [Nat.mul_comm 2 (m + 1)]
        _ = (m + 1) * (2 + m) := (Nat.mul_add (m + 1) 2 m).symm
        _ = (m + 1) * (m + 1 + 1) := by congr 1; omega
        _ = (m + 1 + 1) * (m + 1) := Nat.mul_comm _ _

theorem fallingFact_succ_left (n k : Nat) :
    fallingFact (n + 1) (k + 1) = (n + 1) * fallingFact n k := by
  induction k with
  | zero => simp [fallingFact]
  | succ k ih =>
    calc fallingFact (n + 1) (k + 1 + 1)
        = fallingFact (n + 1) (k + 1) * (n + 1 - (k + 1)) := rfl
      _ = ((n + 1) * fallingFact n k) * (n - k) := by rw [ih, Nat.succ_sub_succ]
      _ = (n + 1) * (fallingFact n k * (n - k)) := Nat.mul_assoc _ _ _
      _ = (n + 1) * fallingFact n (k + 1) := rfl

theorem choose_mul_fact (n k : Nat) : choose n k * fact k = fallingFact n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [choose, Nat.zero_mul, fallingFact, Nat.zero_sub, Nat.mul_zero]
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [choose, Nat.add_mul]
      have h1 : choose n k * fact (k + 1) = (k + 1) * fallingFact n k := by
        simp only [fact]
        rw [Nat.mul_left_comm, ih k]
      have h2 : choose n (k + 1) * fact (k + 1) = fallingFact n (k + 1) := ih (k + 1)
      rw [h1, h2, fallingFact, fallingFact_succ_left]
      cases Nat.le_total k n with
      | inl hkn =>
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [Nat.mul_comm (fallingFact n k) (n - k), ← Nat.add_mul, hsum]
      | inr hnk =>
        have hzero : fallingFact n k = 0 ∨ k = n := by
          cases Nat.eq_or_lt_of_le hnk with
          | inl heq => exact Or.inr heq.symm
          | inr hlt =>
            left
            have hff0 : ∀ a b : Nat, a < b → fallingFact a b = 0 := by
              intro a b hab
              induction b with
              | zero => omega
              | succ b ihb =>
                simp only [fallingFact]
                cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with
                | inl heq => rw [heq, Nat.sub_self, Nat.mul_zero]
                | inr hlt2 => rw [ihb hlt2, Nat.zero_mul]
            exact hff0 n k hlt
        cases hzero with
        | inl h0 => simp [h0]
        | inr heq => subst heq; simp [Nat.sub_self]

theorem fallingFact_le_pow (n k : Nat) : fallingFact n k ≤ n ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [fallingFact, Nat.pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le n k)

theorem sub_pow_le_fallingFact (d s : Nat) (hs : 1 ≤ s) :
    (d - (s - 1)) ^ s ≤ fallingFact d s := by
  have hgen : ∀ k : Nat, k ≤ s → (d - (s - 1)) ^ k ≤ fallingFact d k := by
    intro k hks
    induction k with
    | zero => exact Nat.le_refl 1
    | succ k ih =>
      simp only [Nat.pow_succ, fallingFact]
      have hk1 : k ≤ s := Nat.le_of_succ_le hks
      have hk2 : d - (s - 1) ≤ d - k := Nat.sub_le_sub_left (by omega) d
      exact Nat.mul_le_mul (ih hk1) hk2
  exact hgen s (Nat.le_refl s)

/-! ### 6. Symmetric and Simple Finite Graphs, Degrees, Codegrees, Matrix Powers, Traces -/

structure SymGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u

structure SimpleGraph (n : Nat) extends SymGraph n where
  loopless : ∀ v, adj v v = false

def SymGraph.deg {n : Nat} (G : SymGraph n) (v : Fin n) : Nat :=
  countFin n (fun u => G.adj v u)

def SymGraph.twiceEdges {n : Nat} (G : SymGraph n) : Nat :=
  sumFinNat n (fun v => G.deg v)

def SymGraph.codeg {n : Nat} (G : SymGraph n) (u v : Fin n) : Nat :=
  countFin n (fun w => G.adj u w && G.adj w v)

def SymGraph.adjNat {n : Nat} (G : SymGraph n) (u v : Fin n) : Nat :=
  if G.adj u v then 1 else 0

def SymGraph.adjInt {n : Nat} (G : SymGraph n) (u v : Fin n) : Int :=
  if G.adj u v then 1 else 0

theorem SymGraph.deg_eq_sum_adjNat {n : Nat} (G : SymGraph n) (v : Fin n) :
    G.deg v = sumFinNat n (fun u => G.adjNat v u) := rfl

theorem SymGraph.codeg_eq_sum_mul {n : Nat} (G : SymGraph n) (u v : Fin n) :
    G.codeg u v = sumFinNat n (fun w => G.adjNat u w * G.adjNat w v) := by
  unfold codeg countFin adjNat
  refine sumFinNat_congr (fun w => ?_)
  have h : ∀ a b : Bool, (if (a && b) = true then 1 else 0) = (if a = true then 1 else 0) * (if b = true then 1 else 0) := by
    intro a b; cases a <;> cases b <;> rfl
  exact h (G.adj u w) (G.adj w v)

theorem SymGraph.codeg_symm {n : Nat} (G : SymGraph n) (u v : Fin n) :
    G.codeg u v = G.codeg v u := by
  rw [codeg_eq_sum_mul, codeg_eq_sum_mul]
  exact sumFinNat_congr (fun w => by
    unfold adjNat
    rw [G.symm u w, G.symm w v, Nat.mul_comm])

/-- Exact adjacency matrix power `(A^k)_{u,v}` in `Nat`. -/
def SymGraph.adjPow {n : Nat} (G : SymGraph n) : Nat → Fin n → Fin n → Nat
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => sumFinNat n (fun w => G.adjPow k u w * G.adjNat w v)

/-- Walk vector `(A^k 1)_u` = number of walks of length `k` starting at `u`. -/
def SymGraph.walkVec {n : Nat} (G : SymGraph n) : Nat → Fin n → Nat
  | 0, _ => 1
  | k + 1, u => sumFinNat n (fun v => G.adjNat u v * G.walkVec k v)

/-- Total number of `k`-edge walks `hom(P_k, G) = 1^T A^k 1`. -/
def SymGraph.walkCount {n : Nat} (G : SymGraph n) (k : Nat) : Nat :=
  sumFinNat n (fun u => G.walkVec k u)

/-- Exact closed-walk count `hom(C_k, G) = tr(A^k) = ∑_u (A^k)_{u,u}`. -/
def SymGraph.tracePow {n : Nat} (G : SymGraph n) (k : Nat) : Nat :=
  sumFinNat n (fun u => G.adjPow k u u)

theorem SymGraph.adjPow_zero {n : Nat} (G : SymGraph n) (u v : Fin n) :
    G.adjPow 0 u v = if u = v then 1 else 0 := rfl

theorem SymGraph.adjPow_one {n : Nat} (G : SymGraph n) (u v : Fin n) :
    G.adjPow 1 u v = G.adjNat u v := by
  simp only [adjPow]
  have hsingle : ∀ m (f : Fin m → Nat) (u0 : Fin m),
      sumFinNat m (fun w => (if u0 = w then 1 else 0) * f w) = f u0 := by
    intro m f u0
    induction m with
    | zero => exact Fin.elim0 u0
    | succ m ih =>
      simp only [sumFinNat]
      refine Fin.lastCases ?_ ?_ u0
      · have h0 : sumFinNat m (fun w => (if Fin.last m = w.castSucc then 1 else 0) * f w.castSucc) = 0 := by
          rw [sumFinNat_eq_zero_iff]
          intro w
          have hne : Fin.last m ≠ w.castSucc := by
            intro heq
            have hval := congrArg Fin.val heq
            simp only [Fin.val_last, Fin.val_castSucc] at hval
            exact Nat.ne_of_gt w.isLt hval
          simp [hne]
        rw [h0, Nat.zero_add]
        simp
      · intro j
        have hne : j.castSucc ≠ Fin.last m := by
          intro heq
          have hval := congrArg Fin.val heq
          simp only [Fin.val_last, Fin.val_castSucc] at hval
          exact Nat.ne_of_lt j.isLt hval
        have hstep : sumFinNat m (fun w => (if j.castSucc = w.castSucc then 1 else 0) * f w.castSucc) =
                     sumFinNat m (fun w => (if j = w then 1 else 0) * f w.castSucc) := by
          refine sumFinNat_congr (fun w => ?_)
          have hiff : j.castSucc = w.castSucc ↔ j = w := by
            constructor
            · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro h; exact congrArg Fin.castSucc h
          by_cases hjw : j = w
          · simp [hjw]
          · have hneq : j.castSucc ≠ w.castSucc := fun hc => hjw (hiff.mp hc)
            simp [hjw, hneq]
        rw [hstep, ih (fun w => f w.castSucc) j]
        simp [hne]
  exact hsingle n (fun w => G.adjNat w v) u

theorem SymGraph.adjPow_two {n : Nat} (G : SymGraph n) (u v : Fin n) :
    G.adjPow 2 u v = G.codeg u v := by
  show sumFinNat n (fun w => G.adjPow 1 u w * G.adjNat w v) = G.codeg u v
  rw [codeg_eq_sum_mul]
  exact sumFinNat_congr (fun w => by rw [G.adjPow_one])

theorem SymGraph.adjPow_add {n : Nat} (G : SymGraph n) (a b : Nat) (u v : Fin n) :
    G.adjPow (a + b) u v = sumFinNat n (fun w => G.adjPow a u w * G.adjPow b w v) := by
  induction b generalizing u v with
  | zero =>
    simp only [Nat.add_zero, adjPow]
    symm
    have hsingle : ∀ m (f : Fin m → Nat) (v0 : Fin m),
        sumFinNat m (fun w => f w * (if w = v0 then 1 else 0)) = f v0 := by
      intro m f v0
      induction m with
      | zero => exact Fin.elim0 v0
      | succ m ih =>
        simp only [sumFinNat]
        refine Fin.lastCases ?_ ?_ v0
        · have h0 : sumFinNat m (fun w => f w.castSucc * (if w.castSucc = Fin.last m then 1 else 0)) = 0 := by
            rw [sumFinNat_eq_zero_iff]
            intro w
            have hne : w.castSucc ≠ Fin.last m := by
              intro heq
              have hval := congrArg Fin.val heq
              simp only [Fin.val_last, Fin.val_castSucc] at hval
              exact Nat.ne_of_lt w.isLt hval
            simp [hne]
          rw [h0, Nat.zero_add]; simp
        · intro j
          have hne : Fin.last m ≠ j.castSucc := by
            intro heq
            have hval := congrArg Fin.val heq
            simp only [Fin.val_last, Fin.val_castSucc] at hval
            exact Nat.ne_of_gt j.isLt hval
          have hstep : sumFinNat m (fun w => f w.castSucc * (if w.castSucc = j.castSucc then 1 else 0)) =
                       sumFinNat m (fun w => f w.castSucc * (if w = j then 1 else 0)) := by
            refine sumFinNat_congr (fun w => ?_)
            by_cases hwj : w = j
            · simp [hwj]
            · have hneq : w.castSucc ≠ j.castSucc := fun hc => hwj (Fin.ext (by simpa using congrArg Fin.val hc))
              simp [hwj, hneq]
          rw [hstep, ih (fun w => f w.castSucc) j]
          simp [hne]
    exact hsingle n (fun w => G.adjPow a u w) v
  | succ b ih =>
    have hadd : a + (b + 1) = (a + b) + 1 := Nat.add_assoc a b 1
    rw [hadd, adjPow]
    rw [sumFinNat_congr (fun w => by rw [ih u w, ← sumFinNat_mul_right])]
    rw [sumFinNat_comm]
    refine sumFinNat_congr (fun x => ?_)
    rw [adjPow, ← sumFinNat_mul_left]
    exact sumFinNat_congr (fun w => Nat.mul_assoc _ _ _)

theorem SymGraph.adjPow_symm {n : Nat} (G : SymGraph n) (k : Nat) (u v : Fin n) :
    G.adjPow k u v = G.adjPow k v u := by
  induction k generalizing u v with
  | zero =>
    simp only [adjPow]
    by_cases h : u = v
    · subst h; rfl
    · have h' : v ≠ u := fun hc => h hc.symm
      simp [h, h']
  | succ k ih =>
    have h1 : k + 1 = 1 + k := Nat.add_comm k 1
    conv => lhs; rw [h1, adjPow_add]
    rw [adjPow]
    refine sumFinNat_congr (fun w => ?_)
    rw [adjPow_one, ih w v, Nat.mul_comm]
    unfold adjNat
    rw [G.symm u w]

theorem SymGraph.tracePow_even_eq_sum_sq {n : Nat} (G : SymGraph n) (k : Nat) :
    G.tracePow (2 * k) = sumFinNat n (fun u => sumFinNat n (fun v => G.adjPow k u v * G.adjPow k u v)) := by
  unfold tracePow
  have h2k : 2 * k = k + k := Nat.two_mul k
  rw [h2k]
  refine sumFinNat_congr (fun u => ?_)
  rw [adjPow_add]
  exact sumFinNat_congr (fun v => by rw [adjPow_symm G k v u])

theorem SymGraph.tracePow_four_eq_sum_codeg_sq {n : Nat} (G : SymGraph n) :
    G.tracePow 4 = sumFinNat n (fun u => sumFinNat n (fun v => G.codeg u v * G.codeg u v)) := by
  have h := G.tracePow_even_eq_sum_sq 2
  rw [h]
  exact sumFinNat_congr (fun u => sumFinNat_congr (fun v => by rw [G.adjPow_two]))

theorem SymGraph.walkVec_eq_sum_adjPow {n : Nat} (G : SymGraph n) (k : Nat) (u : Fin n) :
    G.walkVec k u = sumFinNat n (fun v => G.adjPow k u v) := by
  induction k generalizing u with
  | zero =>
    simp only [walkVec, adjPow]
    symm
    have hsingle : ∀ m (u0 : Fin m), sumFinNat m (fun v => if u0 = v then 1 else 0) = 1 := by
      intro m u0
      induction m with
      | zero => exact Fin.elim0 u0
      | succ m ih =>
        simp only [sumFinNat]
        refine Fin.lastCases ?_ ?_ u0
        · have h0 : sumFinNat m (fun v => if Fin.last m = v.castSucc then 1 else 0) = 0 := by
            rw [sumFinNat_eq_zero_iff]
            intro v
            have hne : Fin.last m ≠ v.castSucc := by
              intro hc; have hv := congrArg Fin.val hc; simp at hv; exact Nat.ne_of_gt v.isLt hv
            simp [hne]
          rw [h0]; simp
        · intro j
          have hne : j.castSucc ≠ Fin.last m := by
            intro hc; have hv := congrArg Fin.val hc; simp at hv; exact Nat.ne_of_lt j.isLt hv
          have hstep : sumFinNat m (fun v => if j.castSucc = v.castSucc then 1 else 0) =
                       sumFinNat m (fun v => if j = v then 1 else 0) := by
            refine sumFinNat_congr (fun v => ?_)
            by_cases hjv : j = v
            · simp [hjv]
            · have hneq : j.castSucc ≠ v.castSucc := fun hc => hjv (Fin.ext (by simpa using congrArg Fin.val hc))
              simp [hjv, hneq]
          rw [hstep, ih j]; simp [hne]
    exact hsingle n u
  | succ k ih =>
    simp only [walkVec]
    have h1 : k + 1 = 1 + k := Nat.add_comm k 1
    rw [h1]
    rw [sumFinNat_congr (fun v => by rw [ih v, ← sumFinNat_mul_left])]
    rw [sumFinNat_comm]
    refine sumFinNat_congr (fun w => ?_)
    rw [adjPow_add]
    exact sumFinNat_congr (fun v => by rw [adjPow_one])

theorem SymGraph.walkVec_one {n : Nat} (G : SymGraph n) (u : Fin n) :
    G.walkVec 1 u = G.deg u := by
  simp only [walkVec, deg_eq_sum_adjNat]
  exact sumFinNat_congr (fun v => Nat.mul_one _)

theorem SymGraph.walkCount_zero {n : Nat} (G : SymGraph n) :
    G.walkCount 0 = n := by
  simp only [walkCount, walkVec, sumFinNat_const, Nat.mul_one]

theorem SymGraph.walkCount_one {n : Nat} (G : SymGraph n) :
    G.walkCount 1 = G.twiceEdges := by
  unfold walkCount twiceEdges
  exact sumFinNat_congr (fun u => G.walkVec_one u)

theorem SymGraph.walkCount_two {n : Nat} (G : SymGraph n) :
    G.walkCount 2 = sumFinNat n (fun v => G.deg v * G.deg v) := by
  unfold walkCount
  have h2 : ∀ u, G.walkVec 2 u = sumFinNat n (fun v => G.adjNat u v * G.deg v) := by
    intro u
    show sumFinNat n (fun v => G.adjNat u v * G.walkVec 1 v) = _
    exact sumFinNat_congr (fun v => by rw [G.walkVec_one])
  rw [sumFinNat_congr h2, sumFinNat_comm]
  refine sumFinNat_congr (fun v => ?_)
  rw [sumFinNat_mul_right, deg_eq_sum_adjNat]
  have hsym : sumFinNat n (fun u => G.adjNat u v) = sumFinNat n (fun u => G.adjNat v u) :=
    sumFinNat_congr (fun u => by unfold adjNat; rw [G.symm u v])
  rw [hsym]

theorem SymGraph.walkCount_three {n : Nat} (G : SymGraph n) :
    G.walkCount 3 = sumFinNat n (fun u => sumFinNat n (fun v => G.adjNat u v * G.deg u * G.deg v)) := by
  unfold walkCount
  have h2 : ∀ v, G.walkVec 2 v = sumFinNat n (fun w => G.adjNat v w * G.deg w) := by
    intro v
    show sumFinNat n (fun w => G.adjNat v w * G.walkVec 1 w) = _
    exact sumFinNat_congr (fun w => by rw [G.walkVec_one])
  have h3 : ∀ u, G.walkVec 3 u = sumFinNat n (fun v => G.adjNat u v * sumFinNat n (fun w => G.adjNat v w * G.deg w)) := by
    intro u
    show sumFinNat n (fun v => G.adjNat u v * G.walkVec 2 v) = _
    exact sumFinNat_congr (fun v => by rw [h2 v])
  rw [sumFinNat_congr h3]
  rw [sumFinNat_comm]
  refine sumFinNat_congr (fun v => ?_)
  rw [sumFinNat_mul_right]
  have hsym : sumFinNat n (fun u => G.adjNat u v) = G.deg v := by
    rw [deg_eq_sum_adjNat]
    exact sumFinNat_congr (fun u => by unfold adjNat; rw [G.symm u v])
  rw [hsym, ← sumFinNat_mul_left]
  refine sumFinNat_congr (fun w => ?_)
  rw [Nat.mul_left_comm, Nat.mul_assoc]

theorem SymGraph.walkCount_add {n : Nat} (G : SymGraph n) (a b : Nat) :
    G.walkCount (a + b) = sumFinNat n (fun v => G.walkVec a v * G.walkVec b v) := by
  unfold walkCount
  rw [sumFinNat_congr (fun u => G.walkVec_eq_sum_adjPow (a + b) u)]
  rw [sumFinNat_congr (fun u => sumFinNat_congr (fun w => G.adjPow_add a b u w))]
  rw [sumFinNat_congr (fun u => sumFinNat_comm n n (fun w v => G.adjPow a u v * G.adjPow b v w))]
  rw [sumFinNat_comm]
  refine sumFinNat_congr (fun v => ?_)
  rw [walkVec_eq_sum_adjPow, walkVec_eq_sum_adjPow]
  rw [sumFinNat_mul_sumFinNat]
  exact sumFinNat_congr (fun u => sumFinNat_congr (fun w => by rw [G.adjPow_symm a u v]))

theorem SymGraph.sum_codeg_eq_walkCount_two {n : Nat} (G : SymGraph n) :
    sumFinNat n (fun u => sumFinNat n (fun v => G.codeg u v)) = G.walkCount 2 := by
  rw [walkCount_two]
  rw [sumFinNat_congr (fun u => sumFinNat_congr (fun v => G.codeg_eq_sum_mul u v))]
  rw [sumFinNat_congr (fun u => sumFinNat_comm n n (fun v w => G.adjNat u w * G.adjNat w v))]
  rw [sumFinNat_comm]
  refine sumFinNat_congr (fun w => ?_)
  rw [← sumFinNat_mul_sumFinNat]
  have h1 : sumFinNat n (fun u => G.adjNat u w) = G.deg w := by
    rw [deg_eq_sum_adjNat]
    exact sumFinNat_congr (fun u => by unfold adjNat; rw [G.symm u w])
  rw [h1, ← deg_eq_sum_adjNat]

end ExtremalQuasirandom
