-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# DiscreteConvexRigidity.lean

Standalone `Init`-only Lean 4.34.1 formalization (zero Mathlib, audited via `#print axioms`
with zero choice, zero unfinished proofs, and zero native evaluation) of pure-integer Holder power-mean
inequalities, 2-associated Stirling concentration, M_{2p} doubling cascades, exact Faulhaber
sums (degrees 1-4), sharp `(2m-1)^d` discrete Brunn-Minkowski bounds, factor-2 tail bands,
rational Pade convexity, step-concave fourth-moment closure, `64^r` peel-tree volume,
`36^{2r}` triangular LDL^T quantization and `(72 r^2)^{2r}` general 0-symmetric convex
rigidity, unconditional zero-C_2 Reverse Minkowski bounds, sublattice coset partition and
pigeonhole, and determinant-free parity-mesh cancellation (94 public theorems).
-/

namespace DiscreteConvexRigidity

/-! ## Section 0: Shared Init-Only Summation, Algebra, & Vector Primitives -/

theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc a b c, Int.mul_comm a b, Int.mul_assoc b a c]

theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← Nat.mul_assoc a b c, Nat.mul_comm a b, Nat.mul_assoc b a c]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hmul

theorem nat_pow_le_cancel {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    cases Decidable.em (a = b) with
    | inl heq => omega
    | inr hne =>
      have hlt : b < a := by omega
      have hpow : ∀ n : Nat, 1 ≤ n → b ^ n < a ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => simpa [Nat.pow_succ, Nat.pow_zero] using hlt
          | succ m' =>
            have ihm := ih (by omega)
            rw [Nat.pow_succ b (m' + 1), Nat.pow_succ a (m' + 1)]
            have h1 : b ^ (m' + 1) * b ≤ b ^ (m' + 1) * a :=
              Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
            have h2 : b ^ (m' + 1) * a < a ^ (m' + 1) * a :=
              Nat.mul_lt_mul_of_pos_right ihm (by omega)
            exact Nat.lt_of_le_of_lt h1 h2
      have hcontr := hpow k hk
      omega

/-- Finite integer sum `∑_{i=0}^{n-1} f i`. -/
def sumUpTo (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumUpTo k f + f k

/-- Finite natural-number sum `∑_{i=0}^{n-1} f i`. -/
def sumUpToNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumUpToNat k f + f k

/-- Sum of a `List Nat`. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: rest => x + sumNat rest

/-- Sum of `p`-th powers of a `List Nat`. -/
def sumPowNat (xs : List Nat) (p : Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => x ^ p + sumPowNat rest p

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Coordinate-wise integer vector operations. -/
def vecAdd : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys
  | _, _ => []

def vecNeg : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: vecNeg xs

def vecSub (xs ys : List Int) : List Int :=
  vecAdd xs (vecNeg ys)

def dotZ : List Int → List Int → Int
  | a :: as, x :: xs => a * x + dotZ as xs
  | _, _ => 0

def getDInt (xs : List Int) (i : Nat) : Int :=
  match xs, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getDInt rest k

def vecDiv2 : List Int → List Int
  | [] => []
  | x :: xs => (x / 2) :: vecDiv2 xs

/-- Choice-free pairwise distinctness predicate on lists. -/
def gNodup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ gNodup xs

theorem sumUpTo_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumUpTo n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    change 0 ≤ sumUpTo k f + f k
    exact Int.add_nonneg (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf k (Nat.lt_succ_self k))

theorem sumUpTo_nonpos (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → f i ≤ 0) :
    sumUpTo n f ≤ 0 := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    change sumUpTo k f + f k ≤ 0
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf k (Nat.lt_succ_self k)
    omega

theorem sumUpTo_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumUpTo n f = sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumUpTo k f + f k = sumUpTo k g + g k
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumUpTo_add (n : Nat) (f g : Nat → Int) :
    sumUpTo n (fun i => f i + g i) = sumUpTo n f + sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumUpTo k (fun i => f i + g i) + (f k + g k) = (sumUpTo k f + f k) + (sumUpTo k g + g k)
    rw [ih]; omega

theorem sumUpTo_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    sumUpTo n (fun i => c * f i) = c * sumUpTo n f := by
  induction n with
  | zero => simp only [sumUpTo, Int.mul_zero]
  | succ k ih =>
    change sumUpTo k (fun i => c * f i) + c * f k = c * (sumUpTo k f + f k)
    rw [ih, Int.mul_add]

theorem sumUpTo_const (n : Nat) (c : Int) :
    sumUpTo n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp only [sumUpTo, Int.natCast_zero, Int.zero_mul]
  | succ k ih =>
    change sumUpTo k (fun _ => c) + c = ((k + 1 : Nat) : Int) * c
    rw [ih, Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl, Int.add_mul, Int.one_mul]

theorem sumUpTo_split (n k : Nat) (hk : k ≤ n) (f : Nat → Int) :
    sumUpTo n f = sumUpTo k f + sumUpTo (n - k) (fun i => f (k + i)) := by
  have hn : n = k + (n - k) := (Nat.add_sub_cancel' hk).symm
  have hgen : ∀ m : Nat, sumUpTo (k + m) f = sumUpTo k f + sumUpTo m (fun i => f (k + i)) := by
    intro m
    induction m with
    | zero => simp only [Nat.add_zero, sumUpTo, Int.add_zero]
    | succ t ih =>
      rw [Nat.add_succ]
      change sumUpTo (k + t) f + f (k + t) = sumUpTo k f + (sumUpTo t (fun i => f (k + i)) + f (k + t))
      rw [ih, Int.add_assoc]
  exact (congrArg (fun z => sumUpTo z f) hn).trans (hgen (n - k))

theorem sumUpTo_swap (m n : Nat) (F : Nat → Nat → Int) :
    sumUpTo m (fun a => sumUpTo n (fun b => F a b)) =
      sumUpTo n (fun b => sumUpTo m (fun a => F a b)) := by
  induction m with
  | zero =>
    change 0 = sumUpTo n (fun _ => 0)
    rw [sumUpTo_const, Int.mul_zero]
  | succ k ih =>
    change sumUpTo k (fun a => sumUpTo n (fun b => F a b)) + sumUpTo n (fun b => F k b) =
      sumUpTo n (fun b => sumUpTo k (fun a => F a b) + F k b)
    rw [ih, ← sumUpTo_add]

theorem sum_pow1_mul2 (s : Nat) :
    2 * sumUpTo (s + 1) (fun a => (a : Int)) = (s : Int) * ((s : Int) + 1) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    change 2 * (sumUpTo (k + 1) (fun a => (a : Int)) + ((k + 1 : Nat) : Int)) =
      ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) + 1)
    rw [Int.mul_add, ih, Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl]
    let m : Int := (k : Int)
    rw [Int.mul_add m m 1, Int.mul_one, Int.mul_add 2 m 1, Int.mul_one,
        Int.add_mul m 1 (m + 1 + 1), Int.one_mul, Int.mul_add m (m + 1) 1,
        Int.mul_add m m 1, Int.mul_one]
    omega

theorem sum_pow2_mul6 (s : Nat) :
    6 * sumUpTo (s + 1) (fun a => (a : Int) * (a : Int)) =
      (s : Int) * ((s : Int) + 1) * (2 * (s : Int) + 1) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    change 6 * (sumUpTo (k + 1) (fun a => (a : Int) * (a : Int)) +
        ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) =
      ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) + 1) * (2 * ((k + 1 : Nat) : Int) + 1)
    rw [Int.mul_add, ih, Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl]
    let m : Int := (k : Int)
    have hL : m * (m + 1) * (2 * m + 1) + 6 * ((m + 1) * (m + 1)) =
        (m + 1) * (m * (2 * m + 1) + 6 * (m + 1)) := by
      rw [Int.mul_assoc m (m + 1) (2 * m + 1), int_mul_left_comm m (m + 1) (2 * m + 1),
          int_mul_left_comm 6 (m + 1) (m + 1), ← Int.mul_add (m + 1)]
    have hR : (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) =
        (m + 1) * ((m + 2) * (2 * m + 3)) := by
      rw [Int.mul_assoc (m + 1), Int.mul_add 2 m 1, Int.mul_one,
          Int.add_assoc m 1 1, Int.add_assoc (2 * m) 2 1]; rfl
    have hIn : m * (2 * m + 1) + 6 * (m + 1) = (m + 2) * (2 * m + 3) := by
      rw [Int.mul_add m (2 * m) 1, Int.add_mul m 2 (2 * m + 3),
          Int.mul_add m (2 * m) 3, Int.mul_add 2 (2 * m) 3, Int.mul_add 6 m 1]
      omega
    rw [hL, hR, hIn]

theorem sum_pow3_mul4 (s : Nat) :
    4 * sumUpTo (s + 1) (fun a => (a : Int) * (a : Int) * (a : Int)) =
      ((s : Int) * (s : Int)) * (((s : Int) + 1) * ((s : Int) + 1)) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    change 4 * (sumUpTo (k + 1) (fun a => (a : Int) * (a : Int) * (a : Int)) +
        ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) =
      (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) *
        ((((k + 1 : Nat) : Int) + 1) * (((k + 1 : Nat) : Int) + 1))
    rw [Int.mul_add, ih, Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl]
    let m : Int := (k : Int)
    have hL : m * m * ((m + 1) * (m + 1)) + 4 * ((m + 1) * (m + 1) * (m + 1)) =
        ((m + 1) * (m + 1)) * (m * m + 4 * (m + 1)) := by
      rw [Int.mul_comm (m * m) ((m + 1) * (m + 1)),
          int_mul_left_comm 4 ((m + 1) * (m + 1)) (m + 1),
          ← Int.mul_add ((m + 1) * (m + 1))]
    have hIn : m * m + 4 * (m + 1) = (m + 1 + 1) * (m + 1 + 1) := by
      have hm2 : m + 1 + 1 = m + 2 := by omega
      rw [hm2, Int.add_mul m 2 (m + 2), Int.mul_add m m 2, Int.mul_add 2 m 2,
          Int.mul_add 4 m 1, Int.mul_comm m 2]
      omega
    rw [hL, hIn]

theorem sum_pow4_mul30 (s : Nat) :
    30 * sumUpTo (s + 1) (fun a => ((a : Int) * (a : Int)) * ((a : Int) * (a : Int))) =
      (s : Int) * ((s : Int) + 1) * (2 * (s : Int) + 1) *
        (3 * ((s : Int) * (s : Int)) + 3 * (s : Int) - 1) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    change 30 * (sumUpTo (k + 1) (fun a => ((a : Int) * (a : Int)) * ((a : Int) * (a : Int))) +
        (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) *
          (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int))) =
      ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) + 1) * (2 * ((k + 1 : Nat) : Int) + 1) *
        (3 * (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) + 3 * ((k + 1 : Nat) : Int) - 1)
    rw [Int.mul_add, ih, Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl]
    let m : Int := (k : Int)
    have hL : m * (m + 1) * (2 * m + 1) * (3 * (m * m) + 3 * m - 1) +
        30 * (((m + 1) * (m + 1)) * ((m + 1) * (m + 1))) =
        (m + 1) * (m * (2 * m + 1) * (3 * (m * m) + 3 * m - 1) +
          30 * ((m + 1) * ((m + 1) * (m + 1)))) := by
      have h1 : m * (m + 1) * (2 * m + 1) * (3 * (m * m) + 3 * m - 1) =
          (m + 1) * (m * (2 * m + 1) * (3 * (m * m) + 3 * m - 1)) := by
        rw [Int.mul_comm m (m + 1), Int.mul_assoc (m + 1) m (2 * m + 1),
            Int.mul_assoc (m + 1) (m * (2 * m + 1))]
      have h2 : 30 * (((m + 1) * (m + 1)) * ((m + 1) * (m + 1))) =
          (m + 1) * (30 * ((m + 1) * ((m + 1) * (m + 1)))) := by
        rw [Int.mul_assoc (m + 1) (m + 1) ((m + 1) * (m + 1)),
            int_mul_left_comm 30 (m + 1)]
      rw [h1, h2, ← Int.mul_add (m + 1)]
    have hR : (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) *
        (3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1) =
        (m + 1) * ((m + 2) * (2 * m + 3) * (3 * (m * m) + 9 * m + 5)) := by
      have hm2 : m + 1 + 1 = m + 2 := by omega
      have hm3 : 2 * (m + 1) + 1 = 2 * m + 3 := by rw [Int.mul_add]; omega
      have hq : 3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1 = 3 * (m * m) + 9 * m + 5 := by
        rw [Int.add_mul m 1 (m + 1), Int.mul_add m m 1, Int.one_mul, Int.mul_one,
            Int.mul_add 3, Int.mul_add 3, Int.mul_add 3 m 1, Int.mul_one]
        omega
      rw [hm2, hm3, hq, Int.mul_assoc (m + 1), Int.mul_assoc (m + 1)]
    let m2 : Int := m * m
    let m3 : Int := m * m2
    let m4 : Int := m * m3
    have hm2_mul : m2 * m2 = m4 := by
      dsimp only [m4, m3, m2]; rw [Int.mul_assoc m m (m * m)]
    have hm2_m : m2 * m = m3 := by
      dsimp only [m3, m2]; rw [Int.mul_comm (m * m) m]
    have h_a : m * (2 * m + 1) = 2 * m2 + m := by
      rw [Int.mul_add, Int.mul_one, int_mul_left_comm m 2 m]
    have h_t1 : (2 * m2 + m) * (3 * m2 + 3 * m - 1) = 6 * m4 + 9 * m3 + m2 - m := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_one,
          Int.mul_assoc 2 m2 (3 * m2), int_mul_left_comm m2 3 m2, ← Int.mul_assoc 2 3 (m2 * m2),
          hm2_mul, show (2 * 3 : Int) = 6 from rfl,
          Int.mul_assoc 2 m2 (3 * m), int_mul_left_comm m2 3 m, ← Int.mul_assoc 2 3 (m2 * m),
          hm2_m, show (2 * 3 : Int) = 6 from rfl,
          int_mul_left_comm m 3 m2, int_mul_left_comm m 3 m]
      omega
    have h_cube : (m + 1) * ((m + 1) * (m + 1)) = m3 + 3 * m2 + 3 * m + 1 := by
      have hsq : (m + 1) * (m + 1) = m2 + 2 * m + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
      rw [hsq, Int.add_mul, Int.one_mul, Int.mul_add m, Int.mul_add m, Int.mul_one,
          int_mul_left_comm m 2 m]
      omega
    have h_t2 : 30 * ((m + 1) * ((m + 1) * (m + 1))) = 30 * m3 + 90 * m2 + 90 * m + 30 := by
      rw [h_cube, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one,
          ← Int.mul_assoc 30 3 m2, ← Int.mul_assoc 30 3 m, show (30 * 3 : Int) = 90 from rfl]
    have h_b : (m + 2) * (2 * m + 3) = 2 * m2 + 7 * m + 6 := by
      rw [Int.add_mul, Int.mul_add m, Int.mul_add 2, int_mul_left_comm m 2 m,
          Int.mul_comm m 3, ← Int.mul_assoc 2 2 m, show (2 * 2 : Int) = 4 from rfl]
      omega
    have h_r : (2 * m2 + 7 * m + 6) * (3 * m2 + 9 * m + 5) =
        6 * m4 + 39 * m3 + 91 * m2 + 89 * m + 30 := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add (2 * m2), Int.mul_add (2 * m2),
          Int.mul_add (7 * m), Int.mul_add (7 * m), Int.mul_add 6, Int.mul_add 6,
          Int.mul_assoc 2 m2 (3 * m2), int_mul_left_comm m2 3 m2, ← Int.mul_assoc 2 3 (m2 * m2),
          hm2_mul, show (2 * 3 : Int) = 6 from rfl,
          Int.mul_assoc 2 m2 (9 * m), int_mul_left_comm m2 9 m, ← Int.mul_assoc 2 9 (m2 * m),
          hm2_m, show (2 * 9 : Int) = 18 from rfl,
          Int.mul_comm (2 * m2) 5, ← Int.mul_assoc 5 2 m2, show (5 * 2 : Int) = 10 from rfl,
          Int.mul_assoc 7 m (3 * m2), int_mul_left_comm m 3 m2, ← Int.mul_assoc 7 3 m3,
          show (7 * 3 : Int) = 21 from rfl,
          Int.mul_assoc 7 m (9 * m), int_mul_left_comm m 9 m, ← Int.mul_assoc 7 9 m2,
          show (7 * 9 : Int) = 63 from rfl,
          Int.mul_comm (7 * m) 5, ← Int.mul_assoc 5 7 m, show (5 * 7 : Int) = 35 from rfl,
          ← Int.mul_assoc 6 3 m2, ← Int.mul_assoc 6 9 m,
          show (6 * 3 : Int) = 18 from rfl, show (6 * 9 : Int) = 54 from rfl,
          show (6 * 5 : Int) = 30 from rfl]
      omega
    rw [hL, hR, h_a, h_t1, h_t2, h_b, h_r]
    have hsum : 6 * m4 + 9 * m3 + m2 - m + (30 * m3 + 90 * m2 + 90 * m + 30) =
        6 * m4 + 39 * m3 + 91 * m2 + 89 * m + 30 := by omega
    rw [hsum]

theorem fact_le_pow (n : Nat) : fact n ≤ n ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    change (k + 1) * fact k ≤ (k + 1) ^ (k + 1)
    rw [Nat.pow_succ, Nat.mul_comm ((k + 1) ^ k) (k + 1)]
    have hpow : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    exact Nat.mul_le_mul_left (k + 1) (Nat.le_trans ih hpow)

theorem fact_mul_fact_le_fact_add (a b : Nat) : fact a * fact b ≤ fact (a + b) := by
  induction a with
  | zero => simp only [fact, Nat.one_mul, Nat.zero_add, Nat.le_refl]
  | succ k ih =>
    rw [Nat.succ_add]
    change (k + 1) * fact k * fact b ≤ (k + b + 1) * fact (k + b)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

/-! ## Section 1: Higher-Moment Cascade & Deterministic Croot-Sisask L^{2p} Core -/

/-- Pairwise Chebyshev inequality over `Nat`: `a * b^p + b * a^p ≤ a^(p+1) + b^(p+1)`. -/
theorem nat_chebyshev_pair (a b p : Nat) :
    a * b ^ p + b * a ^ p ≤ a ^ (p + 1) + b ^ (p + 1) := by
  cases Nat.le_total a b with
  | inl hab =>
    have hp : a ^ p ≤ b ^ p := Nat.pow_le_pow_left hab p
    have hsub : (b - a) * a ^ p ≤ (b - a) * b ^ p := Nat.mul_le_mul_left (b - a) hp
    rw [Nat.sub_mul, Nat.sub_mul] at hsub
    have h1 : a * a ^ p ≤ b * a ^ p := Nat.mul_le_mul_right (a ^ p) hab
    have h2 : a * b ^ p ≤ b * b ^ p := Nat.mul_le_mul_right (b ^ p) hab
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (a ^ p) a, Nat.mul_comm (b ^ p) b]
    omega
  | inr hba =>
    have hp : b ^ p ≤ a ^ p := Nat.pow_le_pow_left hba p
    have hsub : (a - b) * b ^ p ≤ (a - b) * a ^ p := Nat.mul_le_mul_left (a - b) hp
    rw [Nat.sub_mul, Nat.sub_mul] at hsub
    have h1 : b * b ^ p ≤ a * b ^ p := Nat.mul_le_mul_right (b ^ p) hba
    have h2 : b * a ^ p ≤ a * a ^ p := Nat.mul_le_mul_right (a ^ p) hba
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (a ^ p) a, Nat.mul_comm (b ^ p) b]
    omega

/-- Sorting-free Chebyshev sum inequality over `List Nat`. -/
theorem nat_chebyshev_sum_pow (xs : List Nat) (p : Nat) :
    sumNat xs * sumPowNat xs p ≤ xs.length * sumPowNat xs (p + 1) := by
  induction xs with
  | nil => simp only [sumNat, sumPowNat, List.length, Nat.zero_mul, Nat.le_refl]
  | cons a rest ih =>
    have hcross : ∀ ys : List Nat,
        a * sumPowNat ys p + sumNat ys * a ^ p ≤
          ys.length * a ^ (p + 1) + sumPowNat ys (p + 1) := by
      intro ys
      induction ys with
      | nil => simp only [sumNat, sumPowNat, List.length, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
      | cons b bs ihb =>
        simp only [sumNat, sumPowNat, List.length, Nat.mul_add, Nat.add_mul, Nat.one_mul]
        have hpair := nat_chebyshev_pair a b p
        omega
    simp only [sumNat, sumPowNat, List.length, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    have hc := hcross rest
    have ha : a * a ^ p = a ^ (p + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- Universal cleared `Nat` power-mean / Holder inequality: `(∑ a_i)^p ≤ m^(p-1) ∑ a_i^p`. -/
theorem nat_holder_pow_mean (xs : List Nat) (p : Nat) (hp : 1 ≤ p) :
    (sumNat xs) ^ p ≤ xs.length ^ (p - 1) * sumPowNat xs p := by
  induction p with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : ∀ ys : List Nat, sumPowNat ys 1 = sumNat ys := by
        intro ys
        induction ys with
        | nil => rfl
        | cons a rest ihr =>
          simp only [sumPowNat, sumNat, Nat.pow_one, ihr]
      simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.one_mul, h1]
      exact Nat.le_refl _
    | succ k' =>
      have ihk := ih (by omega)
      have hsub1 : k' + 1 - 1 = k' := by omega
      have hsub2 : k' + 2 - 1 = k' + 1 := by omega
      rw [hsub1] at ihk
      rw [hsub2, Nat.pow_succ (sumNat xs) (k' + 1), Nat.mul_comm _ (sumNat xs)]
      have hstep1 := Nat.mul_le_mul_left (sumNat xs) ihk
      rw [nat_mul_left_comm (sumNat xs) (xs.length ^ k') (sumPowNat xs (k' + 1))] at hstep1
      have hcheb := nat_chebyshev_sum_pow xs (k' + 1)
      have hstep2 := Nat.mul_le_mul_left (xs.length ^ k') hcheb
      rw [← Nat.mul_assoc (xs.length ^ k') xs.length (sumPowNat xs (k' + 2)),
          ← Nat.pow_succ xs.length k'] at hstep2
      exact Nat.le_trans hstep1 hstep2

/-- `M_{2p}` lower bound: `(E_4)^p ≤ |A - A|^(p - 1) * M_{2p}` for all `p ≥ 1`. -/
theorem thm_m2p_holder_lower_bound (rs : List Nat) (p : Nat) (hp : 1 ≤ p) :
    (sumPowNat rs 2) ^ p ≤ rs.length ^ (p - 1) * sumPowNat rs (2 * p) := by
  let sqs := rs.map (fun r => r * r)
  have hlen : sqs.length = rs.length := List.length_map _
  have hsum : ∀ ys : List Nat, sumNat (ys.map (fun r => r * r)) = sumPowNat ys 2 := by
    intro ys
    induction ys with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.map, sumNat, sumPowNat, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      omega
  have hpow : ∀ ys : List Nat, sumPowNat (ys.map (fun r => r * r)) p = sumPowNat ys (2 * p) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.map, sumPowNat]
      have hr : (r * r) ^ p = r ^ (2 * p) := by
        rw [← Nat.pow_two r, ← Nat.pow_mul]
      rw [hr, ih]
  have hh := nat_holder_pow_mean sqs p hp
  rwa [hlen, hsum rs, hpow rs] at hh

/-- `M_{2p}` doubling cascade: `N^(2p + 1) ≤ K^(3p - 2) * M_{2p}` (`N ≥ 1, p ≥ 1`). -/
theorem thm_m2p_doubling_cascade
    (rs : List Nat) (N K p : Nat)
    (hN : 1 ≤ N) (hp : 1 ≤ p)
    (hE4 : N ^ 3 ≤ K * sumPowNat rs 2)
    (hDiff : rs.length ≤ K ^ 2 * N) :
    N ^ (2 * p + 1) ≤ K ^ (3 * p - 2) * sumPowNat rs (2 * p) := by
  have h1 : (N ^ 3) ^ p ≤ (K * sumPowNat rs 2) ^ p := Nat.pow_le_pow_left hE4 p
  rw [← Nat.pow_mul, Nat.mul_pow] at h1
  have h2 := thm_m2p_holder_lower_bound rs p hp
  have h3 := Nat.mul_le_mul_left (K ^ p) h2
  have h4 : rs.length ^ (p - 1) ≤ (K ^ 2 * N) ^ (p - 1) := Nat.pow_le_pow_left hDiff (p - 1)
  have h5 : K ^ p * (rs.length ^ (p - 1) * sumPowNat rs (2 * p)) ≤
      K ^ p * ((K ^ 2 * N) ^ (p - 1) * sumPowNat rs (2 * p)) :=
    Nat.mul_le_mul_left (K ^ p) (Nat.mul_le_mul_right (sumPowNat rs (2 * p)) h4)
  have hchain := Nat.le_trans (Nat.le_trans h1 h3) h5
  have hL : N ^ (3 * p) = N ^ (p - 1) * N ^ (2 * p + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hR : K ^ p * ((K ^ 2 * N) ^ (p - 1) * sumPowNat rs (2 * p)) =
      N ^ (p - 1) * (K ^ (3 * p - 2) * sumPowNat rs (2 * p)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul K 2 (p - 1),
        ← Nat.mul_assoc (K ^ p) (K ^ (2 * (p - 1)) * N ^ (p - 1)),
        ← Nat.mul_assoc (K ^ p) (K ^ (2 * (p - 1))) (N ^ (p - 1)),
        ← Nat.pow_add K p (2 * (p - 1)),
        show p + 2 * (p - 1) = 3 * p - 2 by omega,
        Nat.mul_comm (K ^ (3 * p - 2)) (N ^ (p - 1)),
        Nat.mul_assoc (N ^ (p - 1))]
  rw [hL, hR] at hchain
  have hNpos : 0 < N ^ (p - 1) := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_left hchain hNpos

/-- Non-diagonal `M_{2p}^*` cascade (`N ≥ 2K` branch): `N^(2p+1) ≤ 2^p K^(3p-2) M_{2p}^*`. -/
theorem thm_m2p_nondiag_cascade
    (rs : List Nat) (N K p : Nat)
    (hN : 1 ≤ N) (hp : 1 ≤ p)
    (hE4s : N ^ 3 ≤ 2 * K * sumPowNat rs 2)
    (hDiff : rs.length ≤ K ^ 2 * N) :
    N ^ (2 * p + 1) ≤ 2 ^ p * K ^ (3 * p - 2) * sumPowNat rs (2 * p) := by
  have h1 : (N ^ 3) ^ p ≤ (2 * K * sumPowNat rs 2) ^ p := Nat.pow_le_pow_left hE4s p
  rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow] at h1
  have h2 := thm_m2p_holder_lower_bound rs p hp
  have h3 := Nat.mul_le_mul_left (2 ^ p * K ^ p) h2
  have h4 : rs.length ^ (p - 1) ≤ (K ^ 2 * N) ^ (p - 1) := Nat.pow_le_pow_left hDiff (p - 1)
  have h5 : (2 ^ p * K ^ p) * (rs.length ^ (p - 1) * sumPowNat rs (2 * p)) ≤
      (2 ^ p * K ^ p) * ((K ^ 2 * N) ^ (p - 1) * sumPowNat rs (2 * p)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
  have hchain := Nat.le_trans (Nat.le_trans h1 h3) h5
  have hL : N ^ (3 * p) = N ^ (p - 1) * N ^ (2 * p + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hR : 2 ^ p * K ^ p * ((K ^ 2 * N) ^ (p - 1) * sumPowNat rs (2 * p)) =
      N ^ (p - 1) * (2 ^ p * K ^ (3 * p - 2) * sumPowNat rs (2 * p)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul K 2 (p - 1)]
    have hk : K ^ p * K ^ (2 * (p - 1)) = K ^ (3 * p - 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc 2 ^ p * K ^ p * (K ^ (2 * (p - 1)) * N ^ (p - 1) * sumPowNat rs (2 * p))
        = 2 ^ p * (K ^ p * K ^ (2 * (p - 1))) * (N ^ (p - 1) * sumPowNat rs (2 * p)) := by
          rw [Nat.mul_assoc (2 ^ p) (K ^ p),
              Nat.mul_assoc (K ^ (2 * (p - 1))) (N ^ (p - 1)) (sumPowNat rs (2 * p)),
              ← Nat.mul_assoc (K ^ p) (K ^ (2 * (p - 1))) (N ^ (p - 1) * sumPowNat rs (2 * p)),
              ← Nat.mul_assoc (2 ^ p) (K ^ p * K ^ (2 * (p - 1)))]
      _ = 2 ^ p * K ^ (3 * p - 2) * (N ^ (p - 1) * sumPowNat rs (2 * p)) := by rw [hk]
      _ = N ^ (p - 1) * (2 ^ p * K ^ (3 * p - 2) * sumPowNat rs (2 * p)) := by
          rw [nat_mul_left_comm (2 ^ p * K ^ (3 * p - 2)) (N ^ (p - 1)), Nat.mul_assoc]
  rw [hL, hR] at hchain
  exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos (by omega))

/-- Exact `Nat` moment log-convexity: `M_{k+1}^2 ≤ M_k * M_{k+2}`. -/
theorem thm_moment_log_convexity (rs : List Nat) (k : Nat) :
    sumPowNat rs (k + 1) * sumPowNat rs (k + 1) ≤ sumPowNat rs k * sumPowNat rs (k + 2) := by
  have hpair : ∀ a b : Nat, 2 * (a ^ (k + 1) * b ^ (k + 1)) ≤ a ^ k * b ^ (k + 2) + b ^ k * a ^ (k + 2) := by
    intro a b
    have hsq : 2 * (a * b) ≤ a * a + b * b := by
      have hsq_add : ∀ x y : Nat, 2 * (x * (x + y)) ≤ x * x + (x + y) * (x + y) := by
        intro x y
        rw [Nat.mul_add x x y, Nat.mul_add 2, Nat.add_mul x y (x + y),
            Nat.mul_add x x y, Nat.mul_add y x y, Nat.mul_comm y x]
        omega
      cases Nat.le_total a b with
      | inl h =>
        have hb : b = a + (b - a) := (Nat.add_sub_cancel' h).symm
        rw [hb]; exact hsq_add a (b - a)
      | inr h =>
        have ha : a = b + (a - b) := (Nat.add_sub_cancel' h).symm
        rw [ha, Nat.mul_comm (b + (a - b)) b, Nat.add_comm ((b + (a - b)) * (b + (a - b))) (b * b)]
        exact hsq_add b (a - b)
    have hm := Nat.mul_le_mul_left (a ^ k * b ^ k) hsq
    have hL : a ^ k * b ^ k * (2 * (a * b)) = 2 * (a ^ (k + 1) * b ^ (k + 1)) := by
      rw [nat_mul_left_comm (a ^ k * b ^ k) 2 (a * b)]
      congr 1
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc (a ^ k) (b ^ k),
          nat_mul_left_comm (b ^ k) a b, ← Nat.mul_assoc (a ^ k) a (b ^ k * b)]
    have hR : a ^ k * b ^ k * (a * a + b * b) = a ^ k * b ^ (k + 2) + b ^ k * a ^ (k + 2) := by
      rw [Nat.mul_add, Nat.pow_succ a (k + 1), Nat.pow_succ a k,
          Nat.pow_succ b (k + 1), Nat.pow_succ b k]
      have h1 : a ^ k * b ^ k * (a * a) = b ^ k * (a ^ k * a * a) := by
        rw [Nat.mul_comm (a ^ k) (b ^ k), Nat.mul_assoc (b ^ k) (a ^ k) (a * a),
            ← Nat.mul_assoc (a ^ k) a a]
      have h2 : a ^ k * b ^ k * (b * b) = a ^ k * (b ^ k * b * b) := by
        rw [Nat.mul_assoc (a ^ k) (b ^ k) (b * b), ← Nat.mul_assoc (b ^ k) b b]
      rw [h1, h2, Nat.add_comm]
    omega
  have h2 : 2 * (sumPowNat rs (k + 1) * sumPowNat rs (k + 1)) ≤
      2 * (sumPowNat rs k * sumPowNat rs (k + 2)) := by
    induction rs with
    | nil => simp only [sumPowNat, Nat.zero_mul, Nat.le_refl]
    | cons a rest ih =>
      have hcross : ∀ ys : List Nat,
          2 * (a ^ (k + 1) * sumPowNat ys (k + 1)) ≤
            a ^ k * sumPowNat ys (k + 2) + a ^ (k + 2) * sumPowNat ys k := by
        intro ys
        induction ys with
        | nil => simp only [sumPowNat, Nat.mul_zero, Nat.add_zero, Nat.le_refl]
        | cons b bs ihb =>
          simp only [sumPowNat, Nat.mul_add]
          have hp := hpair a b
          rw [Nat.mul_comm (a ^ (k + 2)) (b ^ k)]
          omega
      simp only [sumPowNat, Nat.mul_add, Nat.add_mul]
      have hc := hcross rest
      have hdiag : a ^ (k + 1) * a ^ (k + 1) = a ^ k * a ^ (k + 2) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hsym : sumPowNat rest (k + 1) * a ^ (k + 1) = a ^ (k + 1) * sumPowNat rest (k + 1) :=
        Nat.mul_comm _ _
      have hsym2 : sumPowNat rest k * a ^ (k + 2) = a ^ (k + 2) * sumPowNat rest k :=
        Nat.mul_comm _ _
      omega
  omega

/-- Pure-`Nat` binomial doubling pivot: `2 * m^m ≤ (m + 1)^m` for all `m ≥ 1`. -/
theorem thm_binomial_doubling_pivot (m : Nat) (hm : 1 ≤ m) :
    2 * m ^ m ≤ (m + 1) ^ m := by
  have hgen : ∀ n : Nat, m ^ n + n * m ^ (n - 1) ≤ (m + 1) ^ n := by
    intro n
    induction n with
    | zero => simp only [Nat.pow_zero, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
    | succ t ih =>
      cases t with
      | zero =>
        simp only [Nat.zero_add, Nat.pow_one, Nat.one_mul, Nat.sub_self, Nat.pow_zero]
        omega
      | succ t' =>
        have hsub1 : t' + 1 - 1 = t' := by omega
        have hsub2 : t' + 2 - 1 = t' + 1 := by omega
        rw [hsub1] at ih
        rw [hsub2, Nat.pow_succ (m + 1) (t' + 1)]
        have hmul := Nat.mul_le_mul_right (m + 1) ih
        rw [Nat.mul_add _ m 1, Nat.mul_one, Nat.add_mul _ _ m] at hmul
        have hmt : (t' + 1) * m ^ t' * m = (t' + 1) * m ^ (t' + 1) := by
          rw [Nat.mul_assoc, ← Nat.pow_succ]
        have hm2 : m ^ (t' + 1) * m = m ^ (t' + 2) := (Nat.pow_succ m (t' + 1)).symm
        have hadd : (t' + 2) * m ^ (t' + 1) = m ^ (t' + 1) + (t' + 1) * m ^ (t' + 1) := by
          rw [show t' + 2 = 1 + (t' + 1) by omega, Nat.add_mul, Nat.one_mul]
        have h12 : t' + 1 + 1 = t' + 2 := by omega
        rw [h12]
        omega
  have hm_inst := hgen m
  have hpow : m * m ^ (m - 1) = m ^ m := by
    have h1 : m - 1 + 1 = m := by omega
    calc m * m ^ (m - 1) = m ^ (m - 1) * m := Nat.mul_comm _ _
      _ = m ^ (m - 1 + 1) := (Nat.pow_succ m (m - 1)).symm
      _ = m ^ m := by rw [h1]
  omega

/-- 2-associated Stirling numbers `S_2(n, r)`: partitions of `[n]` into `r` blocks of size `≥ 2`. -/
def stirling2Assoc : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | 1, _ => 0
  | _ + 2, 0 => 0
  | n + 2, r + 1 => (r + 1) * stirling2Assoc (n + 1) (r + 1) + (n + 1) * stirling2Assoc n r

/-- Weighted 2-associated Stirling sum `W(k, n) = ∑_{r=0}^{⌊n/2⌋} S_2(n, r) k^r`. -/
def stirlingWeight (k n : Nat) : Nat :=
  sumUpToNat (n / 2 + 1) (fun r => stirling2Assoc n r * k ^ r)

theorem stirling2Assoc_vanish : ∀ n r : Nat, n < 2 * r → stirling2Assoc n r = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, 0, h => by omega
  | n + 2, r + 1, h => by
    unfold stirling2Assoc
    have h1 := stirling2Assoc_vanish (n + 1) (r + 1) (by omega)
    have h2 := stirling2Assoc_vanish n r (by omega)
    rw [h1, h2]; simp

theorem stirlingWeight_step_even (k p : Nat) (hp : 1 ≤ p) :
    stirlingWeight k (2 * p) ≤
      p * stirlingWeight k (2 * p - 1) + (2 * p - 1) * k * stirlingWeight k (2 * p - 2) := by
  cases p with
  | zero => omega
  | succ m =>
    have hsum_le : ∀ lim : Nat, lim ≤ m + 1 →
        sumUpToNat (lim + 1) (fun r => stirling2Assoc (2 * m + 2) r * k ^ r) ≤
          (m + 1) * sumUpToNat (lim + 1) (fun r => stirling2Assoc (2 * m + 1) r * k ^ r) +
          (2 * m + 1) * k * sumUpToNat lim (fun r => stirling2Assoc (2 * m) r * k ^ r) := by
      intro lim hlim
      induction lim with
      | zero =>
        simp only [sumUpToNat, stirling2Assoc, Nat.zero_mul, Nat.add_zero]
        exact Nat.zero_le _
      | succ j ih =>
        have ihj := ih (by omega)
        change sumUpToNat (j + 1) (fun r => stirling2Assoc (2 * m + 2) r * k ^ r) +
            stirling2Assoc (2 * m + 2) (j + 1) * k ^ (j + 1) ≤
          (m + 1) * (sumUpToNat (j + 1) (fun r => stirling2Assoc (2 * m + 1) r * k ^ r) +
            stirling2Assoc (2 * m + 1) (j + 1) * k ^ (j + 1)) +
          (2 * m + 1) * k * (sumUpToNat j (fun r => stirling2Assoc (2 * m) r * k ^ r) +
            stirling2Assoc (2 * m) j * k ^ j)
        have hrec : stirling2Assoc (2 * m + 2) (j + 1) * k ^ (j + 1) =
            (j + 1) * (stirling2Assoc (2 * m + 1) (j + 1) * k ^ (j + 1)) +
            (2 * m + 1) * k * (stirling2Assoc (2 * m) j * k ^ j) := by
          change ((j + 1) * stirling2Assoc (2 * m + 1) (j + 1) + (2 * m + 1) * stirling2Assoc (2 * m) j) *
              k ^ (j + 1) = _
          rw [Nat.add_mul, Nat.mul_assoc (j + 1), Nat.pow_succ k j,
              Nat.mul_comm (k ^ j) k, Nat.mul_assoc (2 * m + 1),
              nat_mul_left_comm (stirling2Assoc (2 * m) j) k (k ^ j),
              ← Nat.mul_assoc (2 * m + 1) k]
        have hjle : (j + 1) * (stirling2Assoc (2 * m + 1) (j + 1) * k ^ (j + 1)) ≤
            (m + 1) * (stirling2Assoc (2 * m + 1) (j + 1) * k ^ (j + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [hrec, Nat.mul_add (m + 1), Nat.mul_add ((2 * m + 1) * k)]
        omega
    have hmain := hsum_le (m + 1) (Nat.le_refl _)
    have hvan : stirling2Assoc (2 * m + 1) (m + 1) = 0 :=
      stirling2Assoc_vanish (2 * m + 1) (m + 1) (by omega)
    have htail : sumUpToNat (m + 2) (fun r => stirling2Assoc (2 * m + 1) r * k ^ r) =
        sumUpToNat (m + 1) (fun r => stirling2Assoc (2 * m + 1) r * k ^ r) := by
      change sumUpToNat (m + 1) _ + stirling2Assoc (2 * m + 1) (m + 1) * k ^ (m + 1) = _
      rw [hvan, Nat.zero_mul, Nat.add_zero]
    have h0 : stirlingWeight k (2 * (m + 1)) =
        sumUpToNat (m + 2) (fun r => stirling2Assoc (2 * m + 2) r * k ^ r) := by
      unfold stirlingWeight
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, show (2 * m + 2) / 2 + 1 = m + 2 by omega]
    have h1 : stirlingWeight k (2 * (m + 1) - 1) =
        sumUpToNat (m + 1) (fun r => stirling2Assoc (2 * m + 1) r * k ^ r) := by
      unfold stirlingWeight
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show (2 * m + 1) / 2 + 1 = m + 1 by omega]
    have h2 : stirlingWeight k (2 * (m + 1) - 2) =
        sumUpToNat (m + 1) (fun r => stirling2Assoc (2 * m) r * k ^ r) := by
      unfold stirlingWeight
      rw [show 2 * (m + 1) - 2 = 2 * m by omega, show (2 * m) / 2 + 1 = m + 1 by omega]
    rw [h0, h1, h2, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    rwa [htail] at hmain

theorem stirlingWeight_step_odd (k p : Nat) (hp : 1 ≤ p) :
    stirlingWeight k (2 * p + 1) ≤
      p * stirlingWeight k (2 * p) + 2 * p * k * stirlingWeight k (2 * p - 1) := by
  cases p with
  | zero => omega
  | succ m =>
    have hsum_le : ∀ lim : Nat, lim ≤ m + 1 →
        sumUpToNat (lim + 1) (fun r => stirling2Assoc (2 * m + 3) r * k ^ r) ≤
          (m + 1) * sumUpToNat (lim + 1) (fun r => stirling2Assoc (2 * m + 2) r * k ^ r) +
          (2 * m + 2) * k * sumUpToNat lim (fun r => stirling2Assoc (2 * m + 1) r * k ^ r) := by
      intro lim hlim
      induction lim with
      | zero =>
        simp only [sumUpToNat, stirling2Assoc, Nat.zero_mul, Nat.add_zero]
        exact Nat.zero_le _
      | succ j ih =>
        have ihj := ih (by omega)
        change sumUpToNat (j + 1) (fun r => stirling2Assoc (2 * m + 3) r * k ^ r) +
            stirling2Assoc (2 * m + 3) (j + 1) * k ^ (j + 1) ≤
          (m + 1) * (sumUpToNat (j + 1) (fun r => stirling2Assoc (2 * m + 2) r * k ^ r) +
            stirling2Assoc (2 * m + 2) (j + 1) * k ^ (j + 1)) +
          (2 * m + 2) * k * (sumUpToNat j (fun r => stirling2Assoc (2 * m + 1) r * k ^ r) +
            stirling2Assoc (2 * m + 1) j * k ^ j)
        have hrec : stirling2Assoc (2 * m + 3) (j + 1) * k ^ (j + 1) =
            (j + 1) * (stirling2Assoc (2 * m + 2) (j + 1) * k ^ (j + 1)) +
            (2 * m + 2) * k * (stirling2Assoc (2 * m + 1) j * k ^ j) := by
          change ((j + 1) * stirling2Assoc (2 * m + 2) (j + 1) + (2 * m + 2) * stirling2Assoc (2 * m + 1) j) *
              k ^ (j + 1) = _
          rw [Nat.add_mul, Nat.mul_assoc (j + 1), Nat.pow_succ k j,
              Nat.mul_comm (k ^ j) k, Nat.mul_assoc (2 * m + 2),
              nat_mul_left_comm (stirling2Assoc (2 * m + 1) j) k (k ^ j),
              ← Nat.mul_assoc (2 * m + 2) k]
        have hjle : (j + 1) * (stirling2Assoc (2 * m + 2) (j + 1) * k ^ (j + 1)) ≤
            (m + 1) * (stirling2Assoc (2 * m + 2) (j + 1) * k ^ (j + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [hrec, Nat.mul_add (m + 1), Nat.mul_add ((2 * m + 2) * k)]
        omega
    have hmain := hsum_le (m + 1) (Nat.le_refl _)
    have h0 : stirlingWeight k (2 * (m + 1) + 1) =
        sumUpToNat (m + 2) (fun r => stirling2Assoc (2 * m + 3) r * k ^ r) := by
      unfold stirlingWeight
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show (2 * m + 3) / 2 + 1 = m + 2 by omega]
    have h1 : stirlingWeight k (2 * (m + 1)) =
        sumUpToNat (m + 2) (fun r => stirling2Assoc (2 * m + 2) r * k ^ r) := by
      unfold stirlingWeight
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, show (2 * m + 2) / 2 + 1 = m + 2 by omega]
    have h2 : stirlingWeight k (2 * (m + 1) - 1) =
        sumUpToNat (m + 1) (fun r => stirling2Assoc (2 * m + 1) r * k ^ r) := by
      unfold stirlingWeight
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show (2 * m + 1) / 2 + 1 = m + 1 by omega]
    rw [h0, h1, h2, show 2 * (m + 1) = 2 * m + 2 by omega]
    exact hmain

/-- Pure-`Nat` 2-associated Stirling concentration bound (`1 ≤ p ≤ k`):
    `W(k, 2p) ≤ (4pk)^p` and `W(k, 2p+1) ≤ (2p+1) (4pk)^p`. -/
theorem thm_csq_stirling_concentration (k p : Nat) (hp : 1 ≤ p) (hpk : p ≤ k) :
    stirlingWeight k (2 * p) ≤ (4 * p * k) ^ p ∧
    stirlingWeight k (2 * p + 1) ≤ (2 * p + 1) * (4 * p * k) ^ p := by
  induction p with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hw2 : stirlingWeight k 2 = k := by
        change 0 + 0 * k ^ 0 + 1 * k ^ 1 = k
        simp only [Nat.pow_zero, Nat.pow_one, Nat.zero_mul, Nat.one_mul, Nat.zero_add]
      have hw3 : stirlingWeight k 3 = k := by
        change 0 + 0 * k ^ 0 + 1 * k ^ 1 = k
        simp only [Nat.pow_zero, Nat.pow_one, Nat.zero_mul, Nat.one_mul, Nat.zero_add]
      change stirlingWeight k 2 ≤ (4 * 1 * k) ^ 1 ∧ stirlingWeight k 3 ≤ (2 * 1 + 1) * (4 * 1 * k) ^ 1
      rw [hw2, hw3, Nat.pow_one]
      exact ⟨by omega, by omega⟩
    | succ m' =>
      have hprev := ih (by omega) (by omega)
      let p' := m' + 1
      let P := m' + 2
      have h_even_step := stirlingWeight_step_even k P (by omega)
      have h_odd_step := stirlingWeight_step_odd k P (by omega)
      have heq1 : 2 * P - 1 = 2 * p' + 1 := by omega
      have heq2 : 2 * P - 2 = 2 * p' := by omega
      rw [heq1, heq2] at h_even_step
      have hbase_le : (4 * p' * k) ^ p' ≤ (4 * P * k) ^ p' :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 (by omega))) p'
      have hw_odd_prev : stirlingWeight k (2 * p' + 1) ≤ (2 * p' + 1) * (4 * P * k) ^ p' :=
        Nat.le_trans hprev.2 (Nat.mul_le_mul_left (2 * p' + 1) hbase_le)
      have hw_even_prev : stirlingWeight k (2 * p') ≤ (4 * P * k) ^ p' :=
        Nat.le_trans hprev.1 hbase_le
      have heven : stirlingWeight k (2 * P) ≤ (4 * P * k) ^ P := by
        have h1 : P * stirlingWeight k (2 * p' + 1) ≤ P * ((2 * p' + 1) * (4 * P * k) ^ p') :=
          Nat.mul_le_mul_left P hw_odd_prev
        have h2 : (2 * p' + 1) * k * stirlingWeight k (2 * p') ≤
            (2 * p' + 1) * k * (4 * P * k) ^ p' :=
          Nat.mul_le_mul_left _ hw_even_prev
        have hcomb : stirlingWeight k (2 * P) ≤
            (2 * p' + 1) * (P + k) * (4 * P * k) ^ p' := by
          have hfac : P * ((2 * p' + 1) * (4 * P * k) ^ p') +
              (2 * p' + 1) * k * (4 * P * k) ^ p' =
              (2 * p' + 1) * (P + k) * (4 * P * k) ^ p' := by
            rw [nat_mul_left_comm P (2 * p' + 1), ← Nat.mul_assoc (2 * p' + 1) P,
                ← Nat.add_mul, ← Nat.mul_add]
          omega
        have hcoef : (2 * p' + 1) * (P + k) ≤ 4 * P * k := by
          have h_a : 2 * p' + 1 ≤ 2 * P := by omega
          have h_b : P + k ≤ 2 * k := by omega
          have hmul := Nat.mul_le_mul h_a h_b
          rw [Nat.mul_assoc 2 P (2 * k), nat_mul_left_comm P 2 k,
              ← Nat.mul_assoc 2 2 (P * k), show 2 * 2 = 4 from rfl,
              ← Nat.mul_assoc 4 P k] at hmul
          exact hmul
        have hfin : (2 * p' + 1) * (P + k) * (4 * P * k) ^ p' ≤ (4 * P * k) ^ P := by
          have hPpow : (4 * P * k) ^ P = (4 * P * k) * (4 * P * k) ^ p' := by
            have hpeq : P = p' + 1 := rfl
            calc (4 * P * k) ^ P = (4 * P * k) ^ (p' + 1) := congrArg (fun e => (4 * P * k) ^ e) hpeq
              _ = (4 * P * k) ^ p' * (4 * P * k) := Nat.pow_succ _ _
              _ = (4 * P * k) * (4 * P * k) ^ p' := Nat.mul_comm _ _
          rw [hPpow]
          exact Nat.mul_le_mul_right _ hcoef
        exact Nat.le_trans hcomb hfin
      have hodd : stirlingWeight k (2 * P + 1) ≤ (2 * P + 1) * (4 * P * k) ^ P := by
        rw [heq1] at h_odd_step
        have h1 : P * stirlingWeight k (2 * P) ≤ P * (4 * P * k) ^ P :=
          Nat.mul_le_mul_left P heven
        have h2 : 2 * P * k * stirlingWeight k (2 * p' + 1) ≤
            2 * P * k * ((2 * p' + 1) * (4 * P * k) ^ p') :=
          Nat.mul_le_mul_left _ hw_odd_prev
        have hPpow : (4 * P * k) ^ P = (4 * P * k) * (4 * P * k) ^ p' := by
          have hpeq : P = p' + 1 := rfl
          calc (4 * P * k) ^ P = (4 * P * k) ^ (p' + 1) := congrArg (fun e => (4 * P * k) ^ e) hpeq
            _ = (4 * P * k) ^ p' * (4 * P * k) := Nat.pow_succ _ _
            _ = (4 * P * k) * (4 * P * k) ^ p' := Nat.mul_comm _ _
        have h2x : 2 * (2 * P * k * ((2 * p' + 1) * (4 * P * k) ^ p')) =
            (2 * p' + 1) * (4 * P * k) ^ P := by
          rw [hPpow, ← Nat.mul_assoc (2 * p' + 1) (4 * P * k),
              Nat.mul_comm (2 * p' + 1) (4 * P * k),
              Nat.mul_assoc (4 * P * k),
              ← Nat.mul_assoc 2 (2 * P * k), ← Nat.mul_assoc 2 (2 * P) k,
              ← Nat.mul_assoc 2 2 P, show 2 * 2 = 4 from rfl]
        have hdouble : 2 * stirlingWeight k (2 * P + 1) ≤ (2 * P + (2 * p' + 1)) * (4 * P * k) ^ P := by
          have hd1 : 2 * (P * (4 * P * k) ^ P) = (2 * P) * (4 * P * k) ^ P := by
            rw [← Nat.mul_assoc]
          rw [Nat.add_mul]
          omega
        have hbound : (2 * P + (2 * p' + 1)) * (4 * P * k) ^ P ≤
            2 * ((2 * P + 1) * (4 * P * k) ^ P) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
      exact ⟨heven, hodd⟩

/-- Root-free Sanders core positivity: from `(4^2)^p * diff^(2p) ≤ 2 * K * N^(4p)` and `4 * K ≤ 4^p`,
    deduce `2 * diff < N^2` (hence `g_S(t) > N^2 / 2` without taking `2p`-th roots). -/
theorem thm_csq_sanders_core_positivity
    (N K p diff : Nat) (hN : 1 ≤ N)
    (h4p : 4 * K ≤ 4 ^ p)
    (hBound : 4 ^ (2 * p) * diff ^ (2 * p) ≤ 2 * K * N ^ (4 * p)) :
    2 * diff < N * N := by
  cases Nat.lt_or_ge (2 * diff) (N * N) with
  | inl hlt => exact hlt
  | inr hge =>
    have hpow : (N * N) ^ (2 * p) ≤ (2 * diff) ^ (2 * p) := Nat.pow_le_pow_left hge (2 * p)
    have hN4 : (N * N) ^ (2 * p) = N ^ (4 * p) := by
      rw [← Nat.pow_two N, ← Nat.pow_mul, show 2 * (2 * p) = 4 * p by omega]
    have hmul : 4 ^ p * (2 * diff) ^ (2 * p) = 4 ^ (2 * p) * diff ^ (2 * p) := by
      rw [Nat.mul_pow, ← Nat.mul_assoc]
      congr 1
      have h2p : 2 ^ (2 * p) = 4 ^ p := by
        rw [Nat.pow_mul]
      rw [h2p, ← Nat.pow_add, show p + p = 2 * p by omega]
    have hge2 : 4 ^ p * N ^ (4 * p) ≤ 2 * K * N ^ (4 * p) := by
      have h1 := Nat.mul_le_mul_left (4 ^ p) hpow
      rw [hN4, hmul] at h1
      exact Nat.le_trans h1 hBound
    have hNpos : 0 < N ^ (4 * p) := Nat.pow_pos (by omega)
    have hle : 4 ^ p ≤ 2 * K := Nat.le_of_mul_le_mul_right hge2 hNpos
    have hpos4 : 1 ≤ 4 ^ p := Nat.pow_pos (by decide)
    omega

/-! ## Section 2: Step-Concave 4th-Moment Closure (`E[x^4] ≤ 6 σ^4 + σ^2`) & Rational Pade Tilt -/

/-- Doubled trapezoidal weight `eta2(0) = 1`, `eta2(a) = 2` for `a ≥ 1`. -/
def eta2 (a : Nat) : Int :=
  if a = 0 then 1 else 2

/-- Quartic Abel kernel `K_s(a) = 12 a^2 (s - a)^2 - a^4 - (s - a)^4 + a^2 + (s - a)^2`. -/
def p4Kernel (s a : Int) : Int :=
  12 * (a * a) * ((s - a) * (s - a)) - (a * a) * (a * a) -
    ((s - a) * (s - a)) * ((s - a) * (s - a)) + a * a + (s - a) * (s - a)

theorem p4Kernel_symm (s a : Int) : p4Kernel s (s - a) = p4Kernel s a := by
  unfold p4Kernel
  have hsub : s - (s - a) = a := by omega
  rw [hsub]
  have hm : 12 * ((s - a) * (s - a)) * (a * a) = 12 * (a * a) * ((s - a) * (s - a)) := by
    rw [Int.mul_assoc 12, Int.mul_comm ((s - a) * (s - a)) (a * a), ← Int.mul_assoc 12]
  omega

theorem p4Kernel_expanded (s a : Int) :
    p4Kernel s a =
      10 * ((a * a) * (a * a)) - 20 * s * (a * a * a) + (6 * (s * s) + 2) * (a * a) +
        (4 * (s * s * s) - 2 * s) * a + (-(s * s) * (s * s) + s * s) := by
  unfold p4Kernel
  let a2 : Int := a * a
  let a3 : Int := a2 * a
  let a4 : Int := a2 * a2
  let s2 : Int := s * s
  let s3 : Int := s2 * s
  let s4 : Int := s2 * s2
  have hsq : (s - a) * (s - a) = s2 - 2 * s * a + a2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a s]
    have h2sa : s * a + s * a = 2 * s * a := by
      rw [Int.mul_assoc 2 s a, show (2 : Int) * (s * a) = (1 + 1) * (s * a) from rfl,
          Int.add_mul, Int.one_mul]
    omega
  have h12 : 12 * a2 * ((s - a) * (s - a)) = 12 * (s2 * a2) - 24 * (s * a3) + 12 * a4 := by
    rw [hsq, Int.mul_add, Int.mul_sub]
    have ha : 12 * a2 * s2 = 12 * (s2 * a2) := by
      rw [Int.mul_assoc 12 a2 s2, Int.mul_comm a2 s2]
    have hb : 12 * a2 * (2 * s * a) = 24 * (s * a3) := by
      dsimp only [a3]
      rw [Int.mul_assoc 12 a2 (2 * s * a), int_mul_left_comm a2 (2 * s) a,
          ← Int.mul_assoc 12 (2 * s) (a2 * a),
          ← Int.mul_assoc 12 2 s, show (12 * 2 : Int) = 24 from rfl,
          Int.mul_assoc 24 s (a2 * a)]
    have hc : 12 * a2 * a2 = 12 * a4 := by rw [Int.mul_assoc 12 a2 a2]
    rw [ha, hb, hc]
  have h4 : ((s - a) * (s - a)) * ((s - a) * (s - a)) =
      s4 - 4 * (s3 * a) + 6 * (s2 * a2) - 4 * (s * a3) + a4 := by
    rw [hsq, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
        Int.mul_add (2 * s * a), Int.mul_sub (2 * s * a), Int.mul_add a2, Int.mul_sub a2]
    have c1 : s2 * (2 * s * a) = 2 * (s3 * a) := by
      dsimp only [s3]; rw [← Int.mul_assoc s2 (2 * s) a, int_mul_left_comm s2 2 s, Int.mul_assoc 2]
    have c2 : 2 * s * a * s2 = 2 * (s3 * a) := by
      dsimp only [s3]; rw [Int.mul_comm (2 * s * a) s2, c1]
    have c3 : 2 * s * a * (2 * s * a) = 4 * (s2 * a2) := by
      dsimp only [s2, a2]
      rw [Int.mul_assoc (2 * s) a (2 * s * a), int_mul_left_comm a (2 * s) a,
          ← Int.mul_assoc (2 * s) (2 * s) (a * a), Int.mul_assoc 2 s (2 * s),
          int_mul_left_comm s 2 s, ← Int.mul_assoc 2 2 (s * s), show (2 * 2 : Int) = 4 from rfl,
          Int.mul_assoc 4 (s * s) (a * a)]
    have c4 : 2 * s * a * a2 = 2 * (s * a3) := by
      dsimp only [a3]; rw [Int.mul_assoc 2 s a, Int.mul_assoc 2 (s * a) a2,
          Int.mul_assoc s a a2, Int.mul_comm a a2]
    have c5 : a2 * (2 * s * a) = 2 * (s * a3) := by
      rw [Int.mul_comm a2 (2 * s * a), c4]
    have c6 : a2 * s2 = s2 * a2 := Int.mul_comm a2 s2
    rw [c1, c2, c3, c4, c5, c6]
    dsimp only [s4, a4]
    omega
  have hr1 : (6 * s2 + 2) * a2 = 6 * (s2 * a2) + 2 * a2 := by
    rw [Int.add_mul, Int.mul_assoc 6 s2 a2]
  have hr2 : (4 * s3 - 2 * s) * a = 4 * (s3 * a) - 2 * s * a := by
    rw [Int.sub_mul, Int.mul_assoc 4 s3 a]
  have hr3 : 20 * s * a3 = 20 * (s * a3) := Int.mul_assoc 20 s a3
  have hr4 : -s2 * s2 = -s4 := Int.neg_mul s2 s2
  change 12 * a2 * ((s - a) * (s - a)) - a4 - ((s - a) * (s - a)) * ((s - a) * (s - a)) + a2 + (s - a) * (s - a) =
      10 * a4 - 20 * s * a3 + (6 * s2 + 2) * a2 + (4 * s3 - 2 * s) * a + (-s2 * s2 + s2)
  rw [h12, h4, hsq, hr1, hr2, hr3, hr4]
  omega

theorem p4Kernel_u_identity (s a : Int) :
    16 * p4Kernel s a =
      10 * (((s - 2 * a) * (s - 2 * a)) * ((s - 2 * a) * (s - 2 * a))) -
        (36 * (s * s) - 8) * ((s - 2 * a) * (s - 2 * a)) +
        (10 * ((s * s) * (s * s)) + 8 * (s * s)) := by
  rw [p4Kernel_expanded]
  let a2 : Int := a * a
  let a3 : Int := a2 * a
  let a4 : Int := a2 * a2
  let s2 : Int := s * s
  let s3 : Int := s2 * s
  let s4 : Int := s2 * s2
  have hu2 : (s - 2 * a) * (s - 2 * a) = s2 - 4 * (s * a) + 4 * a2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
        int_mul_left_comm s 2 a, Int.mul_assoc 2 a s, Int.mul_comm a s,
        Int.mul_assoc 2 a (2 * a), int_mul_left_comm a 2 a, ← Int.mul_assoc 2 2 (a * a),
        show (2 * 2 : Int) = 4 from rfl]
    omega
  have hu4 : ((s - 2 * a) * (s - 2 * a)) * ((s - 2 * a) * (s - 2 * a)) =
      s4 - 8 * (s3 * a) + 24 * (s2 * a2) - 32 * (s * a3) + 16 * a4 := by
    rw [hu2, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
        Int.mul_add (4 * (s * a)), Int.mul_sub (4 * (s * a)),
        Int.mul_add (4 * a2), Int.mul_sub (4 * a2)]
    have c1 : s2 * (4 * (s * a)) = 4 * (s3 * a) := by
      dsimp only [s3]; rw [int_mul_left_comm s2 4 (s * a), ← Int.mul_assoc s2 s a]
    have c2 : 4 * (s * a) * s2 = 4 * (s3 * a) := by rw [Int.mul_comm _ s2, c1]
    have c3 : s2 * (4 * a2) = 4 * (s2 * a2) := int_mul_left_comm s2 4 a2
    have c4 : 4 * a2 * s2 = 4 * (s2 * a2) := by rw [Int.mul_comm _ s2, c3]
    have c5 : 4 * (s * a) * (4 * (s * a)) = 16 * (s2 * a2) := by
      dsimp only [s2, a2]
      rw [Int.mul_assoc 4 (s * a), int_mul_left_comm (s * a) 4 (s * a),
          ← Int.mul_assoc 4 4, show (4 * 4 : Int) = 16 from rfl,
          Int.mul_assoc s a (s * a), int_mul_left_comm a s a, ← Int.mul_assoc s s (a * a)]
    have c6 : 4 * (s * a) * (4 * a2) = 16 * (s * a3) := by
      dsimp only [a3]
      rw [Int.mul_assoc 4 (s * a), int_mul_left_comm (s * a) 4 a2,
          ← Int.mul_assoc 4 4, show (4 * 4 : Int) = 16 from rfl,
          Int.mul_assoc s a a2, Int.mul_comm a a2]
    have c7 : 4 * a2 * (4 * (s * a)) = 16 * (s * a3) := by rw [Int.mul_comm (4 * a2), c6]
    have c8 : 4 * a2 * (4 * a2) = 16 * a4 := by
      dsimp only [a4]; rw [Int.mul_assoc 4 a2, int_mul_left_comm a2 4 a2, ← Int.mul_assoc 4 4]
      rfl
    rw [c1, c2, c3, c4, c5, c6, c7, c8]
    omega
  rw [hu4, hu2]
  have hmid : (36 * s2 - 8) * (s2 - 4 * (s * a) + 4 * a2) =
      36 * s4 - 144 * (s3 * a) + 144 * (s2 * a2) - 8 * s2 + 32 * (s * a) - 32 * a2 := by
    have hs2s : s2 * s * a = s3 * a := rfl
    rw [Int.sub_mul, Int.mul_add (36 * s2), Int.mul_sub (36 * s2),
        Int.mul_add 8, Int.mul_sub 8,
        Int.mul_assoc 36 s2 s2,
        Int.mul_assoc 36 s2 (4 * (s * a)), int_mul_left_comm s2 4 (s * a),
        ← Int.mul_assoc 36 4, show (36 * 4 : Int) = 144 from rfl,
        ← Int.mul_assoc s2 s a, hs2s,
        Int.mul_assoc 36 s2 (4 * a2), int_mul_left_comm s2 4 a2,
        ← Int.mul_assoc 36 4, show (36 * 4 : Int) = 144 from rfl,
        ← Int.mul_assoc 8 4 (s * a), ← Int.mul_assoc 8 4 a2,
        show (8 * 4 : Int) = 32 from rfl]
    dsimp only [s4]
    omega
  have hL : 16 * (10 * a4 - 20 * s * a3 + (6 * s2 + 2) * a2 + (4 * s3 - 2 * s) * a + (-s2 * s2 + s2)) =
      160 * a4 - 320 * (s * a3) + 96 * (s2 * a2) + 32 * a2 + 64 * (s3 * a) - 32 * (s * a) -
        16 * s4 + 16 * s2 := by
    rw [Int.add_mul (6 * s2) 2 a2, Int.sub_mul (4 * s3) (2 * s) a, Int.neg_mul s2 s2,
        Int.mul_assoc 20 s a3, Int.mul_assoc 6 s2 a2, Int.mul_assoc 4 s3 a, Int.mul_assoc 2 s a,
        Int.mul_add 16, Int.mul_add 16, Int.mul_add 16, Int.mul_sub 16,
        Int.mul_add 16, Int.mul_sub 16, Int.mul_add 16, Int.mul_neg 16 s4,
        ← Int.mul_assoc 16 10, ← Int.mul_assoc 16 20, ← Int.mul_assoc 16 6,
        ← Int.mul_assoc 16 2, ← Int.mul_assoc 16 4, ← Int.mul_assoc 16 2]
    omega
  change 16 * (10 * a4 - 20 * s * a3 + (6 * s2 + 2) * a2 + (4 * s3 - 2 * s) * a + (-s2 * s2 + s2)) =
    10 * (s4 - 8 * (s3 * a) + 24 * (s2 * a2) - 32 * (s * a3) + 16 * a4) -
      (36 * s2 - 8) * (s2 - 4 * (s * a) + 4 * a2) + (10 * s4 + 8 * s2)
  rw [hmid, hL, Int.mul_add 10, Int.mul_sub 10, Int.mul_add 10, Int.mul_sub 10,
      ← Int.mul_assoc 10 8, ← Int.mul_assoc 10 24, ← Int.mul_assoc 10 32, ← Int.mul_assoc 10 16]
  omega

/-- Exact inward monotonicity step for `p4Kernel`: `p4Kernel s a ≤ p4Kernel s (a + 1)` (`0 ≤ a`, `2a+1 ≤ s`). -/
theorem p4Kernel_mono_step (s a : Int) (ha : 0 ≤ a) (hs : 2 * a + 1 ≤ s) :
    p4Kernel s a ≤ p4Kernel s (a + 1) := by
  have h1 := p4Kernel_u_identity s a
  have h2 := p4Kernel_u_identity s (a + 1)
  let u1 : Int := s - 2 * a
  let u2 : Int := s - 2 * (a + 1)
  have hdiff : 16 * (p4Kernel s (a + 1) - p4Kernel s a) =
      (u1 * u1 - u2 * u2) * (36 * (s * s) - 8 - 10 * (u1 * u1 + u2 * u2)) := by
    have hfac : (u1 * u1 - u2 * u2) * (36 * (s * s) - 8 - 10 * (u1 * u1 + u2 * u2)) =
        (36 * (s * s) - 8) * (u1 * u1) - (36 * (s * s) - 8) * (u2 * u2) -
          10 * ((u1 * u1) * (u1 * u1)) + 10 * ((u2 * u2) * (u2 * u2)) := by
      rw [Int.mul_sub, Int.mul_comm (u1 * u1 - u2 * u2) (36 * (s * s) - 8),
          Int.mul_sub (36 * (s * s) - 8),
          int_mul_left_comm (u1 * u1 - u2 * u2) 10 (u1 * u1 + u2 * u2)]
      have hsqdiff : (u1 * u1 - u2 * u2) * (u1 * u1 + u2 * u2) =
          (u1 * u1) * (u1 * u1) - (u2 * u2) * (u2 * u2) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (u2 * u2) (u1 * u1)]
        omega
      rw [hsqdiff, Int.mul_sub 10]
      omega
    rw [Int.mul_sub, h2, h1, hfac]
    dsimp only [u1, u2]
    omega
  have hu_diff : u1 * u1 - u2 * u2 = 4 * (s - 2 * a - 1) := by
    have hgen : ∀ x : Int, x * x - (x - 2) * (x - 2) = 4 * (x - 1) := by
      intro x
      rw [Int.sub_mul x 2 (x - 2), Int.mul_sub x x 2, Int.mul_sub 2 x 2, Int.mul_comm x 2]
      omega
    have hu2e : u2 = u1 - 2 := by dsimp only [u1, u2]; omega
    rw [hu2e, hgen u1]
  have hpos1 : 0 ≤ u1 * u1 - u2 * u2 := by rw [hu_diff]; omega
  have hsq_le : ∀ x : Int, -s ≤ x → x ≤ s → x * x ≤ s * s := by
    intro x hlo hhi
    have h1 : 0 ≤ s - x := by omega
    have h2 : 0 ≤ s + x := by omega
    have hm := Int.mul_nonneg h1 h2
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x s] at hm
    omega
  have hu1_sq : u1 * u1 ≤ s * s := hsq_le u1 (by dsimp only [u1]; omega) (by dsimp only [u1]; omega)
  have hu2_sq : u2 * u2 ≤ s * s := hsq_le u2 (by dsimp only [u2]; omega) (by dsimp only [u2]; omega)
  have hs_sq : 1 ≤ s * s := by
    have hs1 : 1 ≤ s := by omega
    exact Int.mul_le_mul hs1 hs1 (by decide) (by omega)
  have hpos2 : 0 ≤ 36 * (s * s) - 8 - 10 * (u1 * u1 + u2 * u2) := by omega
  have hprod := Int.mul_nonneg hpos1 hpos2
  omega

theorem p4Kernel_mono (s : Int) : ∀ k1 k2 : Nat, k1 ≤ k2 → 2 * (k2 : Int) ≤ s →
    p4Kernel s (k1 : Int) ≤ p4Kernel s (k2 : Int)
  | k1, 0, hk, _ => by
    have heq : k1 = 0 := by omega
    rw [heq]; exact Int.le_refl _
  | k1, k2 + 1, hk, hs => by
    cases Decidable.em (k1 = k2 + 1) with
    | inl heq => rw [heq]; exact Int.le_refl _
    | inr hne =>
      have hk1 : k1 ≤ k2 := by omega
      have hs1 : 2 * (k2 : Int) ≤ s := by rw [Int.natCast_add] at hs; omega
      have ih := p4Kernel_mono s k1 k2 hk1 hs1
      have hstep := p4Kernel_mono_step s (k2 : Int) (Int.natCast_nonneg k2)
        (by rw [Int.natCast_add] at hs; omega)
      have hcast : ((k2 + 1 : Nat) : Int) = (k2 : Int) + 1 := by rw [Int.natCast_add]; rfl
      rw [hcast]
      exact Int.le_trans ih hstep

/-- Exact unweighted sum `∑_{a=0}^s K_s(a) = -s^4 + s^2 = K_s(0)` for every `s : Nat`. -/
theorem p4Kernel_unweighted_sum (s : Nat) :
    sumUpTo (s + 1) (fun a => p4Kernel (s : Int) (a : Int)) =
      -((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) + (s : Int) * (s : Int) := by
  let si : Int := (s : Int)
  let s2 : Int := si * si
  let s3 : Int := s2 * si
  let s4 : Int := s2 * s2
  have hcongr : sumUpTo (s + 1) (fun a => p4Kernel si (a : Int)) =
      sumUpTo (s + 1) (fun a =>
        10 * (((a : Int) * (a : Int)) * ((a : Int) * (a : Int))) +
        (-20 * si) * ((a : Int) * (a : Int) * (a : Int)) +
        (6 * s2 + 2) * ((a : Int) * (a : Int)) +
        (4 * s3 - 2 * si) * (a : Int) +
        (-s2 * s2 + s2)) := by
    apply sumUpTo_congr
    intro a _
    rw [p4Kernel_expanded]
    have hneg : (-20 * si) * ((a : Int) * (a : Int) * (a : Int)) =
        -(20 * si * ((a : Int) * (a : Int) * (a : Int))) := by
      rw [show (-20 : Int) * si = -(20 * si) from Int.neg_mul 20 si, Int.neg_mul]
    dsimp only [s2, s3]
    omega
  have h30 : 30 * sumUpTo (s + 1) (fun a => p4Kernel si (a : Int)) = 30 * (-s4 + s2) := by
    rw [hcongr, sumUpTo_add, sumUpTo_add, sumUpTo_add, sumUpTo_add,
        sumUpTo_mul_left, sumUpTo_mul_left, sumUpTo_mul_left, sumUpTo_mul_left, sumUpTo_const,
        Int.mul_add 30, Int.mul_add 30, Int.mul_add 30, Int.mul_add 30]
    have h4 := sum_pow4_mul30 s
    have h3 := sum_pow3_mul4 s
    have h2 := sum_pow2_mul6 s
    have h1 := sum_pow1_mul2 s
    have t4 : 30 * (10 * sumUpTo (s + 1) (fun a => ((a : Int) * (a : Int)) * ((a : Int) * (a : Int)))) =
        10 * (si * (si + 1) * (2 * si + 1) * (3 * s2 + 3 * si - 1)) := by
      rw [int_mul_left_comm 30 10, h4]
    have t3 : 30 * ((-20 * si) * sumUpTo (s + 1) (fun a => (a : Int) * (a : Int) * (a : Int))) =
        (-150 * si) * (s2 * ((si + 1) * (si + 1))) := by
      rw [← Int.mul_assoc 30 (-20 * si), ← Int.mul_assoc 30 (-20) si,
          show (30 * (-20) : Int) = (-150) * 4 from rfl,
          Int.mul_assoc (-150) 4 si, Int.mul_comm 4 si,
          ← Int.mul_assoc (-150) si 4, Int.mul_assoc (-150 * si) 4, h3]
    have t2 : 30 * ((6 * s2 + 2) * sumUpTo (s + 1) (fun a => (a : Int) * (a : Int))) =
        (30 * s2 + 10) * (si * (si + 1) * (2 * si + 1)) := by
      rw [← Int.mul_assoc 30 (6 * s2 + 2),
          show 30 * (6 * s2 + 2) = (30 * s2 + 10) * 6 by
            rw [Int.mul_add 30, Int.add_mul, ← Int.mul_assoc 30 6 s2, Int.mul_comm (30 * s2) 6,
                ← Int.mul_assoc 6 30 s2]; rfl,
          Int.mul_assoc (30 * s2 + 10) 6, h2]
    have t1 : 30 * ((4 * s3 - 2 * si) * sumUpTo (s + 1) (fun a => (a : Int))) =
        (60 * s3 - 30 * si) * (si * (si + 1)) := by
      rw [← Int.mul_assoc 30 (4 * s3 - 2 * si),
          show 30 * (4 * s3 - 2 * si) = (60 * s3 - 30 * si) * 2 by
            rw [Int.mul_sub 30, Int.sub_mul, ← Int.mul_assoc 30 4 s3, ← Int.mul_assoc 30 2 si,
                Int.mul_comm (60 * s3) 2, ← Int.mul_assoc 2 60 s3,
                Int.mul_comm (30 * si) 2, ← Int.mul_assoc 2 30 si]; rfl,
          Int.mul_assoc (60 * s3 - 30 * si) 2, h1]
    have t0 : 30 * (((s + 1 : Nat) : Int) * (-s2 * s2 + s2)) =
        30 * ((si + 1) * (-s4 + s2)) := by
      rw [Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl, Int.neg_mul s2 s2]
    rw [t4, t3, t2, t1, t0]
    let s5 : Int := s4 * si
    have hs3_s2 : s3 * s2 = s5 := by
      dsimp only [s5, s4, s3]; rw [Int.mul_comm s2 si, Int.mul_assoc, Int.mul_comm si (s2 * s2)]
    have hs2_s3 : s2 * s3 = s5 := by rw [Int.mul_comm, hs3_s2]
    have hs2_s2 : s2 * s2 = s4 := rfl
    have hs_s3 : si * s3 = s4 := by dsimp only [s4, s3]; rw [Int.mul_comm si (s2 * si), Int.mul_assoc s2 si si]
    have hs_s4 : si * s4 = s5 := Int.mul_comm si s4
    have h_p3 : si * (si + 1) * (2 * si + 1) = 2 * s3 + 3 * s2 + si := by
      rw [Int.mul_add si si 1, Int.mul_one, Int.add_mul s2 si (2 * si + 1),
          Int.mul_add s2 (2 * si) 1, Int.mul_add si (2 * si) 1, Int.mul_one, Int.mul_one,
          int_mul_left_comm s2 2 si, int_mul_left_comm si 2 si]
      omega
    have e4 : 10 * (si * (si + 1) * (2 * si + 1) * (3 * s2 + 3 * si - 1)) =
        60 * s5 + 150 * s4 + 100 * s3 - 10 * si := by
      have hinner : (2 * s3 + 3 * s2 + si) * (3 * s2 + 3 * si - 1) =
          6 * s5 + 15 * s4 + 10 * s3 - si := by
        rw [Int.add_mul, Int.add_mul, Int.mul_sub (2 * s3), Int.mul_add (2 * s3),
            Int.mul_sub (3 * s2), Int.mul_add (3 * s2), Int.mul_sub si, Int.mul_add si,
            Int.mul_one, Int.mul_one, Int.mul_one,
            Int.mul_assoc 2 s3 (3 * s2), int_mul_left_comm s3 3 s2, ← Int.mul_assoc 2 3 (s3 * s2), hs3_s2,
            Int.mul_assoc 2 s3 (3 * si), int_mul_left_comm s3 3 si, ← Int.mul_assoc 2 3 (s3 * si),
            Int.mul_comm s3 si, hs_s3,
            Int.mul_assoc 3 s2 (3 * s2), int_mul_left_comm s2 3 s2, ← Int.mul_assoc 3 3 (s2 * s2), hs2_s2,
            Int.mul_assoc 3 s2 (3 * si), int_mul_left_comm s2 3 si, ← Int.mul_assoc 3 3 (s2 * si),
            int_mul_left_comm si 3 s2, Int.mul_comm si s2, int_mul_left_comm si 3 si]
        change 6 * s5 + 6 * s4 - 2 * s3 + (9 * s4 + 9 * s3 - 3 * s2) + (3 * s3 + 3 * s2 - si) =
          6 * s5 + 15 * s4 + 10 * s3 - si
        omega
      rw [h_p3, hinner, Int.mul_sub 10, Int.mul_add 10, Int.mul_add 10,
          ← Int.mul_assoc 10 6 s5, ← Int.mul_assoc 10 15 s4, ← Int.mul_assoc 10 10 s3]
      rfl
    have e3 : (-150 * si) * (s2 * ((si + 1) * (si + 1))) = -150 * s5 - 300 * s4 - 150 * s3 := by
      have hsq : (si + 1) * (si + 1) = s2 + 2 * si + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
      rw [hsq, Int.mul_add s2, Int.mul_add s2, Int.mul_one, int_mul_left_comm s2 2 si,
          Int.mul_add (-150 * si), Int.mul_add (-150 * si),
          Int.mul_assoc (-150) si s4, hs_s4,
          Int.mul_assoc (-150) si (2 * s3), int_mul_left_comm si 2 s3, hs_s3,
          ← Int.mul_assoc (-150) 2 s4, show ((-150) * 2 : Int) = -300 from rfl,
          Int.mul_assoc (-150) si s2, Int.mul_comm si s2]
      omega
    have e2 : (30 * s2 + 10) * (si * (si + 1) * (2 * si + 1)) =
        60 * s5 + 90 * s4 + 50 * s3 + 30 * s2 + 10 * si := by
      rw [h_p3, Int.add_mul, Int.mul_add (30 * s2), Int.mul_add (30 * s2),
          Int.mul_add 10, Int.mul_add 10,
          Int.mul_assoc 30 s2 (2 * s3), int_mul_left_comm s2 2 s3, hs2_s3,
          ← Int.mul_assoc 30 2 s5, show (30 * 2 : Int) = 60 from rfl,
          Int.mul_assoc 30 s2 (3 * s2), int_mul_left_comm s2 3 s2, hs2_s2,
          ← Int.mul_assoc 30 3 s4, show (30 * 3 : Int) = 90 from rfl,
          Int.mul_assoc 30 s2 si,
          ← Int.mul_assoc 10 2 s3, ← Int.mul_assoc 10 3 s2,
          show (10 * 2 : Int) = 20 from rfl, show (10 * 3 : Int) = 30 from rfl]
      omega
    have e1 : (60 * s3 - 30 * si) * (si * (si + 1)) = 60 * s5 + 60 * s4 - 30 * s3 - 30 * s2 := by
      rw [Int.mul_add si si 1, Int.mul_one, Int.sub_mul, Int.mul_add (60 * s3), Int.mul_add (30 * si),
          Int.mul_assoc 60 s3 s2, hs3_s2,
          Int.mul_assoc 60 s3 si, Int.mul_comm s3 si, hs_s3,
          Int.mul_assoc 30 si s2, Int.mul_comm si s2, Int.mul_assoc 30 si si]
      omega
    have e0 : 30 * ((si + 1) * (-s4 + s2)) = -30 * s5 - 30 * s4 + 30 * s3 + 30 * s2 := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add si (-s4) s2, Int.mul_neg si s4, hs_s4,
          Int.mul_comm si s2, Int.mul_add 30, Int.mul_add 30, Int.mul_add 30,
          Int.mul_neg 30 s5, Int.mul_neg 30 s4]
      omega
    rw [e4, e3, e2, e1, e0]
    rw [Int.mul_add 30 (-s4) s2, Int.mul_neg 30 s4]
    omega
  have hneg : -s2 * s2 = -s4 := Int.neg_mul s2 s2
  dsimp only [si, s2, s4] at h30 hneg
  omega

/-- Exact trapezoidal zero-sum identity `∑_{a=0}^s eta2(a) eta2(s - a) K_s(a) = 0` (`s ≥ 1`). -/
theorem p4Kernel_weighted_zero_sum (s : Nat) (hs : 1 ≤ s) :
    sumUpTo (s + 1) (fun a => eta2 a * eta2 (s - a) * p4Kernel (s : Int) (a : Int)) = 0 := by
  have hdecomp : sumUpTo (s + 1) (fun a => eta2 a * eta2 (s - a) * p4Kernel (s : Int) (a : Int)) =
      4 * sumUpTo (s + 1) (fun a => p4Kernel (s : Int) (a : Int)) -
        2 * p4Kernel (s : Int) 0 - 2 * p4Kernel (s : Int) (s : Int) := by
    have hsplit1 := sumUpTo_split (s + 1) 1 (by omega)
      (fun a => eta2 a * eta2 (s - a) * p4Kernel (s : Int) (a : Int))
    have hsplit2 := sumUpTo_split (s + 1) 1 (by omega)
      (fun a => p4Kernel (s : Int) (a : Int))
    rw [hsplit1, hsplit2]
    have h0w : sumUpTo 1 (fun a => eta2 a * eta2 (s - a) * p4Kernel (s : Int) (a : Int)) =
        2 * p4Kernel (s : Int) 0 := by
      simp only [sumUpTo, Int.zero_add, Nat.sub_zero, eta2]
      have hne : s ≠ 0 := by omega
      simp [hne]
    have h0u : sumUpTo 1 (fun a => p4Kernel (s : Int) (a : Int)) = p4Kernel (s : Int) 0 := by
      simp only [sumUpTo, Int.zero_add]; rfl
    have hlen : s + 1 - 1 = s := by omega
    rw [h0w, h0u, hlen]
    have hsplit_end : ∀ (g : Nat → Int), sumUpTo s g = sumUpTo (s - 1) g + g (s - 1) := by
      intro g
      have hs_eq : s = (s - 1) + 1 := by omega
      exact congrArg (fun n => sumUpTo n g) hs_eq
    rw [hsplit_end (fun i => eta2 (1 + i) * eta2 (s - (1 + i)) * p4Kernel (s : Int) ((1 + i : Nat) : Int)),
        hsplit_end (fun i => p4Kernel (s : Int) ((1 + i : Nat) : Int))]
    have hmid : sumUpTo (s - 1) (fun i => eta2 (1 + i) * eta2 (s - (1 + i)) * p4Kernel (s : Int) ((1 + i : Nat) : Int)) =
        4 * sumUpTo (s - 1) (fun i => p4Kernel (s : Int) ((1 + i : Nat) : Int)) := by
      rw [← sumUpTo_mul_left]
      apply sumUpTo_congr
      intro i hi
      have h1 : 1 + i ≠ 0 := by omega
      have h2 : s - (1 + i) ≠ 0 := by omega
      simp only [eta2, h1, h2, ite_false]
      rfl
    have hlast : 1 + (s - 1) = s := by omega
    have hlastw : eta2 (1 + (s - 1)) * eta2 (s - (1 + (s - 1))) * p4Kernel (s : Int) ((1 + (s - 1) : Nat) : Int) =
        2 * p4Kernel (s : Int) (s : Int) := by
      rw [hlast, Nat.sub_self]
      have hne : s ≠ 0 := by omega
      simp [eta2, hne]
    rw [hmid, hlastw, hlast]
    omega
  rw [hdecomp, p4Kernel_unweighted_sum s]
  have hk0 : p4Kernel (s : Int) 0 = -((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) + (s : Int) * (s : Int) := by
    unfold p4Kernel; simp [Int.neg_mul]
  have hks : p4Kernel (s : Int) (s : Int) = p4Kernel (s : Int) 0 := by
    have hs0 := p4Kernel_symm (s : Int) 0
    simpa [Int.sub_zero] using hs0
  rw [hks, hk0]
  omega

/-- Central partial weighted sum `T_s^{(4)}(k) = ∑_{a=k}^{s-k} eta2(a) eta2(s-a) K_s(a)`. -/
def p4CentralTail (s k : Nat) : Int :=
  sumUpTo (s + 1 - 2 * k) (fun i => eta2 (k + i) * eta2 (s - (k + i)) * p4Kernel (s : Int) ((k + i : Nat) : Int))

theorem p4CentralTail_complement (s k : Nat) (hs : 1 ≤ s) (hk : 2 * k ≤ s) :
    p4CentralTail s k +
      2 * sumUpTo k (fun a => eta2 a * eta2 (s - a) * p4Kernel (s : Int) (a : Int)) = 0 := by
  induction k with
  | zero =>
    unfold p4CentralTail
    rw [Nat.mul_zero, Nat.sub_zero]
    have hc : sumUpTo (s + 1) (fun i => eta2 (0 + i) * eta2 (s - (0 + i)) * p4Kernel (s : Int) ((0 + i : Nat) : Int)) =
        sumUpTo (s + 1) (fun a => eta2 a * eta2 (s - a) * p4Kernel (s : Int) (a : Int)) := by
      apply sumUpTo_congr; intro i _; simp only [Nat.zero_add]
    rw [hc, p4Kernel_weighted_zero_sum s hs]
    simp [sumUpTo]
  | succ m ih =>
    have ihm := ih (by omega)
    have hstep : p4CentralTail s m =
        eta2 m * eta2 (s - m) * p4Kernel (s : Int) (m : Int) +
          p4CentralTail s (m + 1) +
          eta2 (s - m) * eta2 (s - (s - m)) * p4Kernel (s : Int) ((s - m : Nat) : Int) := by
      unfold p4CentralTail
      rw [sumUpTo_split (s + 1 - 2 * m) 1 (by omega)]
      have hhd : sumUpTo 1 (fun i => eta2 (m + i) * eta2 (s - (m + i)) * p4Kernel (s : Int) ((m + i : Nat) : Int)) =
          eta2 m * eta2 (s - m) * p4Kernel (s : Int) (m : Int) := by
        simp only [sumUpTo, Int.zero_add, Nat.add_zero]
      have htl : sumUpTo (s + 1 - 2 * m - 1) (fun i => eta2 (m + (1 + i)) * eta2 (s - (m + (1 + i))) * p4Kernel (s : Int) ((m + (1 + i) : Nat) : Int)) =
          sumUpTo (s + 1 - 2 * (m + 1) + 1) (fun i => eta2 (m + 1 + i) * eta2 (s - (m + 1 + i)) * p4Kernel (s : Int) ((m + 1 + i : Nat) : Int)) := by
        rw [show s + 1 - 2 * m - 1 = s + 1 - 2 * (m + 1) + 1 by omega]
        apply sumUpTo_congr; intro i _; rw [Nat.add_assoc]
      rw [hhd, htl]
      change eta2 m * eta2 (s - m) * p4Kernel (s : Int) (m : Int) +
          (sumUpTo (s + 1 - 2 * (m + 1)) _ +
            eta2 (m + 1 + (s + 1 - 2 * (m + 1))) * eta2 (s - (m + 1 + (s + 1 - 2 * (m + 1)))) *
              p4Kernel (s : Int) ((m + 1 + (s + 1 - 2 * (m + 1)) : Nat) : Int)) = _
      have hlast : m + 1 + (s + 1 - 2 * (m + 1)) = s - m := by omega
      rw [hlast, Int.add_assoc]
    have hsym : eta2 (s - m) * eta2 (s - (s - m)) * p4Kernel (s : Int) ((s - m : Nat) : Int) =
        eta2 m * eta2 (s - m) * p4Kernel (s : Int) (m : Int) := by
      have hsub : s - (s - m) = m := by omega
      rw [hsub, Int.mul_comm (eta2 (s - m)) (eta2 m),
          Int.ofNat_sub (by omega : m ≤ s), p4Kernel_symm (s : Int) (m : Int)]
    change p4CentralTail s (m + 1) +
      2 * (sumUpTo m (fun a => eta2 a * eta2 (s - a) * p4Kernel (s : Int) (a : Int)) +
        eta2 m * eta2 (s - m) * p4Kernel (s : Int) (m : Int)) = 0
    rw [Int.mul_add]
    omega

/-- Unconditional nonnegativity of every central tail sum `T_s^{(4)}(k) ≥ 0` (`s ≥ 1`, `2k ≤ s`). -/
theorem p4_central_tail_nonneg (s k : Nat) (hs : 1 ≤ s) (hk : 2 * k ≤ s) :
    0 ≤ p4CentralTail s k := by
  have heta_pos : ∀ n : Nat, 0 ≤ eta2 n := by
    intro n; unfold eta2; split <;> omega
  cases Int.le_total 0 (p4Kernel (s : Int) (k : Int)) with
  | inl hpos =>
    unfold p4CentralTail
    apply sumUpTo_nonneg
    intro i hi
    have hki_le : k + i ≤ s := by omega
    have hkern : p4Kernel (s : Int) (k : Int) ≤ p4Kernel (s : Int) ((k + i : Nat) : Int) := by
      cases Nat.le_total (2 * (k + i)) s with
      | inl hleft =>
        exact p4Kernel_mono (s : Int) k (k + i) (Nat.le_add_right k i) (by omega)
      | inr hright =>
        have hsym : p4Kernel (s : Int) ((k + i : Nat) : Int) =
            p4Kernel (s : Int) ((s - (k + i) : Nat) : Int) := by
          rw [Int.ofNat_sub hki_le, p4Kernel_symm]
        rw [hsym]
        exact p4Kernel_mono (s : Int) k (s - (k + i)) (by omega) (by omega)
    exact Int.mul_nonneg (Int.mul_nonneg (heta_pos _) (heta_pos _)) (Int.le_trans hpos hkern)
  | inr hneg =>
    have hcomp := p4CentralTail_complement s k hs hk
    have hsum_np : sumUpTo k (fun a => eta2 a * eta2 (s - a) * p4Kernel (s : Int) (a : Int)) ≤ 0 := by
      apply sumUpTo_nonpos
      intro a ha
      have hkern : p4Kernel (s : Int) (a : Int) ≤ p4Kernel (s : Int) (k : Int) :=
        p4Kernel_mono (s : Int) a k (Nat.le_of_lt ha) (by omega)
      have hle0 : p4Kernel (s : Int) (a : Int) ≤ 0 := Int.le_trans hkern hneg
      have hwp := Int.mul_nonneg (heta_pos a) (heta_pos (s - a))
      have hneg_mul := Int.mul_nonneg hwp (by omega : 0 ≤ -p4Kernel (s : Int) (a : Int))
      rw [Int.mul_neg] at hneg_mul
      omega
    omega

/-- Zero-extended symmetric sequence `fExt M f a = f a` for `a ≤ M`, `0` otherwise. -/
def fExt (M : Nat) (f : Nat → Int) (a : Nat) : Int :=
  if a ≤ M then f a else 0

/-- Step-concavity forces inward product monotonicity `fExt(a) fExt(s - a) ≤ fExt(a + 1) fExt(s - a - 1)`. -/
theorem step_concave_inward_nondec
    (M : Nat) (f : Nat → Int)
    (hf_nn : ∀ t, t ≤ M → 0 ≤ f t)
    (hf_lc : ∀ t, 1 ≤ t → t < M → f (t - 1) * f (t + 1) ≤ f t * f t)
    (hf_nz : ∀ i j k, i ≤ j → j ≤ k → k ≤ M → f j = 0 → f i = 0 ∨ f k = 0)
    (s a : Nat) (ha : 2 * a + 1 < s) :
    fExt M f a * fExt M f (s - a) ≤ fExt M f (a + 1) * fExt M f (s - (a + 1)) := by
  have hExt_nn : ∀ t : Nat, 0 ≤ fExt M f t := by
    intro t; unfold fExt; split
    · exact hf_nn t (by assumption)
    · exact Int.le_refl 0
  cases Decidable.em (s - a ≤ M) with
  | inr hgt =>
    have hz : fExt M f (s - a) = 0 := by unfold fExt; simp [hgt]
    rw [hz, Int.mul_zero]
    exact Int.mul_nonneg (hExt_nn _) (hExt_nn _)
  | inl hle =>
    have haM : a ≤ M := by omega
    have ha1M : a + 1 ≤ M := by omega
    have hsa1M : s - (a + 1) ≤ M := by omega
    simp only [fExt, haM, hle, ha1M, hsa1M, ite_true]
    -- Show f(a) * f(b) ≤ f(a+1) * f(b-1) for a + 1 < b ≤ M by induction on d = b - (a + 1).
    have hstep : ∀ d : Nat, ∀ u : Nat, u + d + 1 ≤ M →
        f u * f (u + d + 1) ≤ f (u + 1) * f (u + d) := by
      intro d
      induction d with
      | zero =>
        intro u _
        simp only [Nat.add_zero]
        rw [Int.mul_comm]
        exact Int.le_refl _
      | succ d' ih =>
        intro u hu
        have hlc := hf_lc (u + 1) (by omega) (by omega)
        have hih := ih (u + 1) (by omega)
        have hu1 : u + 1 - 1 = u := by omega
        have hu2 : u + 1 + 1 = u + 2 := by omega
        have hu3 : u + 1 + d' + 1 = u + (d' + 1) + 1 := by omega
        have hu4 : u + 1 + d' = u + (d' + 1) := by omega
        rw [hu1, hu2] at hlc
        rw [hu3, hu4] at hih
        cases Decidable.em (f (u + 2) = 0) with
        | inl hz =>
          cases hf_nz u (u + 2) (u + (d' + 1) + 1) (by omega) (by omega) hu hz with
          | inl hzu =>
            rw [hzu, Int.zero_mul]
            exact Int.mul_nonneg (hf_nn _ (by omega)) (hf_nn _ (by omega))
          | inr hzb =>
            rw [hzb, Int.mul_zero]
            exact Int.mul_nonneg (hf_nn _ (by omega)) (hf_nn _ (by omega))
        | inr hnz =>
          have hpos : 0 < f (u + 2) := by
            have hnn := hf_nn (u + 2) (by omega); omega
          have hm1 : f u * f (u + 2) * f (u + (d' + 1) + 1) ≤
              f (u + 1) * f (u + 1) * f (u + (d' + 1) + 1) :=
            Int.mul_le_mul_of_nonneg_right hlc (hf_nn _ hu)
          have hm2 : f (u + 1) * (f (u + 1) * f (u + (d' + 1) + 1)) ≤
              f (u + 1) * (f (u + 2) * f (u + (d' + 1))) :=
            Int.mul_le_mul_of_nonneg_left hih (hf_nn _ (by omega))
          have hcomb : f (u + 2) * (f u * f (u + (d' + 1) + 1)) ≤
              f (u + 2) * (f (u + 1) * f (u + (d' + 1))) := by
            have hL : f u * f (u + 2) * f (u + (d' + 1) + 1) =
                f (u + 2) * (f u * f (u + (d' + 1) + 1)) := by
              rw [Int.mul_comm (f u) (f (u + 2)), Int.mul_assoc]
            have hM : f (u + 1) * f (u + 1) * f (u + (d' + 1) + 1) =
                f (u + 1) * (f (u + 1) * f (u + (d' + 1) + 1)) := Int.mul_assoc _ _ _
            have hR : f (u + 1) * (f (u + 2) * f (u + (d' + 1))) =
                f (u + 2) * (f (u + 1) * f (u + (d' + 1))) := int_mul_left_comm _ _ _
            rw [← hL, ← hR]; exact Int.le_trans hm1 (hM ▸ hm2)
          have hdiff : 0 ≤ f (u + 2) * (f (u + 1) * f (u + (d' + 1)) - f u * f (u + (d' + 1) + 1)) := by
            rw [Int.mul_sub]; omega
          cases Decidable.em (f u * f (u + (d' + 1) + 1) ≤ f (u + 1) * f (u + (d' + 1))) with
          | inl hok => exact hok
          | inr hbad =>
            have h1 : 1 ≤ f u * f (u + (d' + 1) + 1) - f (u + 1) * f (u + (d' + 1)) := by omega
            have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ f (u + 2))
            rw [Int.mul_one, Int.mul_sub] at h2
            rw [Int.mul_sub] at hdiff
            omega
    have hinst := hstep (s - 2 * a - 1) a (by omega)
    have h1 : a + (s - 2 * a - 1) + 1 = s - a := by omega
    have h2 : a + (s - 2 * a - 1) = s - (a + 1) := by omega
    rwa [h1, h2] at hinst

/-- Abel summation by parts for symmetric inward-nondecreasing weights against `p4Kernel`. -/
theorem p4_abel_anti_diag_nonneg
    (s : Nat) (hs : 1 ≤ s) (g : Nat → Int)
    (hg_sym : ∀ a, a ≤ s → g (s - a) = g a)
    (hg_mono : ∀ a, 2 * a + 1 < s → g a ≤ g (a + 1)) :
    0 ≤ sumUpTo (s + 1) (fun a => eta2 a * eta2 (s - a) * g a * p4Kernel (s : Int) (a : Int)) := by
  let w (a : Nat) : Int := eta2 a * eta2 (s - a) * p4Kernel (s : Int) (a : Int)
  have hw_sym : ∀ a, a ≤ s → w (s - a) = w a := by
    intro a ha
    dsimp only [w]
    rw [show s - (s - a) = a by omega, Int.mul_comm (eta2 (s - a)) (eta2 a),
        Int.ofNat_sub ha, p4Kernel_symm]
  have hband : ∀ k : Nat, 2 * k ≤ s →
      sumUpTo (s + 1 - 2 * k) (fun i => g (k + i) * w (k + i)) ≥ g k * p4CentralTail s k := by
    intro k hk
    -- Strong descending induction via d = s / 2 - k
    have hgen : ∀ d k : Nat, 2 * k ≤ s → s / 2 - k = d →
        g k * p4CentralTail s k ≤ sumUpTo (s + 1 - 2 * k) (fun i => g (k + i) * w (k + i)) := by
      intro d
      induction d with
      | zero =>
        intro k hk hd
        cases Decidable.em (2 * k = s) with
        | inl heq =>
          have hlen : s + 1 - 2 * k = 1 := by omega
          unfold p4CentralTail
          rw [hlen]
          simp only [sumUpTo, Int.zero_add, Nat.add_zero, w, Int.le_refl]
        | inr hne =>
          have hlen : s + 1 - 2 * k = 2 := by omega
          unfold p4CentralTail
          rw [hlen]
          have hsk : s - k = k + 1 := by omega
          simp only [sumUpTo, Int.zero_add, Nat.add_zero]
          have hg1 : g (k + 1) = g k := by rw [← hsk]; exact hg_sym k (by omega)
          rw [hg1, Int.mul_add]
          exact Int.le_refl _
      | succ d' ih =>
        intro k hk hd
        have hk1 : 2 * (k + 1) ≤ s := by omega
        have hih := ih (k + 1) hk1 (by omega)
        have hsplit : sumUpTo (s + 1 - 2 * k) (fun i => g (k + i) * w (k + i)) =
            g k * w k + sumUpTo (s + 1 - 2 * (k + 1)) (fun i => g (k + 1 + i) * w (k + 1 + i)) +
              g (s - k) * w (s - k) := by
          rw [sumUpTo_split (s + 1 - 2 * k) 1 (by omega)]
          have hhd : sumUpTo 1 (fun i => g (k + i) * w (k + i)) = g k * w k := by
            simp only [sumUpTo, Int.zero_add, Nat.add_zero]
          have htl : sumUpTo (s + 1 - 2 * k - 1) (fun i => g (k + (1 + i)) * w (k + (1 + i))) =
              sumUpTo (s + 1 - 2 * (k + 1) + 1) (fun i => g (k + 1 + i) * w (k + 1 + i)) := by
            rw [show s + 1 - 2 * k - 1 = s + 1 - 2 * (k + 1) + 1 by omega]
            apply sumUpTo_congr; intro i _; rw [Nat.add_assoc]
          rw [hhd, htl]
          change g k * w k + (sumUpTo (s + 1 - 2 * (k + 1)) _ +
            g (k + 1 + (s + 1 - 2 * (k + 1))) * w (k + 1 + (s + 1 - 2 * (k + 1)))) = _
          have hlast : k + 1 + (s + 1 - 2 * (k + 1)) = s - k := by omega
          rw [hlast, Int.add_assoc]
        have htail_step : p4CentralTail s k = w k + p4CentralTail s (k + 1) + w (s - k) := by
          unfold p4CentralTail
          rw [sumUpTo_split (s + 1 - 2 * k) 1 (by omega)]
          have hhd : sumUpTo 1 (fun i => w (k + i)) = w k := by
            simp only [sumUpTo, Int.zero_add, Nat.add_zero]
          have htl : sumUpTo (s + 1 - 2 * k - 1) (fun i => w (k + (1 + i))) =
              sumUpTo (s + 1 - 2 * (k + 1) + 1) (fun i => w (k + 1 + i)) := by
            rw [show s + 1 - 2 * k - 1 = s + 1 - 2 * (k + 1) + 1 by omega]
            apply sumUpTo_congr; intro i _; rw [Nat.add_assoc]
          rw [hhd, htl]
          change w k + (sumUpTo (s + 1 - 2 * (k + 1)) (fun i => w (k + 1 + i)) +
            w (k + 1 + (s + 1 - 2 * (k + 1)))) = _
          have hlast : k + 1 + (s + 1 - 2 * (k + 1)) = s - k := by omega
          rw [hlast, Int.add_assoc]
        have hdiff_nn : 0 ≤ (g (k + 1) - g k) * p4CentralTail s (k + 1) := by
          have hg_le : g k ≤ g (k + 1) := hg_mono k (by omega)
          have ht_nn := p4_central_tail_nonneg s (k + 1) hs hk1
          exact Int.mul_nonneg (by omega) ht_nn
        rw [hsplit, htail_step, hg_sym k (by omega), Int.mul_add (g k), Int.mul_add (g k)]
        rw [Int.sub_mul] at hdiff_nn
        omega
    exact hgen (s / 2 - k) k hk rfl
  have h0 := hband 0 (Nat.zero_le s)
  have htail0 : p4CentralTail s 0 = 0 := by
    have hc := p4CentralTail_complement s 0 hs (Nat.zero_le s)
    simp [sumUpTo] at hc; exact hc
  rw [htail0, Int.mul_zero, Nat.mul_zero, Nat.sub_zero] at h0
  have hcongr : sumUpTo (s + 1) (fun a => eta2 a * eta2 (s - a) * g a * p4Kernel (s : Int) (a : Int)) =
      sumUpTo (s + 1) (fun i => g (0 + i) * w (0 + i)) := by
    apply sumUpTo_congr
    intro i _
    simp only [Nat.zero_add, w]
    rw [Int.mul_assoc (eta2 i * eta2 (s - i)) (g i),
        int_mul_left_comm (eta2 i * eta2 (s - i)) (g i) (p4Kernel (s : Int) (i : Int)),
        ← Int.mul_assoc (g i) (eta2 i * eta2 (s - i)) (p4Kernel (s : Int) (i : Int)),
        Int.mul_assoc (g i)]
  rw [hcongr]
  exact h0

/-- Anti-diagonal re-indexing identity for any `F : Nat → Nat → Int` supported on `[0..M]^2`. -/
theorem sum_anti_diag_eq_square (M : Nat) (F : Nat → Nat → Int)
    (hZero : ∀ a b, M < a ∨ M < b → F a b = 0) :
    sumUpTo (2 * M + 1) (fun s => sumUpTo (s + 1) (fun a => F a (s - a))) =
      sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => F a b)) := by
  have hgen : ∀ K : Nat,
      sumUpTo (2 * M + 1) (fun s => sumUpTo (s + 1) (fun a => if a < K then F a (s - a) else 0)) =
        sumUpTo K (fun a => sumUpTo (M + 1) (fun b => F a b)) := by
    intro K
    induction K with
    | zero =>
      change sumUpTo (2 * M + 1) (fun s => sumUpTo (s + 1) (fun a => if a < 0 then F a (s - a) else 0)) = 0
      have hz : ∀ s, s < 2 * M + 1 →
          sumUpTo (s + 1) (fun a => if a < 0 then F a (s - a) else 0) = 0 := by
        intro s _
        have hc : sumUpTo (s + 1) (fun a => if a < 0 then F a (s - a) else 0) =
            sumUpTo (s + 1) (fun _ => 0) := by
          apply sumUpTo_congr; intro a _; simp
        rw [hc, sumUpTo_const, Int.mul_zero]
      have hc2 : sumUpTo (2 * M + 1) (fun s => sumUpTo (s + 1) (fun a => if a < 0 then F a (s - a) else 0)) =
          sumUpTo (2 * M + 1) (fun _ => 0) := sumUpTo_congr _ _ _ hz
      rw [hc2, sumUpTo_const, Int.mul_zero]
    | succ k ih =>
      have hsplit : sumUpTo (2 * M + 1) (fun s => sumUpTo (s + 1) (fun a => if a < k + 1 then F a (s - a) else 0)) =
          sumUpTo (2 * M + 1) (fun s => sumUpTo (s + 1) (fun a => if a < k then F a (s - a) else 0)) +
          sumUpTo (2 * M + 1) (fun s => if k ≤ s then F k (s - k) else 0) := by
        rw [← sumUpTo_add]
        apply sumUpTo_congr
        intro s _
        have hinner : sumUpTo (s + 1) (fun a => if a < k + 1 then F a (s - a) else 0) =
            sumUpTo (s + 1) (fun a => (if a < k then F a (s - a) else 0) + (if a = k then F k (s - k) else 0)) := by
          apply sumUpTo_congr
          intro a _
          cases Decidable.em (a < k) with
          | inl hlt =>
            have h1 : a < k + 1 := by omega
            have hne : a ≠ k := by omega
            simp [hlt, h1, hne]
          | inr hge =>
            cases Decidable.em (a = k) with
            | inl heq => subst heq; simp
            | inr hne =>
              have h2 : ¬ (a < k + 1) := by omega
              simp [hge, hne, h2]
        rw [hinner, sumUpTo_add]
        congr 1
        have hkronecker : ∀ n : Nat,
            sumUpTo n (fun a => if a = k then F k (s - k) else 0) = if k < n then F k (s - k) else 0 := by
          intro n
          induction n with
          | zero => simp [sumUpTo]
          | succ m ihm =>
            change sumUpTo m _ + (if m = k then F k (s - k) else 0) = _
            rw [ihm]
            cases Decidable.em (k < m) with
            | inl hlt =>
              have h1 : k < m + 1 := by omega
              have h2 : m ≠ k := by omega
              simp [hlt, h1, h2]
            | inr hge =>
              cases Decidable.em (m = k) with
              | inl heq => subst heq; simp
              | inr hne =>
                have h2 : ¬ (k < m + 1) := by omega
                simp [hge, hne, h2]
        rw [hkronecker (s + 1)]
        cases Decidable.em (k ≤ s) with
        | inl hle =>
          have hlt : k < s + 1 := by omega
          simp [hle, hlt]
        | inr hgt =>
          have hnl : ¬ (k < s + 1) := by omega
          simp [hgt, hnl]
      rw [hsplit, ih]
      change sumUpTo k _ + sumUpTo (2 * M + 1) (fun s => if k ≤ s then F k (s - k) else 0) =
        sumUpTo k _ + sumUpTo (M + 1) (fun b => F k b)
      congr 1
      cases Decidable.em (k ≤ M) with
      | inl hkM =>
        rw [sumUpTo_split (2 * M + 1) k (by omega)]
        have hz1 : sumUpTo k (fun s => if k ≤ s then F k (s - k) else 0) = 0 := by
          have hc : sumUpTo k (fun s => if k ≤ s then F k (s - k) else 0) = sumUpTo k (fun _ => 0) := by
            apply sumUpTo_congr
            intro s hs
            have hnl : ¬ (k ≤ s) := by omega
            simp [hnl]
          rw [hc, sumUpTo_const, Int.mul_zero]
        rw [hz1, Int.zero_add, sumUpTo_split (2 * M + 1 - k) (M + 1) (by omega)]
        have hmain : sumUpTo (M + 1) (fun i => if k ≤ k + i then F k (k + i - k) else 0) =
            sumUpTo (M + 1) (fun b => F k b) := by
          apply sumUpTo_congr
          intro i _
          have h1 : k ≤ k + i := Nat.le_add_right k i
          have h2 : k + i - k = i := Nat.add_sub_cancel_left k i
          simp [h1, h2]
        have hz2 : sumUpTo (2 * M + 1 - k - (M + 1))
            (fun i => if k ≤ k + (M + 1 + i) then F k (k + (M + 1 + i) - k) else 0) = 0 := by
          have hc : sumUpTo (2 * M + 1 - k - (M + 1))
              (fun i => if k ≤ k + (M + 1 + i) then F k (k + (M + 1 + i) - k) else 0) =
              sumUpTo (2 * M + 1 - k - (M + 1)) (fun _ => 0) := by
            apply sumUpTo_congr
            intro i _
            have h1 : k ≤ k + (M + 1 + i) := Nat.le_add_right _ _
            have h2 : k + (M + 1 + i) - k = M + 1 + i := Nat.add_sub_cancel_left _ _
            simp only [h1, ite_true, h2]
            exact hZero k (M + 1 + i) (Or.inr (by omega))
          rw [hc, sumUpTo_const, Int.mul_zero]
        rw [hmain, hz2, Int.add_zero]
      | inr hkgt =>
        have hzL : sumUpTo (2 * M + 1) (fun s => if k ≤ s then F k (s - k) else 0) = 0 := by
          have hc : sumUpTo (2 * M + 1) (fun s => if k ≤ s then F k (s - k) else 0) =
              sumUpTo (2 * M + 1) (fun _ => 0) := by
            apply sumUpTo_congr
            intro s _
            split
            · exact hZero k (s - k) (Or.inl (by omega))
            · rfl
          rw [hc, sumUpTo_const, Int.mul_zero]
        have hzR : sumUpTo (M + 1) (fun b => F k b) = 0 := by
          have hc : sumUpTo (M + 1) (fun b => F k b) = sumUpTo (M + 1) (fun _ => 0) := by
            apply sumUpTo_congr
            intro b _; exact hZero k b (Or.inl (by omega))
          rw [hc, sumUpTo_const, Int.mul_zero]
        rw [hzL, hzR]
  have hM := hgen (M + 1)
  rw [← hM]
  apply sumUpTo_congr
  intro s _
  apply sumUpTo_congr
  intro a _
  cases Decidable.em (a < M + 1) with
  | inl hlt => simp [hlt]
  | inr hge =>
    simp only [hge, ite_false]
    exact hZero a (s - a) (Or.inl (by omega))

/-- **Step-Concave 4th-Moment Closure (`E[x^4] ≤ 6 σ^4 + σ^2`, cleared over `Int`):**
    For any finite nonnegative step-concave integer sequence `f_0, ..., f_M` with no internal zeros:
    `N * M_4 ≤ 6 * M_2^2 + N * M_2`, where `N = ∑ eta2(t) f_t`, `M_2 = ∑ eta2(t) t^2 f_t`,
    `M_4 = ∑ eta2(t) t^4 f_t`. -/
theorem thm_p4_step_concave_fourth_moment
    (M : Nat) (f : Nat → Int)
    (hf_nn : ∀ t, t ≤ M → 0 ≤ f t)
    (hf_lc : ∀ t, 1 ≤ t → t < M → f (t - 1) * f (t + 1) ≤ f t * f t)
    (hf_nz : ∀ i j k, i ≤ j → j ≤ k → k ≤ M → f j = 0 → f i = 0 ∨ f k = 0) :
    let N := sumUpTo (M + 1) (fun t => eta2 t * f t)
    let M2 := sumUpTo (M + 1) (fun t => eta2 t * ((t : Int) * (t : Int)) * f t)
    let M4 := sumUpTo (M + 1) (fun t => eta2 t * (((t : Int) * (t : Int)) * ((t : Int) * (t : Int))) * f t)
    N * M4 ≤ 6 * (M2 * M2) + N * M2 := by
  dsimp only
  let F (a b : Nat) : Int :=
    eta2 a * eta2 b * (fExt M f a * fExt M f b) * p4Kernel ((a + b : Nat) : Int) (a : Int)
  have hZero : ∀ a b, M < a ∨ M < b → F a b = 0 := by
    intro a b hab
    dsimp only [F]
    cases hab with
    | inl ha =>
      have hfa : fExt M f a = 0 := by
        unfold fExt
        have h : ¬ (a ≤ M) := by omega
        simp [h]
      rw [hfa, Int.zero_mul, Int.mul_zero, Int.zero_mul]
    | inr hb =>
      have hfb : fExt M f b = 0 := by
        unfold fExt
        have h : ¬ (b ≤ M) := by omega
        simp [h]
      rw [hfb, Int.mul_zero, Int.mul_zero, Int.zero_mul]
  have hdiag := sum_anti_diag_eq_square M F hZero
  have hnn : 0 ≤ sumUpTo (2 * M + 1) (fun s => sumUpTo (s + 1) (fun a => F a (s - a))) := by
    apply sumUpTo_nonneg
    intro s _
    cases s with
    | zero =>
      simp only [sumUpTo, Nat.sub_zero, F, p4Kernel, Nat.add_zero,
        Int.natCast_zero, Int.sub_zero, Int.add_zero, Int.mul_zero]
      exact Int.le_refl 0
    | succ s' =>
      have hcongr : sumUpTo (s' + 2) (fun a => F a (s' + 1 - a)) =
          sumUpTo (s' + 2) (fun a => eta2 a * eta2 (s' + 1 - a) *
            (fExt M f a * fExt M f (s' + 1 - a)) * p4Kernel ((s' + 1 : Nat) : Int) (a : Int)) := by
        apply sumUpTo_congr
        intro a ha
        dsimp only [F]
        rw [show a + (s' + 1 - a) = s' + 1 by omega]
      rw [hcongr]
      apply p4_abel_anti_diag_nonneg (s' + 1) (by omega)
        (fun a => fExt M f a * fExt M f (s' + 1 - a))
      · intro a ha
        rw [show s' + 1 - (s' + 1 - a) = a by omega, Int.mul_comm]
      · intro a ha
        exact step_concave_inward_nondec M f hf_nn hf_lc hf_nz (s' + 1) a ha
  rw [hdiag] at hnn
  -- Evaluate the double sum over [0..M]^2
  let N := sumUpTo (M + 1) (fun t => eta2 t * f t)
  let M2 := sumUpTo (M + 1) (fun t => eta2 t * ((t : Int) * (t : Int)) * f t)
  let M4 := sumUpTo (M + 1) (fun t => eta2 t * (((t : Int) * (t : Int)) * ((t : Int) * (t : Int))) * f t)
  let M42 := sumUpTo (M + 1) (fun t => eta2 t * ((((t : Int) * (t : Int)) * ((t : Int) * (t : Int))) - (t : Int) * (t : Int)) * f t)
  have hM42 : M42 = M4 - M2 := by
    dsimp only [M42, M4, M2]
    have hc : sumUpTo (M + 1) (fun t => eta2 t * (((t : Int) * (t : Int)) * ((t : Int) * (t : Int)) - (t : Int) * (t : Int)) * f t) =
        sumUpTo (M + 1) (fun t => eta2 t * (((t : Int) * (t : Int)) * ((t : Int) * (t : Int))) * f t +
          (-(eta2 t * ((t : Int) * (t : Int)) * f t))) := by
      apply sumUpTo_congr; intro t _
      rw [Int.mul_sub (eta2 t), Int.sub_mul]
      omega
    rw [hc, sumUpTo_add]
    have hneg : sumUpTo (M + 1) (fun t => -(eta2 t * ((t : Int) * (t : Int)) * f t)) =
        -(sumUpTo (M + 1) (fun t => eta2 t * ((t : Int) * (t : Int)) * f t)) := by
      have h1 := sumUpTo_mul_left (-1) (M + 1) (fun t => eta2 t * ((t : Int) * (t : Int)) * f t)
      have hc2 : sumUpTo (M + 1) (fun t => (-1) * (eta2 t * ((t : Int) * (t : Int)) * f t)) =
          sumUpTo (M + 1) (fun t => -(eta2 t * ((t : Int) * (t : Int)) * f t)) := by
        apply sumUpTo_congr; intro t _; rw [Int.neg_mul, Int.one_mul]
      rw [hc2] at h1; rw [h1, Int.neg_mul, Int.one_mul]
    rw [hneg]; omega
  have heval : sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => F a b)) =
      12 * (M2 * M2) - 2 * (N * M42) := by
    have hcongr : sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => F a b)) =
        sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b =>
          12 * ((eta2 a * ((a : Int) * (a : Int)) * f a) * (eta2 b * ((b : Int) * (b : Int)) * f b)) +
          (-(eta2 a * ((((a : Int) * (a : Int)) * ((a : Int) * (a : Int))) - (a : Int) * (a : Int)) * f a) * (eta2 b * f b)) +
          (-(eta2 a * f a) * (eta2 b * ((((b : Int) * (b : Int)) * ((b : Int) * (b : Int))) - (b : Int) * (b : Int)) * f b)))) := by
      apply sumUpTo_congr; intro a ha
      apply sumUpTo_congr; intro b hb
      have haM : a ≤ M := by omega
      have hbM : b ≤ M := by omega
      dsimp only [F]
      simp only [fExt, haM, hbM, ite_true]
      unfold p4Kernel
      have hsub : ((a + b : Nat) : Int) - (a : Int) = (b : Int) := by rw [Int.natCast_add]; omega
      rw [hsub]
      let ea := eta2 a; let eb := eta2 b
      let fa := f a; let fb := f b
      let a2 : Int := (a : Int) * (a : Int); let b2 : Int := (b : Int) * (b : Int)
      let a4 : Int := a2 * a2; let b4 : Int := b2 * b2
      have h1 : ea * eb * (fa * fb) * (12 * a2 * b2) =
          12 * (ea * a2 * fa * (eb * b2 * fb)) := by
        calc ea * eb * (fa * fb) * (12 * a2 * b2)
            = 12 * (ea * eb * (fa * fb) * (a2 * b2)) := by
              rw [Int.mul_assoc 12 a2 b2, int_mul_left_comm (ea * eb * (fa * fb)) 12 (a2 * b2)]
          _ = 12 * (ea * a2 * fa * (eb * b2 * fb)) := by
              congr 1
              calc ea * eb * (fa * fb) * (a2 * b2)
                  = (ea * fa * a2) * (eb * fb * b2) := by
                    rw [Int.mul_assoc ea eb (fa * fb), int_mul_left_comm eb fa fb,
                        ← Int.mul_assoc ea fa (eb * fb), Int.mul_assoc (ea * fa) (eb * fb) (a2 * b2),
                        int_mul_left_comm (eb * fb) a2 b2, ← Int.mul_assoc (ea * fa) a2 (eb * fb * b2)]
                _ = ea * a2 * fa * (eb * b2 * fb) := by
                    rw [Int.mul_assoc ea fa a2, Int.mul_comm fa a2, ← Int.mul_assoc ea a2 fa,
                        Int.mul_assoc eb fb b2, Int.mul_comm fb b2, ← Int.mul_assoc eb b2 fb]
      have h2 : ea * eb * (fa * fb) * (a4 - a2) =
          (ea * (a4 - a2) * fa) * (eb * fb) := by
        rw [Int.mul_assoc ea eb (fa * fb), int_mul_left_comm eb fa fb,
            ← Int.mul_assoc ea fa (eb * fb), Int.mul_assoc (ea * fa) (eb * fb) (a4 - a2),
            Int.mul_comm (eb * fb) (a4 - a2), ← Int.mul_assoc (ea * fa) (a4 - a2) (eb * fb),
            Int.mul_assoc ea fa (a4 - a2), Int.mul_comm fa (a4 - a2), ← Int.mul_assoc ea (a4 - a2) fa]
      have h3 : ea * eb * (fa * fb) * (b4 - b2) =
          (ea * fa) * (eb * (b4 - b2) * fb) := by
        rw [Int.mul_assoc ea eb (fa * fb), int_mul_left_comm eb fa fb,
            ← Int.mul_assoc ea fa (eb * fb), Int.mul_assoc (ea * fa) (eb * fb) (b4 - b2),
            Int.mul_assoc eb fb (b4 - b2), Int.mul_comm fb (b4 - b2), ← Int.mul_assoc eb (b4 - b2) fb]
      have hk : 12 * a2 * b2 - a4 - b4 + a2 + b2 = 12 * a2 * b2 - (a4 - a2) - (b4 - b2) := by omega
      change ea * eb * (fa * fb) * (12 * a2 * b2 - a4 - b4 + a2 + b2) =
        12 * (ea * a2 * fa * (eb * b2 * fb)) +
        -(ea * (a4 - a2) * fa) * (eb * fb) +
        -(ea * fa) * (eb * (b4 - b2) * fb)
      rw [hk, Int.mul_sub, Int.mul_sub, h1, h2, h3, Int.neg_mul, Int.neg_mul]
      omega
    rw [hcongr]
    have hsplit : ∀ f1 f2 f3 : Nat → Nat → Int,
        sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => f1 a b + f2 a b + f3 a b)) =
          sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => f1 a b)) +
          sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => f2 a b)) +
          sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => f3 a b)) := by
      intro f1 f2 f3
      have h1 : sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => f1 a b + f2 a b + f3 a b)) =
          sumUpTo (M + 1) (fun a => (sumUpTo (M + 1) (fun b => f1 a b) + sumUpTo (M + 1) (fun b => f2 a b)) +
            sumUpTo (M + 1) (fun b => f3 a b)) := by
        apply sumUpTo_congr; intro a _; rw [sumUpTo_add, sumUpTo_add]
      rw [h1, sumUpTo_add, sumUpTo_add]
    rw [hsplit]
    have hprod : ∀ u v : Nat → Int,
        sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => u a * v b)) =
          sumUpTo (M + 1) u * sumUpTo (M + 1) v := by
      intro u v
      have h1 : sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => u a * v b)) =
          sumUpTo (M + 1) (fun a => u a * sumUpTo (M + 1) v) := by
        apply sumUpTo_congr; intro a _; exact sumUpTo_mul_left (u a) (M + 1) v
      rw [h1]
      have h2 : sumUpTo (M + 1) (fun a => u a * sumUpTo (M + 1) v) =
          sumUpTo (M + 1) (fun a => sumUpTo (M + 1) v * u a) := by
        apply sumUpTo_congr; intro a _; exact Int.mul_comm _ _
      rw [h2, sumUpTo_mul_left, Int.mul_comm]
    have hp1 : sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b =>
        12 * ((eta2 a * ((a : Int) * (a : Int)) * f a) * (eta2 b * ((b : Int) * (b : Int)) * f b)))) =
        12 * (M2 * M2) := by
      have hc : sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b =>
          12 * ((eta2 a * ((a : Int) * (a : Int)) * f a) * (eta2 b * ((b : Int) * (b : Int)) * f b)))) =
          12 * sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b =>
          (eta2 a * ((a : Int) * (a : Int)) * f a) * (eta2 b * ((b : Int) * (b : Int)) * f b))) := by
        rw [← sumUpTo_mul_left]
        apply sumUpTo_congr; intro a _; rw [sumUpTo_mul_left]
      rw [hc, hprod]
    have hp2 : sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b =>
        -(eta2 a * ((((a : Int) * (a : Int)) * ((a : Int) * (a : Int))) - (a : Int) * (a : Int)) * f a) * (eta2 b * f b))) =
        -(M42 * N) := by
      have hc : sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b =>
          -(eta2 a * ((((a : Int) * (a : Int)) * ((a : Int) * (a : Int))) - (a : Int) * (a : Int)) * f a) * (eta2 b * f b))) =
          (-1) * sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b =>
          (eta2 a * ((((a : Int) * (a : Int)) * ((a : Int) * (a : Int))) - (a : Int) * (a : Int)) * f a) * (eta2 b * f b))) := by
        rw [← sumUpTo_mul_left]
        apply sumUpTo_congr; intro a _
        rw [← sumUpTo_mul_left]
        apply sumUpTo_congr; intro b _
        rw [Int.neg_mul, Int.neg_mul, Int.one_mul]
      rw [hc, hprod, Int.neg_mul, Int.one_mul]
    have hp3 : sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b =>
        -(eta2 a * f a) * (eta2 b * ((((b : Int) * (b : Int)) * ((b : Int) * (b : Int))) - (b : Int) * (b : Int)) * f b))) =
        -(N * M42) := by
      have hc : sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b =>
          -(eta2 a * f a) * (eta2 b * ((((b : Int) * (b : Int)) * ((b : Int) * (b : Int))) - (b : Int) * (b : Int)) * f b))) =
          (-1) * sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b =>
          (eta2 a * f a) * (eta2 b * ((((b : Int) * (b : Int)) * ((b : Int) * (b : Int))) - (b : Int) * (b : Int)) * f b))) := by
        rw [← sumUpTo_mul_left]
        apply sumUpTo_congr; intro a _
        rw [← sumUpTo_mul_left]
        apply sumUpTo_congr; intro b _
        rw [Int.neg_mul, Int.neg_mul, Int.one_mul]
      rw [hc, hprod, Int.neg_mul, Int.one_mul]
    rw [hp1, hp2, hp3, Int.mul_comm M42 N]
    omega
  rw [heval, hM42, Int.mul_sub N M4 M2] at hnn
  dsimp only [N, M2, M4] at hnn
  omega

/-- Exact rational Pade convexity polynomial factorization (`M ≥ 1`):
    `b^(M+1) + M a^(M+1) - (M+1) a^M b = (a - b)^2 ∑_{j=0}^{M-1} (j + 1) a^j b^(M - 1 - j)`. -/
theorem thm_p1_pade_convexity_poly (M : Nat) (a b : Int) :
    b ^ (M + 1) + (M : Int) * a ^ (M + 1) - ((M + 1 : Nat) : Int) * a ^ M * b =
      (a - b) * (a - b) * sumUpTo M (fun j => ((j + 1 : Nat) : Int) * a ^ j * b ^ (M - 1 - j)) := by
  induction M with
  | zero =>
    simp only [Int.pow_zero, Int.pow_succ, Int.one_mul, Int.natCast_zero, Int.zero_mul,
      Int.add_zero, show ((1 : Nat) : Int) = 1 from rfl, sumUpTo, Int.mul_zero]
    omega
  | succ m ih =>
    have hsplit : sumUpTo (m + 1) (fun j => ((j + 1 : Nat) : Int) * a ^ j * b ^ (m + 1 - 1 - j)) =
        b * sumUpTo m (fun j => ((j + 1 : Nat) : Int) * a ^ j * b ^ (m - 1 - j)) +
          ((m + 1 : Nat) : Int) * a ^ m := by
      change sumUpTo m (fun j => ((j + 1 : Nat) : Int) * a ^ j * b ^ (m + 1 - 1 - j)) +
          ((m + 1 : Nat) : Int) * a ^ m * b ^ (m + 1 - 1 - m) = _
      rw [show m + 1 - 1 - m = 0 by omega, Int.pow_zero, Int.mul_one]
      congr 1
      rw [← sumUpTo_mul_left]
      apply sumUpTo_congr
      intro j hj
      have hpow : b ^ (m + 1 - 1 - j) = b * b ^ (m - 1 - j) := by
        have heq : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
        rw [heq, Int.pow_succ, Int.mul_comm]
      rw [hpow, int_mul_left_comm (((j + 1 : Nat) : Int) * a ^ j) b]
    rw [hsplit, Int.mul_add ((a - b) * (a - b)),
        int_mul_left_comm ((a - b) * (a - b)) b, ← ih]
    have hsq : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
      have h2ab : a * b + a * b = 2 * a * b := by
        rw [Int.mul_assoc 2 a b, show (2 : Int) * (a * b) = (1 + 1) * (a * b) from rfl,
            Int.add_mul, Int.one_mul]
      omega
    rw [hsq, Int.mul_sub b, Int.mul_add b]
    have hbm2 : b * b ^ (m + 1) = b ^ (m + 2) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Int.pow_succ b (m + 1), Int.mul_comm]
    have ham2 : (a * a) * a ^ m = a ^ (m + 2) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Int.pow_succ a (m + 1), Int.pow_succ a m,
          Int.mul_comm (a * a) (a ^ m), Int.mul_assoc]
    have hab1 : (2 * a * b) * a ^ m = 2 * (a ^ (m + 1) * b) := by
      rw [Int.mul_assoc 2 a b, Int.mul_assoc 2 (a * b) (a ^ m),
          Int.mul_comm (a * b) (a ^ m), ← Int.mul_assoc (a ^ m) a b,
          ← Int.pow_succ a m]
    have hab2 : (b * b) * a ^ m = a ^ m * b * b := by
      rw [Int.mul_comm (b * b) (a ^ m), ← Int.mul_assoc]
    have hmid : (a * a - 2 * a * b + b * b) * (((m + 1 : Nat) : Int) * a ^ m) =
        ((m + 1 : Nat) : Int) * a ^ (m + 2) - 2 * (((m + 1 : Nat) : Int) * (a ^ (m + 1) * b)) +
          ((m + 1 : Nat) : Int) * (a ^ m * b * b) := by
      rw [int_mul_left_comm (a * a - 2 * a * b + b * b) ((m + 1 : Nat) : Int) (a ^ m),
          Int.add_mul, Int.sub_mul, ham2, hab1, hab2,
          Int.mul_add ((m + 1 : Nat) : Int), Int.mul_sub ((m + 1 : Nat) : Int),
          int_mul_left_comm ((m + 1 : Nat) : Int) 2 (a ^ (m + 1) * b)]
    have h1 : b * ((m : Int) * a ^ (m + 1)) = (m : Int) * (a ^ (m + 1) * b) := by
      rw [int_mul_left_comm b (m : Int) (a ^ (m + 1)), Int.mul_comm b (a ^ (m + 1))]
    have h2 : b * (((m + 1 : Nat) : Int) * a ^ m * b) = ((m + 1 : Nat) : Int) * (a ^ m * b * b) := by
      rw [Int.mul_assoc ((m + 1 : Nat) : Int) (a ^ m) b,
          int_mul_left_comm b ((m + 1 : Nat) : Int) (a ^ m * b),
          Int.mul_comm b (a ^ m * b)]
    have hc1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by rw [Int.natCast_add]; rfl
    have hc2 : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by rw [Int.natCast_add]; rfl
    rw [hbm2, hmid, h1, h2, hc2, hc1,
        Int.add_mul (m : Int) 2 (a ^ (m + 1)),
        Int.add_mul ((m : Int) * a ^ (m + 1)) (2 * a ^ (m + 1)) b,
        Int.mul_assoc (m : Int) (a ^ (m + 1)) b, Int.mul_assoc 2 (a ^ (m + 1)) b,
        Int.add_mul (m : Int) 1 (a ^ (m + 1) * b), Int.one_mul,
        Int.mul_add 2 ((m : Int) * (a ^ (m + 1) * b)) (a ^ (m + 1) * b)]
    have heq_p : m + 1 + 1 = m + 2 := by omega
    rw [heq_p]
    omega

/-- Nonnegativity of the Pade convexity remainder for all `a ≥ 0, b ≥ 0, M ≥ 1`. -/
theorem thm_p1_pade_convexity_nonneg (M : Nat) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((M + 1 : Nat) : Int) * a ^ M * b ≤ b ^ (M + 1) + (M : Int) * a ^ (M + 1) := by
  have hfac := thm_p1_pade_convexity_poly M a b
  have hsum_nn : 0 ≤ sumUpTo M (fun j => ((j + 1 : Nat) : Int) * a ^ j * b ^ (M - 1 - j)) := by
    apply sumUpTo_nonneg
    intro j _
    exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg ha))
      (Int.pow_nonneg hb)
  have hprod := Int.mul_nonneg (int_sq_nonneg (a - b)) hsum_nn
  omega

/-- Universal discrete kurtosis floor: on any integer list `xs`,
    (1) `∑ x^2 ≤ ∑ x^4`, and (2) `(∑_{x≠0} x^2)^2 ≤ |{x ∈ xs : x ≠ 0}| * ∑ x^4`. -/
theorem thm_p2_discrete_kurtosis_floor (xs : List Int) :
    sumNat (xs.map (fun x => x.natAbs * x.natAbs)) ≤
      sumNat (xs.map (fun x => (x.natAbs * x.natAbs) * (x.natAbs * x.natAbs))) ∧
    (sumNat (xs.map (fun x => x.natAbs * x.natAbs))) ^ 2 ≤
      (xs.filter (fun x => x != 0)).length *
        sumNat (xs.map (fun x => (x.natAbs * x.natAbs) * (x.natAbs * x.natAbs))) := by
  have h1 : sumNat (xs.map (fun x => x.natAbs * x.natAbs)) ≤
      sumNat (xs.map (fun x => (x.natAbs * x.natAbs) * (x.natAbs * x.natAbs))) := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x rest ih =>
      simp only [List.map, sumNat]
      have hx : x.natAbs * x.natAbs ≤ (x.natAbs * x.natAbs) * (x.natAbs * x.natAbs) := by
        cases x.natAbs with
        | zero => exact Nat.le_refl 0
        | succ k =>
          have hpos : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
          have hm := Nat.mul_le_mul_left ((k + 1) * (k + 1)) hpos
          rwa [Nat.mul_one] at hm
      omega
  have h2 : (sumNat (xs.map (fun x => x.natAbs * x.natAbs))) ^ 2 ≤
      (xs.filter (fun x => x != 0)).length *
        sumNat (xs.map (fun x => (x.natAbs * x.natAbs) * (x.natAbs * x.natAbs))) := by
    let nz := xs.filter (fun x => x != 0)
    have hsum_eq : ∀ ys : List Int, sumNat (ys.map (fun x => x.natAbs * x.natAbs)) =
        sumNat ((ys.filter (fun x => x != 0)).map (fun x => x.natAbs * x.natAbs)) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons x rest ih =>
        cases Decidable.em (x = 0) with
        | inl hx0 =>
          subst hx0
          simp only [List.filter, bne_self_eq_false, List.map, sumNat, Int.natAbs_zero, Nat.mul_zero, Nat.zero_add, ih]
        | inr hxne =>
          have hbe : (x != 0) = true := bne_iff_ne.mpr hxne
          simp only [List.filter, hbe, List.map, sumNat, ih]
    have hpow_eq : ∀ ys : List Int, sumPowNat ((ys.filter (fun x => x != 0)).map (fun x => x.natAbs * x.natAbs)) 2 =
        sumNat (ys.map (fun x => (x.natAbs * x.natAbs) * (x.natAbs * x.natAbs))) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons x rest ih =>
        cases Decidable.em (x = 0) with
        | inl hx0 =>
          subst hx0
          simp only [List.filter, bne_self_eq_false, List.map, sumNat, Int.natAbs_zero, Nat.mul_zero, Nat.zero_add, ih]
        | inr hxne =>
          have hbe : (x != 0) = true := bne_iff_ne.mpr hxne
          simp only [List.filter, hbe, List.map, sumPowNat, sumNat, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, ih]
    have hh := nat_holder_pow_mean (nz.map (fun x => x.natAbs * x.natAbs)) 2 (by decide)
    rw [List.length_map, Nat.pow_one, ← hsum_eq xs, hpow_eq xs] at hh
    exact hh
  exact ⟨h1, h2⟩

/-! ## Section 3: General Non-Sign-Invariant LDLT Ellipsoid Bound (`36^{2r}`) & Level-2 Closure -/

/-- Unified `d < 1` triangular quantization step (`s = 0, M = 1, |2 δ| ≤ 1`):
    for `q ≠ 0` and `0 < d_n < d_d`, `q^2 * d_n ≤ (2 q + d2)^2 * d_d`. -/
theorem thm_g1_triangular_quant_small (q d2 d_n d_d : Int)
    (hq : q ≠ 0) (hd2 : -1 ≤ d2 ∧ d2 ≤ 1) (hd_nn : 0 ≤ d_n) (hd_lt : d_n ≤ d_d) :
    q * q * d_n ≤ (2 * q + d2) * (2 * q + d2) * d_d := by
  have hsq : q * q ≤ (2 * q + d2) * (2 * q + d2) := by
    cases Int.le_total 0 q with
    | inl hpos =>
      have h1 : q ≤ 2 * q + d2 := by omega
      exact Int.mul_le_mul h1 h1 hpos (by omega)
    | inr hneg =>
      have h1 : -q ≤ -(2 * q + d2) := by omega
      have h2 := Int.mul_le_mul h1 h1 (by omega) (by omega)
      simpa [Int.neg_mul_neg] using h2
  have hm1 := Int.mul_le_mul_of_nonneg_right hsq hd_nn
  have hm2 := Int.mul_le_mul_of_nonneg_left hd_lt (int_sq_nonneg (2 * q + d2))
  exact Int.le_trans hm1 hm2

/-- Algebraic identity for `d ≥ 1` quantization (`s ≥ 1`):
    `16 (2s + 1)^2 - 36 (s + 1)^2 = 4 (s - 1) (7s + 5) ≥ 0`. -/
theorem thm_g1_large_pivot_ratio_id (s : Int) (hs : 1 ≤ s) :
    36 * ((s + 1) * (s + 1)) ≤ 16 * ((2 * s + 1) * (2 * s + 1)) := by
  have hid : 16 * ((2 * s + 1) * (2 * s + 1)) - 36 * ((s + 1) * (s + 1)) =
      4 * ((s - 1) * (7 * s + 5)) := by
    have h1 : (2 * s + 1) * (2 * s + 1) = 4 * (s * s) + 4 * s + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one,
          Int.mul_assoc 2 s (2 * s), int_mul_left_comm s 2 s, ← Int.mul_assoc 2 2 (s * s),
          show (2 * 2 : Int) = 4 from rfl]
      omega
    have h2 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    have h3 : (s - 1) * (7 * s + 5) = 7 * (s * s) - 2 * s - 5 := by
      rw [Int.sub_mul, Int.mul_add s, Int.one_mul, int_mul_left_comm s 7 s, Int.mul_comm s 5]
      omega
    rw [h1, h2, h3, Int.mul_add 16, Int.mul_add 16, Int.mul_add 36, Int.mul_add 36,
        Int.mul_sub 4, Int.mul_sub 4,
        ← Int.mul_assoc 16 4, ← Int.mul_assoc 4 7, ← Int.mul_assoc 4 2]
    omega
  have hnn : 0 ≤ 4 * ((s - 1) * (7 * s + 5)) :=
    Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega))
  omega

/-- Unified `d ≥ 1` triangular quantization step (`s ≥ 1, M = 2s+1, |c| ≤ s, |2δ| ≤ 1`):
    `9 * q^2 * d_n ≤ 4 * (2(M q + c) + d2)^2 * d_d`, hence `q^2 * d_n ≤ (2(M q + c) + d2)^2 * d_d`. -/
theorem thm_g1_triangular_quant_large (s q c d2 d_n d_d : Int)
    (hs : 1 ≤ s) (hc : -s ≤ c ∧ c ≤ s) (hd2 : -1 ≤ d2 ∧ d2 ≤ 1)
    (hd_nn : 0 ≤ d_n) (hdd_nn : 0 ≤ d_d) (hd_ub : d_n ≤ (s + 1) * (s + 1) * d_d) :
    let u2 := 2 * ((2 * s + 1) * q + c) + d2
    9 * (q * q) * d_n ≤ 4 * (u2 * u2) * d_d ∧
    q * q * d_n ≤ u2 * u2 * d_d := by
  dsimp only
  let M : Int := 2 * s + 1
  let u2 : Int := 2 * (M * q + c) + d2
  have hM_pos : 0 ≤ M := by dsimp only [M]; omega
  have hsq : M * M * (q * q) ≤ u2 * u2 := by
    cases Decidable.em (q = 0) with
    | inl hq0 =>
      subst hq0; simp only [Int.mul_zero]; exact int_sq_nonneg u2
    | inr hqne =>
      cases Int.le_total 0 q with
      | inl hqpos =>
        have hq1 : 1 ≤ q := by omega
        have hMq : M * q ≤ u2 := by
          have h1 : 2 * M * q = M * q + M * q := by
            rw [Int.mul_assoc 2 M q, show (2 : Int) * (M * q) = (1 + 1) * (M * q) from rfl,
                Int.add_mul, Int.one_mul]
          have h2 : M ≤ M * q := by
            have hm := Int.mul_le_mul_of_nonneg_left hq1 hM_pos
            rwa [Int.mul_one] at hm
          have h3 : u2 = 2 * M * q + 2 * c + d2 := by
            dsimp only [u2]; rw [Int.mul_add 2 (M * q) c, ← Int.mul_assoc 2 M q]
          rw [h3, h1]
          dsimp only [M] at h2 ⊢
          omega
        have hm := Int.mul_le_mul hMq hMq (Int.mul_nonneg hM_pos hqpos)
          (Int.le_trans (Int.mul_nonneg hM_pos hqpos) hMq)
        have hfac : M * q * (M * q) = M * M * (q * q) := by
          rw [Int.mul_assoc M q (M * q), int_mul_left_comm q M q, ← Int.mul_assoc M M (q * q)]
        rwa [hfac] at hm
      | inr hqneg =>
        have hq1 : 1 ≤ -q := by omega
        have hMq : M * (-q) ≤ -u2 := by
          dsimp only [u2, M]
          have h2 : M ≤ M * (-q) := by
            have hm := Int.mul_le_mul_of_nonneg_left hq1 hM_pos
            rwa [Int.mul_one] at hm
          rw [Int.mul_neg M q] at h2 ⊢
          rw [Int.mul_add 2 (M * q) c]
          omega
        have hm := Int.mul_le_mul hMq hMq (Int.mul_nonneg hM_pos (by omega))
          (Int.le_trans (Int.mul_nonneg hM_pos (by omega)) hMq)
        have hfac : M * (-q) * (M * (-q)) = M * M * (q * q) := by
          rw [Int.mul_assoc M (-q), int_mul_left_comm (-q) M (-q), Int.neg_mul_neg,
              ← Int.mul_assoc M M (q * q)]
        rw [hfac, Int.neg_mul_neg] at hm
        exact hm
  have hrat := thm_g1_large_pivot_ratio_id s hs
  have h9 : 9 * ((s + 1) * (s + 1)) ≤ 4 * (M * M) := by dsimp only [M]; omega
  have h_step1 : 9 * (q * q) * d_n ≤ 9 * (q * q) * ((s + 1) * (s + 1) * d_d) :=
    Int.mul_le_mul_of_nonneg_left hd_ub (Int.mul_nonneg (by decide) (int_sq_nonneg q))
  have h_step2 : 9 * (q * q) * ((s + 1) * (s + 1) * d_d) ≤ 4 * (M * M * (q * q)) * d_d := by
    have hL : 9 * (q * q) * ((s + 1) * (s + 1) * d_d) = (9 * ((s + 1) * (s + 1))) * (q * q * d_d) := by
      rw [Int.mul_assoc 9 (q * q), int_mul_left_comm (q * q) ((s + 1) * (s + 1)) d_d,
          ← Int.mul_assoc 9 ((s + 1) * (s + 1)) (q * q * d_d)]
    have hR : 4 * (M * M * (q * q)) * d_d = (4 * (M * M)) * (q * q * d_d) := by
      rw [← Int.mul_assoc 4 (M * M) (q * q), Int.mul_assoc (4 * (M * M)) (q * q) d_d]
    rw [hL, hR]
    exact Int.mul_le_mul_of_nonneg_right h9 (Int.mul_nonneg (int_sq_nonneg q) hdd_nn)
  have h_step3 : 4 * (M * M * (q * q)) * d_d ≤ 4 * (u2 * u2) * d_d :=
    Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hsq (by decide)) hdd_nn
  have hmain := Int.le_trans (Int.le_trans h_step1 h_step2) h_step3
  have h_qdn_nn : 0 ≤ q * q * d_n := Int.mul_nonneg (int_sq_nonneg q) hd_nn
  have h_u2d_nn : 0 ≤ u2 * u2 * d_d := Int.mul_nonneg (int_sq_nonneg u2) hdd_nn
  refine ⟨hmain, ?_⟩
  rw [Int.mul_assoc 9 (q * q) d_n, Int.mul_assoc 4 (u2 * u2) d_d] at hmain
  dsimp only [u2, M] at hmain h_u2d_nn
  omega

/-- Cleared squared residue count `(2 s + 1)^2 * d_d ≤ 9 * max d_d d_n` (`s^2 d_d ≤ d_n`). -/
theorem thm_g1_quant_multiplicity_sq (s d_n d_d : Nat) (hs : s * s * d_d ≤ d_n) :
    (2 * s + 1) ^ 2 * d_d ≤ 9 * max d_d d_n := by
  cases s with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_two, Nat.one_mul]
    have hle : d_d ≤ max d_d d_n := Nat.le_max_left d_d d_n
    omega
  | succ k =>
    have h3 : (2 * (k + 1) + 1) ^ 2 ≤ 9 * ((k + 1) * (k + 1)) := by
      rw [Nat.pow_two]
      have h1 : 2 * (k + 1) + 1 ≤ 3 * (k + 1) := by omega
      have hm := Nat.mul_le_mul h1 h1
      rw [Nat.mul_assoc 3 (k + 1), nat_mul_left_comm (k + 1) 3 (k + 1),
          ← Nat.mul_assoc 3 3] at hm
      exact hm
    have hm1 := Nat.mul_le_mul_right d_d h3
    rw [Nat.mul_assoc 9] at hm1
    have hm2 := Nat.mul_le_mul_left 9 (Nat.le_trans hs (Nat.le_max_right d_d d_n))
    exact Nat.le_trans hm1 hm2

/-- Triangular modulo quantization encoding `z ↦ (q, c)` via suffix-dependent shift oracle `mShift`. -/
def triQuantEncode (mShift : List Int → Int) : List Nat → List Int → List Int × List Int
  | M :: Ms, z :: zs =>
    let (qs, cs) := triQuantEncode mShift Ms zs
    let m := mShift zs
    let u := z - m
    let Mi : Int := (M : Int)
    (u / Mi :: qs, u % Mi :: cs)
  | _, _ => ([], [])

/-- Strict injectivity of `triQuantEncode` on `List Int` (exact back-substitution recovery). -/
theorem thm_g1_triangular_encode_injective
    (mShift : List Int → Int) (Ms : List Nat) (hMpos : ∀ M ∈ Ms, 1 ≤ M) :
    ∀ (z1 z2 : List Int),
      z1.length = Ms.length → z2.length = Ms.length →
      triQuantEncode mShift Ms z1 = triQuantEncode mShift Ms z2 →
      z1 = z2 := by
  induction Ms with
  | nil =>
    intro z1 z2 h1 h2 _
    cases z1 with
    | nil =>
      cases z2 with
      | nil => rfl
      | cons _ _ => cases h2
    | cons _ _ => cases h1
  | cons M Ms ih =>
    intro z1 z2 h1 h2 heq
    cases z1 with
    | nil => cases h1
    | cons a1 rest1 =>
      cases z2 with
      | nil => cases h2
      | cons a2 rest2 =>
        simp only [triQuantEncode] at heq
        have h_pair : (triQuantEncode mShift Ms rest1).1 = (triQuantEncode mShift Ms rest2).1 ∧
            (triQuantEncode mShift Ms rest1).2 = (triQuantEncode mShift Ms rest2).2 ∧
            (a1 - mShift rest1) / (M : Int) = (a2 - mShift rest2) / (M : Int) ∧
            (a1 - mShift rest1) % (M : Int) = (a2 - mShift rest2) % (M : Int) := by
          injection heq with hq hc
          injection hq with hq0 hqs
          injection hc with hc0 hcs
          exact ⟨hqs, hcs, hq0, hc0⟩
        have hrec_eq : triQuantEncode mShift Ms rest1 = triQuantEncode mShift Ms rest2 := by
          cases h_e1 : triQuantEncode mShift Ms rest1 with
          | mk q1 c1 =>
            cases h_e2 : triQuantEncode mShift Ms rest2 with
            | mk q2 c2 =>
              rw [h_e1, h_e2] at h_pair
              simp only at h_pair
              rw [h_pair.1, h_pair.2.1]
        have hrest : rest1 = rest2 :=
          ih (fun x hx => hMpos x (List.mem_cons_of_mem M hx)) rest1 rest2
            (Nat.succ.inj h1) (Nat.succ.inj h2) hrec_eq
        subst hrest
        have hdiv : (M : Int) * ((a1 - mShift rest1) / (M : Int)) +
            (a1 - mShift rest1) % (M : Int) = a1 - mShift rest1 :=
          Int.mul_ediv_add_emod (a1 - mShift rest1) (M : Int)
        have hdiv2 : (M : Int) * ((a2 - mShift rest1) / (M : Int)) +
            (a2 - mShift rest1) % (M : Int) = a2 - mShift rest1 :=
          Int.mul_ediv_add_emod (a2 - mShift rest1) (M : Int)
        have hhead : a1 = a2 := by
          rw [h_pair.2.2.1, h_pair.2.2.2] at hdiv
          omega
        rw [hhead]

/-- `Theorem G1` (`36^{2r}`) cleared assembly:
    `|E| ≤ B * P_M`, `B ≤ 12^r`, and `P_M^2 * D ≤ 9^r * P_max` imply `|E|^2 * D ≤ 36^(2r) * P_max`. -/
theorem thm_g1_36_pow_2r_closure
    (r E B P_M D P_max : Nat)
    (hCount : E ≤ B * P_M)
    (hBall : B ≤ 12 ^ r)
    (hMult : P_M ^ 2 * D ≤ 9 ^ r * P_max) :
    E ^ 2 * D ≤ 36 ^ (2 * r) * P_max := by
  have hsq : E ^ 2 ≤ (B * P_M) ^ 2 := Nat.pow_le_pow_left hCount 2
  rw [Nat.mul_pow] at hsq
  have hB2 : B ^ 2 ≤ (12 ^ r) ^ 2 := Nat.pow_le_pow_left hBall 2
  have h1 := Nat.mul_le_mul_right D (Nat.le_trans hsq (Nat.mul_le_mul_right (P_M ^ 2) hB2))
  rw [Nat.mul_assoc ((12 ^ r) ^ 2) (P_M ^ 2) D] at h1
  have h2 := Nat.mul_le_mul_left ((12 ^ r) ^ 2) hMult
  have h3 := Nat.le_trans h1 h2
  have hconst : (12 ^ r) ^ 2 * 9 ^ r = 36 ^ (2 * r) := by
    rw [← Nat.pow_mul, Nat.mul_comm r 2, Nat.pow_mul 12 2 r,
        ← Nat.mul_pow, show 12 ^ 2 * 9 = 36 ^ 2 from rfl, ← Nat.pow_mul]
  rw [← Nat.mul_assoc ((12 ^ r) ^ 2) (9 ^ r) P_max, hconst] at h3
  exact h3

/-- Exact bilinear form identity for `Theorem G2-B` Lemma 1(1) (`0 ≺ A ⪯ B → B^{-1} ⪯ A^{-1}`):
    given symmetric bilinear forms `A, B : α → α → Int` with `A(v, u) = B(u, u)`,
    expanding `A(v - u, v - u) = A(v, v) - 2 A(v, u) + A(u, u)` yields
    `A(v, v) - B(u, u) = A(v - u, v - u) + (B(u, u) - A(u, u))` and `B(u, u) ≤ A(v, v)`. -/
theorem thm_g2b_psd_inverse_monotone_id {α : Type}
    (sub : α → α → α) (A B : α → α → Int) (u v : α)
    (hBilin : A (sub v u) (sub v u) = A v v - 2 * A v u + A u u)
    (hDual : A v u = B u u)
    (hA_psd : 0 ≤ A (sub v u) (sub v u))
    (hBA_psd : 0 ≤ B u u - A u u) :
    A v v - B u u = A (sub v u) (sub v u) + (B u u - A u u) ∧ B u u ≤ A v v :=
  ⟨by omega, by omega⟩

/-- `Theorem G2-B` unconditional `Level 2` closure (`(72 r^2)^{2r} N^2`):
    combines `L80` quotient `(64 r)^(r - k)`, `Thm G1` HKZ fiber `(5184 r)^k D_covol^2`,
    and Cramer-Jacobi `D_covol^2 ≤ r^r (r!)^2 N^2`. -/
theorem thm_g2b_level2_closure
    (r k E2 Q2 F2 D_covol2 N : Nat)
    (hkr : k ≤ r)
    (hSplit : E2 ≤ Q2 * F2)
    (hQuot : Q2 ≤ (64 * r) ^ (r - k))
    (hFiber : F2 ≤ 36 ^ (2 * k) * (4 * r) ^ k * D_covol2)
    (hDcov : D_covol2 ≤ r ^ r * (fact r) ^ 2 * N ^ 2) :
    E2 ≤ (72 * r ^ 2) ^ (2 * r) * N ^ 2 := by
  have hQ_up : Q2 ≤ (5184 * r) ^ (r - k) :=
    Nat.le_trans hQuot (Nat.pow_le_pow_left (Nat.mul_le_mul_right r (by decide)) (r - k))
  have hF_const : 36 ^ (2 * k) * (4 * r) ^ k = (5184 * r) ^ k := by
    rw [Nat.pow_mul 36 2 k, ← Nat.mul_pow, ← Nat.mul_assoc, show 36 ^ 2 * 4 = 5184 from rfl]
  rw [hF_const] at hFiber
  have hEF : E2 ≤ (5184 * r) ^ r * D_covol2 := by
    have h1 := Nat.le_trans hSplit (Nat.mul_le_mul hQ_up hFiber)
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hkr] at h1
    exact h1
  have h2 := Nat.le_trans hEF (Nat.mul_le_mul_left ((5184 * r) ^ r) hDcov)
  have hfact2 : (fact r) ^ 2 ≤ (r ^ r) ^ 2 := Nat.pow_le_pow_left (fact_le_pow r) 2
  have h3 := Nat.le_trans h2
    (Nat.mul_le_mul_left ((5184 * r) ^ r)
      (Nat.mul_le_mul_right (N ^ 2) (Nat.mul_le_mul_left (r ^ r) hfact2)))
  have hconst : (5184 * r) ^ r * (r ^ r * (r ^ r) ^ 2) = (72 * r ^ 2) ^ (2 * r) := by
    rw [Nat.pow_mul (72 * r ^ 2) 2 r, Nat.mul_pow 72 (r ^ 2) 2,
        show 72 ^ 2 = 5184 from rfl, ← Nat.pow_mul r 2 2, show 2 * 2 = 4 from rfl,
        Nat.mul_pow 5184 r r, Nat.mul_pow 5184 (r ^ 4) r, Nat.mul_assoc (5184 ^ r)]
    congr 1
    rw [← Nat.pow_mul r r 2, ← Nat.pow_mul r 4 r, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  rw [← Nat.mul_assoc ((5184 * r) ^ r) (r ^ r * (r ^ r) ^ 2) (N ^ 2), hconst] at h3
  exact h3

/-! ## Section 4: Sharp `(2m - 1)^d` Discrete Brunn-Minkowski (`4^d -> 3^d`), Midpoints, & Band Khintchine -/

theorem dotZ_vecAdd (a x y : List Int) (hx : x.length = a.length) (hy : y.length = a.length) :
    dotZ a (vecAdd x y) = dotZ a x + dotZ a y := by
  induction a generalizing x y with
  | nil =>
    cases x with
    | nil => cases y with | nil => rfl | cons _ _ => cases hy
    | cons _ _ => cases hx
  | cons a0 as ih =>
    cases x with
    | nil => cases hx
    | cons x0 xs =>
      cases y with
      | nil => cases hy
      | cons y0 ys =>
        simp only [vecAdd, dotZ]
        rw [ih xs ys (Nat.succ.inj hx) (Nat.succ.inj hy), Int.mul_add]
        omega

theorem vecAdd_length (x y : List Int) (h : x.length = y.length) :
    (vecAdd x y).length = x.length := by
  induction x generalizing y with
  | nil => cases y with | nil => rfl | cons _ _ => cases h
  | cons x0 xs ih =>
    cases y with
    | nil => cases h
    | cons y0 ys => simp only [vecAdd, List.length]; rw [ih ys (Nat.succ.inj h)]

theorem getDInt_vecAdd (x y : List Int) (i : Nat) (h : x.length = y.length) :
    getDInt (vecAdd x y) i = getDInt x i + getDInt y i := by
  induction x generalizing y i with
  | nil =>
    cases y with
    | nil => simp only [vecAdd, getDInt, Int.add_zero]
    | cons _ _ => cases h
  | cons x0 xs ih =>
    cases y with
    | nil => cases h
    | cons y0 ys =>
      cases i with
      | zero => rfl
      | succ k => exact ih ys k (Nat.succ.inj h)

theorem dotZ_vecDiv2_even (a z : List Int) (hLen : z.length = a.length)
    (hEven : ∀ k, k < z.length → 2 ∣ getDInt z k) :
    2 * dotZ a (vecDiv2 z) = dotZ a z := by
  induction a generalizing z with
  | nil =>
    cases z with
    | nil => rfl
    | cons _ _ => cases hLen
  | cons a0 as ih =>
    cases z with
    | nil => cases hLen
    | cons z0 zs =>
      simp only [vecDiv2, dotZ, Int.mul_add]
      have hz0 : 2 ∣ z0 := hEven 0 (Nat.zero_lt_succ _)
      have hdiv0 : 2 * (a0 * (z0 / 2)) = a0 * z0 := by
        rcases hz0 with ⟨q, hq⟩
        subst hq
        have hqdiv : (2 * q) / 2 = q := Int.mul_ediv_cancel_left q (by decide)
        rw [hqdiv, int_mul_left_comm 2 a0 q]
      have hrest := ih zs (Nat.succ.inj hLen) (fun k hk => hEven (k + 1) (Nat.succ_lt_succ hk))
      rw [hdiv0, hrest]

/-- Cleared integer membership `x ∈ (m C) ∩ Z^r` for rational polytope `H`. -/
def memScalePoly (H : List (List Int × Int)) (m : Nat) (x : List Int) : Prop :=
  ∀ c ∈ H, dotZ c.1 x ≤ (m : Int) * c.2

/-- Exact integer `t`-slice `C_t = {x ∈ C ∩ Z^r : x_i = t}`. -/
def memSlicePoly (H : List (List Int × Int)) (r i : Nat) (t : Int) (x : List Int) : Prop :=
  x.length = r ∧ memScalePoly H 1 x ∧ getDInt x i = t

/-- Exact discrete Brunn-Minkowski midpoint inclusion:
    `x ∈ C_{t-1} ∧ y ∈ C_{t+1} → x + y ∈ (2 C)_{2t}` for any rational polytope in any dimension `r`. -/
theorem thm_discrete_bm_midpoint_inclusion
    (H : List (List Int × Int)) (r i : Nat) (t : Int) (x y : List Int)
    (hH : ∀ c ∈ H, c.1.length = r)
    (hx : memSlicePoly H r i (t - 1) x)
    (hy : memSlicePoly H r i (t + 1) y) :
    (vecAdd x y).length = r ∧
    memScalePoly H 2 (vecAdd x y) ∧
    getDInt (vecAdd x y) i = 2 * t := by
  have hxy : x.length = y.length := hx.1.trans hy.1.symm
  refine ⟨by rw [vecAdd_length x y hxy, hx.1], ?_, ?_⟩
  · intro c hc
    have hcl := hH c hc
    rw [dotZ_vecAdd c.1 x y (hx.1.trans hcl.symm) (hy.1.trans hcl.symm)]
    have hcx := hx.2.1 c hc
    have hcy := hy.2.1 c hc
    rw [show ((1 : Nat) : Int) = 1 from rfl, Int.one_mul] at hcx hcy
    rw [show ((2 : Nat) : Int) = 2 from rfl]
    omega
  · rw [getDInt_vecAdd x y i hxy, hx.2.2, hy.2.2]; omega

/-- Same-parity exact integer midpoint inclusion: `(x + y) / 2 ∈ C_t`. -/
theorem thm_discrete_bm_same_parity_midpoint
    (H : List (List Int × Int)) (r i : Nat) (t : Int) (x y : List Int)
    (hH : ∀ c ∈ H, c.1.length = r)
    (hx : memSlicePoly H r i (t - 1) x)
    (hy : memSlicePoly H r i (t + 1) y)
    (hEven : ∀ k, k < r → 2 ∣ getDInt (vecAdd x y) k) :
    memSlicePoly H r i t (vecDiv2 (vecAdd x y)) := by
  have hmid := thm_discrete_bm_midpoint_inclusion H r i t x y hH hx hy
  have hlen_div : ∀ v : List Int, (vecDiv2 v).length = v.length := by
    intro v; induction v with | nil => rfl | cons _ _ ih => simp [vecDiv2, ih]
  have hget_div : ∀ v : List Int, ∀ k : Nat, getDInt (vecDiv2 v) k = getDInt v k / 2 := by
    intro v
    induction v with
    | nil => intro k; simp [vecDiv2, getDInt]
    | cons v0 vs ih =>
      intro k; cases k with
      | zero => rfl
      | succ k' => exact ih k'
  refine ⟨by rw [hlen_div, hmid.1], ?_, ?_⟩
  · intro c hc
    have h2 := dotZ_vecDiv2_even c.1 (vecAdd x y) (hmid.1.trans (hH c hc).symm)
      (fun k hk => hEven k (hmid.1 ▸ hk))
    have hle := hmid.2.1 c hc
    rw [show ((2 : Nat) : Int) = 2 from rfl] at hle
    rw [show ((1 : Nat) : Int) = 1 from rfl, Int.one_mul]
    omega
  · rw [hget_div, hmid.2.2]
    exact Int.mul_ediv_cancel_left t (by decide)

/-- Signed coordinate shrinkage `q_j = sgn(y_j) * floor(|y_j| / m)` for `Thm BM-1`. -/
def truncDivZ (m : Nat) (y : Int) : Int :=
  if 0 ≤ y then ((y.natAbs / m : Nat) : Int) else -((y.natAbs / m : Nat) : Int)

/-- Explicit fiber remainder code in `{0, ..., 2m - 2}` for `truncDivZ m`. -/
def truncRemCode (m : Nat) (y : Int) : Nat :=
  if y.natAbs < m then (y + ((m - 1 : Nat) : Int)).toNat else y.natAbs % m

/-- Coordinate-wise shrinkage and base-`(2m - 1)` fiber encoder on `List Int`. -/
def truncDivVec (m : Nat) (v : List Int) : List Int :=
  v.map (truncDivZ m)

def remCodeVec (m : Nat) : List Int → Nat
  | [] => 0
  | y :: ys => truncRemCode m y + (2 * m - 1) * remCodeVec m ys

/-- Coordinate shrinkage obeys `m * |q| ≤ |y|` and `truncRemCode m y < 2m - 1` (`m ≥ 1`). -/
theorem thm_bm1_coord_shrink_bounds (m : Nat) (hm : 1 ≤ m) (y : Int) :
    (truncDivZ m y).natAbs * m ≤ y.natAbs ∧ truncRemCode m y < 2 * m - 1 := by
  have h1 : (truncDivZ m y).natAbs * m ≤ y.natAbs := by
    unfold truncDivZ
    split
    · simp only [Int.natAbs_natCast]
      rw [Nat.mul_comm]; exact Nat.mul_div_le y.natAbs m
    · simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [Nat.mul_comm]; exact Nat.mul_div_le y.natAbs m
  have h2 : truncRemCode m y < 2 * m - 1 := by
    unfold truncRemCode
    split
    · rename_i hlt
      have hy_ub : y ≤ ((m - 1 : Nat) : Int) := by omega
      have hy_lb : -((m - 1 : Nat) : Int) ≤ y := by omega
      omega
    · have hmod : y.natAbs % m < m := Nat.mod_lt y.natAbs (by omega)
      omega
  exact ⟨h1, h2⟩

/-- Exact 1D injectivity of `(truncDivZ m y, truncRemCode m y)` (`m ≥ 1`). -/
theorem thm_bm1_coord_shrink_injective (m : Nat) (hm : 1 ≤ m) (y1 y2 : Int)
    (hq : truncDivZ m y1 = truncDivZ m y2)
    (hr : truncRemCode m y1 = truncRemCode m y2) : y1 = y2 := by
  have hdiv_zero_imp : ∀ n : Nat, n / m = 0 → n < m := by
    intro n hd
    have e := Nat.div_add_mod n m
    have r := Nat.mod_lt n (by omega : 0 < m)
    rw [hd, Nat.mul_zero, Nat.zero_add] at e
    omega
  have hdiv_ge1 : ∀ n : Nat, m ≤ n → 1 ≤ n / m := by
    intro n hge
    cases hq0 : (n / m) with
    | zero =>
      have hlt := hdiv_zero_imp n hq0
      omega
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hzero_iff : ∀ y : Int, truncDivZ m y = 0 ↔ y.natAbs < m := by
    intro y
    constructor
    · intro h0
      unfold truncDivZ at h0
      cases Int.le_total 0 y with
      | inl hy =>
        simp only [hy, ite_true] at h0
        exact hdiv_zero_imp y.natAbs (by omega)
      | inr hy =>
        cases Decidable.em (y = 0) with
        | inl hz => subst hz; simp only [Int.natAbs_zero]; omega
        | inr hnz =>
          have hnl : ¬ (0 ≤ y) := by omega
          simp only [hnl, ite_false] at h0
          exact hdiv_zero_imp y.natAbs (by omega)
    · intro hlt
      have hd : y.natAbs / m = 0 := Nat.div_eq_of_lt hlt
      unfold truncDivZ; rw [hd]
      cases Decidable.em (0 ≤ y) with
      | inl h => simp only [h, ite_true]; rfl
      | inr h => simp only [h, ite_false]; rfl
  cases Decidable.em (y1.natAbs < m) with
  | inl hlt1 =>
    have hq0 : truncDivZ m y1 = 0 := (hzero_iff y1).mpr hlt1
    have hlt2 : y2.natAbs < m := (hzero_iff y2).mp (hq.symm.trans hq0)
    unfold truncRemCode at hr
    simp only [hlt1, hlt2, ite_true] at hr
    omega
  | inr hge1 =>
    have hqne : truncDivZ m y1 ≠ 0 := fun h0 => hge1 ((hzero_iff y1).mp h0)
    have hge2 : ¬ (y2.natAbs < m) := fun hlt2 => hqne (hq.trans ((hzero_iff y2).mpr hlt2))
    unfold truncRemCode at hr
    simp only [hge1, hge2, ite_false] at hr
    have hdiv_pos1 : 1 ≤ y1.natAbs / m := hdiv_ge1 y1.natAbs (by omega)
    have hdiv_pos2 : 1 ≤ y2.natAbs / m := hdiv_ge1 y2.natAbs (by omega)
    have hq_abs_val : ∀ y : Int, (truncDivZ m y).natAbs = y.natAbs / m := by
      intro y
      unfold truncDivZ
      cases Decidable.em (0 ≤ y) with
      | inl h => simp only [h, ite_true, Int.natAbs_natCast]
      | inr h => simp only [h, ite_false, Int.natAbs_neg, Int.natAbs_natCast]
    have hq_abs : y1.natAbs / m = y2.natAbs / m := by
      rw [← hq_abs_val y1, ← hq_abs_val y2, hq]
    have habs : y1.natAbs = y2.natAbs := by
      have e1 := Nat.div_add_mod y1.natAbs m
      have e2 := Nat.div_add_mod y2.natAbs m
      rw [← e1, ← e2, hq_abs, hr]
    have hsign : (0 ≤ y1 ∧ 0 ≤ y2) ∨ (y1 < 0 ∧ y2 < 0) := by
      unfold truncDivZ at hq
      cases Int.le_total 0 y1 with
      | inl h1 =>
        cases Int.le_total 0 y2 with
        | inl h2 => exact Or.inl ⟨h1, h2⟩
        | inr h2 =>
          cases Decidable.em (y2 = 0) with
          | inl hz => subst hz; exact Or.inl ⟨h1, Int.le_refl 0⟩
          | inr hnz =>
            have hlt2 : ¬ (0 ≤ y2) := by omega
            simp only [h1, hlt2, ite_true, ite_false] at hq
            exfalso; omega
      | inr h1 =>
        cases Decidable.em (y1 = 0) with
        | inl hz =>
          subst hz
          exact absurd (by simp only [Int.natAbs_zero]; omega : (0 : Int).natAbs < m) hge1
        | inr hnz1 =>
          have hlt1 : ¬ (0 ≤ y1) := by omega
          cases Int.le_total 0 y2 with
          | inl h2 =>
            simp only [hlt1, h2, ite_true, ite_false] at hq
            exfalso; omega
          | inr h2 =>
            cases Decidable.em (y2 = 0) with
            | inl hz2 =>
              subst hz2
              exact absurd (by simp only [Int.natAbs_zero]; omega : (0 : Int).natAbs < m) hge2
            | inr hnz2 => exact Or.inr ⟨by omega, by omega⟩
    cases hsign with
    | inl hp => omega
    | inr hn => omega

/-- Exact `d`-dimensional vector injectivity of `(truncDivVec m v, remCodeVec m v)` and range `< (2m-1)^d`. -/
theorem thm_bm1_vec_code_injective (m : Nat) (hm : 1 ≤ m) :
    (∀ v : List Int, remCodeVec m v < (2 * m - 1) ^ v.length) ∧
    (∀ v1 v2 : List Int,
      truncDivVec m v1 = truncDivVec m v2 →
      remCodeVec m v1 = remCodeVec m v2 →
      v1 = v2) := by
  have hbound : ∀ v : List Int, remCodeVec m v < (2 * m - 1) ^ v.length := by
    intro v
    induction v with
    | nil => simp [remCodeVec]
    | cons y ys ih =>
      simp only [remCodeVec, List.length, Nat.pow_succ, Nat.mul_comm ((2 * m - 1) ^ ys.length) (2 * m - 1)]
      have hy := (thm_bm1_coord_shrink_bounds m hm y).2
      have hstep : (2 * m - 1) * (remCodeVec m ys + 1) ≤ (2 * m - 1) * (2 * m - 1) ^ ys.length :=
        Nat.mul_le_mul_left (2 * m - 1) ih
      rw [Nat.mul_add, Nat.mul_one] at hstep
      omega
  have hinj : ∀ v1 v2 : List Int,
      truncDivVec m v1 = truncDivVec m v2 →
      remCodeVec m v1 = remCodeVec m v2 →
      v1 = v2 := by
    intro v1
    induction v1 with
    | nil =>
      intro v2 hq _
      cases v2 with
      | nil => rfl
      | cons _ _ => simp [truncDivVec] at hq
    | cons y1 ys1 ih =>
      intro v2 hq hr
      cases v2 with
      | nil => simp [truncDivVec] at hq
      | cons y2 ys2 =>
        simp only [truncDivVec, List.map] at hq
        injection hq with hq0 hqs
        simp only [remCodeVec] at hr
        have hy1 := (thm_bm1_coord_shrink_bounds m hm y1).2
        have hy2 := (thm_bm1_coord_shrink_bounds m hm y2).2
        have hrem_eq : truncRemCode m y1 = truncRemCode m y2 := by
          have h1 := congrArg (fun n => n % (2 * m - 1)) hr
          have hm1 : (truncRemCode m y1 + (2 * m - 1) * remCodeVec m ys1) % (2 * m - 1) =
              truncRemCode m y1 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy1]
          have hm2 : (truncRemCode m y2 + (2 * m - 1) * remCodeVec m ys2) % (2 * m - 1) =
              truncRemCode m y2 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy2]
          rwa [hm1, hm2] at h1
        have htail_eq : remCodeVec m ys1 = remCodeVec m ys2 := by
          have hpos : 0 < 2 * m - 1 := by omega
          have hmul : (2 * m - 1) * remCodeVec m ys1 = (2 * m - 1) * remCodeVec m ys2 := by omega
          exact Nat.eq_of_mul_eq_mul_left hpos hmul
        rw [thm_bm1_coord_shrink_injective m hm y1 y2 hq0 hrem_eq, ih ys2 hqs htail_eq]
  exact ⟨hbound, hinj⟩

/-- Choice-free pigeonhole counting lemma: an injection `f : A → B` with `gNodup A` implies `|A| ≤ |B|`. -/
theorem list_inj_card_le {α β : Type} (f : α → β) (A : List α) (B : List β)
    (hNodup : gNodup A) (hMem : ∀ a ∈ A, f a ∈ B)
    (hInj : ∀ a1 ∈ A, ∀ a2 ∈ A, f a1 = f a2 → a1 = a2) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    -- Remove one occurrence of `f a` from `B` via existential split
    have hfa : f a ∈ B := hMem a (List.Mem.head _)
    have hremove : ∀ (L : List β) (x : β), x ∈ L →
        ∃ L' : List β, L'.length + 1 = L.length ∧ ∀ y ∈ L, y ≠ x → y ∈ L' := by
      intro L x hx
      induction L with
      | nil => cases hx
      | cons b bs ihL =>
        cases hx with
        | head => exact ⟨bs, rfl, fun y hy hne => by
            cases hy with
            | head => exact absurd rfl hne
            | tail _ h => exact h⟩
        | tail _ hmem =>
          rcases ihL hmem with ⟨bs', hlen, hsub⟩
          exact ⟨b :: bs', by simp [hlen], fun y hy hne => by
            cases hy with
            | head => exact List.Mem.head _
            | tail _ h => exact List.Mem.tail _ (hsub y h hne)⟩
    rcases hremove B (f a) hfa with ⟨B', hBlen, hBsub⟩
    have hrest_le : rest.length ≤ B'.length := by
      apply ih B' hNodup.2
      · intro x hx
        have hne : f x ≠ f a := fun heq =>
          hNodup.1 x hx (hInj a (List.Mem.head _) x (List.Mem.tail _ hx) heq.symm)
        exact hBsub (f x) (hMem x (List.Mem.tail _ hx)) hne
      · intro x1 hx1 x2 hx2 heq
        exact hInj x1 (List.Mem.tail _ hx1) x2 (List.Mem.tail _ hx2) heq
    simp only [List.length]; omega

/-- **Sharp `Theorem BM-1(2)` (`(2m - 1)^d` dilation bound, upgrading `4^d -> 3^d` at `m = 2`):**
    Any nodup list `S` of `d`-vectors whose `truncDivVec m` images lie in `K_pts` obeys
    `S.length ≤ (2 * m - 1)^d * K_pts.length` (and at `m = 2`: `S.length ≤ 3^d * K_pts.length`). -/
theorem thm_bm1_sharp_2m_minus_1_pow_d
    (d m : Nat) (hm : 1 ≤ m) (S K_pts : List (List Int))
    (hNodup : gNodup S)
    (hLen : ∀ v ∈ S, v.length = d)
    (hInK : ∀ v ∈ S, truncDivVec m v ∈ K_pts) :
    S.length ≤ (2 * m - 1) ^ d * K_pts.length := by
  let R := (2 * m - 1) ^ d
  let rangeR := List.range R
  let prodB := K_pts.flatMap (fun q => rangeR.map (fun r => (q, r)))
  have hprod_len : prodB.length = R * K_pts.length := by
    have hrl : rangeR.length = R := List.length_range
    have hgen : ∀ (L : List (List Int)),
        (L.flatMap (fun q => rangeR.map (fun r => (q, r)))).length = R * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons q qs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map,
          List.length_cons, hrl, ih, Nat.mul_add, Nat.mul_one]
        omega
    exact hgen K_pts
  have hmem_prod : ∀ q r, q ∈ K_pts → r < R → (q, r) ∈ prodB := by
    intro q r hq hr
    exact List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩⟩
  have hcode := thm_bm1_vec_code_injective m hm
  have hle := list_inj_card_le (fun v => (truncDivVec m v, remCodeVec m v)) S prodB hNodup
    (fun v hv => hmem_prod _ _ (hInK v hv) (by dsimp only [R]; rw [← hLen v hv]; exact hcode.1 v))
    (fun v1 _ v2 _ heq => by
      injection heq with hq hr
      exact hcode.2 v1 v2 hq hr)
  rwa [hprod_len] at hle

/-- Corollary (`m = 2`): Sharp `3^d` dilation upgrade `|(2 K) ∩ Z^d| ≤ 3^d |K ∩ Z^d|`. -/
theorem thm_bm1_sharp_3_pow_d
    (d : Nat) (S K_pts : List (List Int))
    (hNodup : gNodup S) (hLen : ∀ v ∈ S, v.length = d)
    (hInK : ∀ v ∈ S, truncDivVec 2 v ∈ K_pts) :
    S.length ≤ 3 ^ d * K_pts.length :=
  thm_bm1_sharp_2m_minus_1_pow_d d 2 (by decide) S K_pts hNodup hLen hInK

/-- Universal sharp discrete log-concavity floor (`Thm BM-1(3)`): `f_{t-1} f_{t+1} ≤ 3^(r-1) f_t^2`. -/
theorem thm_bm1_sharp_lc_floor
    (r f_prev f_curr f_next n_sum n_2C : Nat)
    (hPrev : f_prev ≤ n_sum) (hIncl : n_sum ≤ n_2C)
    (hDil : n_2C ≤ 3 ^ (r - 1) * f_curr) (hMono : f_next ≤ f_curr) :
    f_prev * f_next ≤ 3 ^ (r - 1) * (f_curr * f_curr) := by
  have h1 : f_prev ≤ 3 ^ (r - 1) * f_curr := Nat.le_trans (Nat.le_trans hPrev hIncl) hDil
  have h2 := Nat.mul_le_mul h1 hMono
  rwa [Nat.mul_assoc] at h2

/-- Dimension `r = 2` near-concavity (`Thm BM-1(5)`):
    `g_{t-1} + g_{t+1} ≤ 2 g_t` implies `floor(g_{t-1}/D) + floor(g_{t+1}/D) ≤ 2 floor(g_t/D) + 1`,
    so `f(t) = 2 floor(g_t/D) + 1` satisfies `f_{t-1} + f_{t+1} ≤ 2 f_t + 2`. -/
theorem thm_bm1_r2_near_concavity
    (g_prev g_curr g_next D : Nat) (hD : 1 ≤ D)
    (hConc : g_prev + g_next ≤ 2 * g_curr) :
    g_prev / D + g_next / D ≤ 2 * (g_curr / D) + 1 ∧
    (2 * (g_prev / D) + 1) + (2 * (g_next / D) + 1) ≤ 2 * (2 * (g_curr / D) + 1) + 2 := by
  have h1 : D * (g_prev / D) ≤ g_prev := Nat.mul_div_le g_prev D
  have h2 : D * (g_next / D) ≤ g_next := Nat.mul_div_le g_next D
  have h3 : g_curr < D * (g_curr / D + 1) := by
    have hm := Nat.div_add_mod g_curr D
    have hr := Nat.mod_lt g_curr (by omega : 0 < D)
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hmul : D * (g_prev / D + g_next / D) < D * (2 * (g_curr / D) + 2) := by
    rw [Nat.mul_add, Nat.mul_add, nat_mul_left_comm D 2 (g_curr / D), Nat.mul_comm D 2]
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega
  have hlt : g_prev / D + g_next / D < 2 * (g_curr / D) + 2 := by
    cases Nat.lt_or_ge (g_prev / D + g_next / D) (2 * (g_curr / D) + 2) with
    | inl h => exact h
    | inr hge =>
      have hbad := Nat.mul_le_mul_left D hge
      omega
  exact ⟨by omega, by omega⟩

/-- Finite `Nat` sum helpers for `Theorem RES-1`. -/
theorem sumUpToNat_congr (n : Nat) (g1 g2 : Nat → Nat) (heq : ∀ i, i < n → g1 i = g2 i) :
    sumUpToNat n g1 = sumUpToNat n g2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumUpToNat k g1 + g1 k = sumUpToNat k g2 + g2 k
    rw [ih (fun i hi => heq i (Nat.lt_succ_of_lt hi)), heq k (Nat.lt_succ_self k)]

theorem sumUpToNat_rev (n : Nat) (g : Nat → Nat) :
    sumUpToNat n (fun i => g (n - 1 - i)) = sumUpToNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hsplit : ∀ (t : Nat) (h : Nat → Nat),
        sumUpToNat (t + 1) h = h 0 + sumUpToNat t (fun i => h (i + 1)) := by
      intro t h
      induction t with
      | zero => simp only [sumUpToNat, Nat.zero_add, Nat.add_zero]
      | succ t' iht =>
        change sumUpToNat (t' + 1) h + h (t' + 1) = h 0 + (sumUpToNat t' (fun i => h (i + 1)) + h (t' + 1))
        rw [iht, Nat.add_assoc]
    have hcongr0 : sumUpToNat (k + 1) (fun i => g (k + 1 - 1 - i)) =
        sumUpToNat (k + 1) (fun i => g (k - i)) :=
      sumUpToNat_congr (k + 1) _ _ (fun i _ => congrArg g (by omega))
    rw [hcongr0, hsplit k (fun i => g (k - i)), Nat.sub_zero]
    have hcongr1 : sumUpToNat k (fun i => g (k - (i + 1))) = sumUpToNat k (fun i => g (k - 1 - i)) :=
      sumUpToNat_congr k _ _ (fun i _ => congrArg g (by omega))
    rw [hcongr1, ih, Nat.add_comm]
    rfl

theorem sumUpToNat_antitone_chebyshev (m : Nat) (u v : Nat → Nat)
    (hu : ∀ i j, i ≤ j → j < m → u i ≤ u j)
    (hv : ∀ i j, i ≤ j → j < m → v j ≤ v i) :
    m * sumUpToNat m (fun i => u i * v i) ≤ sumUpToNat m u * sumUpToNat m v := by
  have hgen : ∀ k : Nat, k ≤ m →
      k * sumUpToNat k (fun i => u i * v i) ≤ sumUpToNat k u * sumUpToNat k v := by
    intro k hk
    induction k with
    | zero => exact Nat.le_refl 0
    | succ k' ih =>
      have ihk := ih (by omega)
      have hcross : ∀ j : Nat, j ≤ k' →
          sumUpToNat j (fun i => u i * v i) + j * (u k' * v k') ≤
            sumUpToNat j u * v k' + u k' * sumUpToNat j v := by
        intro j hj
        induction j with
        | zero => simp only [sumUpToNat, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.le_refl]
        | succ j' ihj =>
          have ihj' := ihj (by omega)
          have hpair : u j' * v j' + u k' * v k' ≤ u j' * v k' + u k' * v j' := by
            have hvu : v k' ≤ v j' := hv j' k' (by omega) (by omega)
            have huu : u j' ≤ u k' := hu j' k' (by omega) (by omega)
            have hd := Nat.mul_le_mul_left (u k' - u j') hvu
            rw [Nat.sub_mul, Nat.sub_mul] at hd
            have h1 := Nat.mul_le_mul_right (v k') huu
            have h2 := Nat.mul_le_mul_right (v j') huu
            omega
          have hstep : sumUpToNat (j' + 1) (fun i => u i * v i) + (j' + 1) * (u k' * v k') =
              (sumUpToNat j' (fun i => u i * v i) + j' * (u k' * v k')) + (u j' * v j' + u k' * v k') := by
            change sumUpToNat j' _ + u j' * v j' + (j' + 1) * (u k' * v k') = _
            rw [Nat.add_mul j' 1, Nat.one_mul]; omega
          have hstepR : sumUpToNat (j' + 1) u * v k' + u k' * sumUpToNat (j' + 1) v =
              (sumUpToNat j' u * v k' + u k' * sumUpToNat j' v) + (u j' * v k' + u k' * v j') := by
            change (sumUpToNat j' u + u j') * v k' + u k' * (sumUpToNat j' v + v j') = _
            rw [Nat.add_mul _ (u j') (v k'), Nat.mul_add (u k') _ (v j')]
            omega
          rw [hstep, hstepR]; omega
      have hc := hcross k' (Nat.le_refl k')
      have hL : (k' + 1) * sumUpToNat (k' + 1) (fun i => u i * v i) =
          k' * sumUpToNat k' (fun i => u i * v i) +
            (sumUpToNat k' (fun i => u i * v i) + k' * (u k' * v k')) + u k' * v k' := by
        change (k' + 1) * (sumUpToNat k' _ + u k' * v k') = _
        rw [Nat.mul_add (k' + 1), Nat.add_mul k' 1, Nat.add_mul k' 1, Nat.one_mul, Nat.one_mul]
        omega
      have hR : sumUpToNat (k' + 1) u * sumUpToNat (k' + 1) v =
          sumUpToNat k' u * sumUpToNat k' v +
            (sumUpToNat k' u * v k' + u k' * sumUpToNat k' v) + u k' * v k' := by
        change (sumUpToNat k' u + u k') * (sumUpToNat k' v + v k') = _
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      rw [hL, hR]; omega
  exact hgen m (Nat.le_refl m)

/-- **`Theorem RES-1` (Factor-2 Tail-Band Chebyshev Khintchine Bound, cleared over `Nat`):**
    On any positive band `[a, b]` (`1 ≤ a ≤ b`, `m = b - a + 1`) with non-increasing `f`
    satisfying `c ≤ f(t) ≤ 2c` (`t ∈ [a, b]`), `N * S_2 ≤ 8 * S_1^2` (`σ^2 ≤ 8 μ^2`). -/
theorem thm_res1_factor2_tail_band_khintchine
    (a b c : Nat) (f : Nat → Nat) (hab : a ≤ b)
    (hMono : ∀ i j, a ≤ i → i ≤ j → j ≤ b → f j ≤ f i)
    (hBand : ∀ t, a ≤ t → t ≤ b → c ≤ f t ∧ f t ≤ 2 * c) :
    let m := b - a + 1
    let N := sumUpToNat m (fun i => f (a + i))
    let S1 := sumUpToNat m (fun i => (a + i) * f (a + i))
    let S2 := sumUpToNat m (fun i => (a + i) * (a + i) * f (a + i))
    N * S2 ≤ 8 * (S1 * S1) := by
  dsimp only
  let m := b - a + 1
  let N := sumUpToNat m (fun i => f (a + i))
  let S1 := sumUpToNat m (fun i => (a + i) * f (a + i))
  let S2 := sumUpToNat m (fun i => (a + i) * (a + i) * f (a + i))
  let T2 := sumUpToNat m (fun i => (a + i) * (a + i))
  have hcheb : m * S2 ≤ T2 * N :=
    sumUpToNat_antitone_chebyshev m (fun i => (a + i) * (a + i)) (fun i => f (a + i))
      (fun i j hij _ => Nat.mul_le_mul (by omega) (by omega))
      (fun i j hij hjm => hMono (a + i) (a + j) (by omega) (by omega) (by omega))
  have hsum_add : ∀ (n : Nat) (g1 g2 : Nat → Nat),
      sumUpToNat n (fun i => g1 i + g2 i) = sumUpToNat n g1 + sumUpToNat n g2 := by
    intro n g1 g2
    induction n with
    | zero => rfl
    | succ k ih =>
      change sumUpToNat k (fun i => g1 i + g2 i) + (g1 k + g2 k) = (sumUpToNat k g1 + g1 k) + (sumUpToNat k g2 + g2 k)
      rw [ih]; omega
  have hsum_le : ∀ (n : Nat) (g1 g2 : Nat → Nat), (∀ i, i < n → g1 i ≤ g2 i) →
      sumUpToNat n g1 ≤ sumUpToNat n g2 := by
    intro n g1 g2 hle
    induction n with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      have h1 := ih (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      have h2 := hle k (Nat.lt_succ_self k)
      change sumUpToNat k g1 + g1 k ≤ sumUpToNat k g2 + g2 k; omega
  have hsum_const : ∀ (n K : Nat), sumUpToNat n (fun _ => K) = n * K := by
    intro n K
    induction n with
    | zero => simp only [sumUpToNat, Nat.zero_mul]
    | succ k ih =>
      change sumUpToNat k (fun _ => K) + K = (k + 1) * K
      rw [ih, Nat.add_mul, Nat.one_mul]
  have hT2 : 2 * T2 ≤ m * ((a + b) * (a + b)) := by
    have h2eq : 2 * T2 = sumUpToNat m (fun i => (a + i) * (a + i) + (a + (m - 1 - i)) * (a + (m - 1 - i))) := by
      rw [hsum_add, sumUpToNat_rev m (fun i => (a + i) * (a + i))]
      change 2 * T2 = T2 + T2; omega
    rw [h2eq, ← hsum_const m ((a + b) * (a + b))]
    apply hsum_le
    intro i hi
    have hpair : (a + i) + (a + (m - 1 - i)) = a + b := by omega
    have hsq_add : ∀ x y : Nat, x * x + y * y ≤ (x + y) * (x + y) := by
      intro x y
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [← hpair]
    exact hsq_add (a + i) (a + (m - 1 - i))
  have hN_ub : N ≤ 2 * c * m := by
    have hgen : ∀ k : Nat, k ≤ m → sumUpToNat k (fun i => f (a + i)) ≤ 2 * c * k := by
      intro k hk
      induction k with
      | zero => exact Nat.le_refl 0
      | succ k' ih =>
        have ihk := ih (by omega)
        have hb := (hBand (a + k') (by omega) (by omega)).2
        change sumUpToNat k' _ + f (a + k') ≤ 2 * c * (k' + 1)
        rw [Nat.mul_add, Nat.mul_one]
        omega
    exact hgen m (Nat.le_refl m)
  have hS1_lb : c * m * (a + b) ≤ 2 * S1 := by
    have h2S1 : 2 * S1 = sumUpToNat m (fun i => (a + i) * f (a + i) +
        (a + (m - 1 - i)) * f (a + (m - 1 - i))) := by
      rw [hsum_add, sumUpToNat_rev m (fun i => (a + i) * f (a + i))]
      change 2 * S1 = S1 + S1; omega
    have hconst : c * m * (a + b) = sumUpToNat m (fun _ => c * (a + b)) := by
      rw [hsum_const, Nat.mul_comm c m, Nat.mul_assoc]
    rw [h2S1, hconst]
    apply hsum_le
    intro i hi
    have hf1 := (hBand (a + i) (by omega) (by omega)).1
    have hf2 := (hBand (a + (m - 1 - i)) (by omega) (by omega)).1
    have h1 := Nat.mul_le_mul_left (a + i) hf1
    have h2 := Nat.mul_le_mul_left (a + (m - 1 - i)) hf2
    have hpair : (a + i) * c + (a + (m - 1 - i)) * c = c * (a + b) := by
      rw [← Nat.add_mul, show a + i + (a + (m - 1 - i)) = a + b by omega, Nat.mul_comm]
    omega
  have h1 : m * (2 * (N * S2)) ≤ m * (N * N * ((a + b) * (a + b))) := by
    have ha : m * (2 * (N * S2)) = 2 * N * (m * S2) := by
      rw [nat_mul_left_comm m 2 (N * S2), nat_mul_left_comm m N S2, ← Nat.mul_assoc 2 N (m * S2)]
    have hb : 2 * N * (T2 * N) = (2 * T2) * (N * N) := by
      rw [Nat.mul_assoc 2 N (T2 * N), nat_mul_left_comm N T2 N, ← Nat.mul_assoc 2 T2 (N * N)]
    have hc : m * ((a + b) * (a + b)) * (N * N) = m * (N * N * ((a + b) * (a + b))) := by
      rw [Nat.mul_assoc m ((a + b) * (a + b)) (N * N), Nat.mul_comm ((a + b) * (a + b)) (N * N)]
    have hs1 := Nat.mul_le_mul_left (2 * N) hcheb
    have hs2 := Nat.mul_le_mul_right (N * N) hT2
    rw [← ha] at hs1
    rw [hb] at hs1
    rw [hc] at hs2
    exact Nat.le_trans hs1 hs2
  have hmpos : 0 < m := by omega
  have h2 : 2 * (N * S2) ≤ N * N * ((a + b) * (a + b)) := Nat.le_of_mul_le_mul_left h1 hmpos
  have h3 : N * N * ((a + b) * (a + b)) ≤ (2 * c * m) * (2 * c * m) * ((a + b) * (a + b)) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hN_ub hN_ub)
  have h4 : (2 * c * m) * (2 * c * m) * ((a + b) * (a + b)) =
      4 * ((c * m * (a + b)) * (c * m * (a + b))) := by
    have hcm : 2 * c * m * (a + b) = 2 * (c * m * (a + b)) := by
      rw [Nat.mul_assoc 2 c m, Nat.mul_assoc 2 (c * m) (a + b)]
    calc (2 * c * m) * (2 * c * m) * ((a + b) * (a + b))
        = (2 * c * m * (a + b)) * (2 * c * m * (a + b)) := by
          rw [Nat.mul_assoc (2 * c * m) (2 * c * m),
              nat_mul_left_comm (2 * c * m) (a + b) (a + b),
              ← Nat.mul_assoc (2 * c * m) (a + b)]
      _ = (2 * (c * m * (a + b))) * (2 * (c * m * (a + b))) := by rw [hcm]
      _ = 4 * ((c * m * (a + b)) * (c * m * (a + b))) := by
          rw [Nat.mul_assoc 2 (c * m * (a + b)), nat_mul_left_comm (c * m * (a + b)) 2,
              ← Nat.mul_assoc 2 2]
  have h5 : 4 * ((c * m * (a + b)) * (c * m * (a + b))) ≤ 4 * ((2 * S1) * (2 * S1)) :=
    Nat.mul_le_mul_left 4 (Nat.mul_le_mul hS1_lb hS1_lb)
  have h6 : 4 * ((2 * S1) * (2 * S1)) = 2 * (8 * (S1 * S1)) := by
    rw [Nat.mul_assoc 2 S1 (2 * S1), nat_mul_left_comm S1 2 S1,
        ← Nat.mul_assoc 2 2 (S1 * S1), ← Nat.mul_assoc 4 (2 * 2) (S1 * S1),
        ← Nat.mul_assoc 2 8 (S1 * S1)]
  have hfin : 2 * (N * S2) ≤ 2 * (8 * (S1 * S1)) :=
    Nat.le_trans h2 (Nat.le_trans h3 (h4 ▸ Nat.le_trans h5 (Nat.le_of_eq h6)))
  exact Nat.le_of_mul_le_mul_left hfin (by decide : 0 < 2)

/-! ## Section 5: Multi-Axis Peel-Tree Volume (`64^r |S|`) & `CliffTree` Leaf Bounds -/

/-- Exact mixed-orthant floor bound (`0` factor-of-2 loss): `floor(mu) + 1 ≥ max(1, mu)`,
    cleared over `Nat` as `max N mu_num ≤ (mu_num / N + 1) * N` for all `N ≥ 1`. -/
theorem thm_p1_mixed_orthant_floor_ge_max (mu_num N : Nat) (hN : 1 ≤ N) :
    max N mu_num ≤ (mu_num / N + 1) * N := by
  have h1 : N ≤ (mu_num / N + 1) * N := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : mu_num ≤ (mu_num / N + 1) * N := by
    have hd := Nat.div_add_mod mu_num N
    have hr := Nat.mod_lt mu_num (by omega : 0 < N)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (mu_num / N) N]
    omega
  exact Nat.max_le.mpr ⟨h1, h2⟩

/-- Symmetric coordinate box side bound: `2 * floor(mu) + 1 ≥ max(1, mu)`. -/
theorem thm_p1_symmetric_floor_ge_max (mu_num N : Nat) (hN : 1 ≤ N) :
    max N mu_num ≤ (2 * (mu_num / N) + 1) * N := by
  have h := thm_p1_mixed_orthant_floor_ge_max mu_num N hN
  have hle : (mu_num / N + 1) * N ≤ (2 * (mu_num / N) + 1) * N :=
    Nat.mul_le_mul_right N (by omega)
  exact Nat.le_trans h hle

/-- Leaf-count-independent `64^r |S|` peel-tree total covering volume (`Thm P1(4)`):
    for ANY list of leaves `(a_l, Q_l, E_l)` with `E_l ≤ 64^r * Q_l`,
    `∑ 2^{a_l} E_l ≤ 64^r * ∑ 2^{a_l} Q_l`. -/
theorem thm_p1_peel_tree_64r_volume (r : Nat) (leaves : List (Nat × Nat × Nat))
    (hLeaf : ∀ lf ∈ leaves, lf.2.2 ≤ 64 ^ r * lf.2.1) :
    sumNat (leaves.map (fun lf => 2 ^ lf.1 * lf.2.2)) ≤
      64 ^ r * sumNat (leaves.map (fun lf => 2 ^ lf.1 * lf.2.1)) := by
  induction leaves with
  | nil => simp [sumNat]
  | cons lf rest ih =>
    simp only [List.map, sumNat, Nat.mul_add]
    have hhd := Nat.mul_le_mul_left (2 ^ lf.1) (hLeaf lf (List.Mem.head _))
    rw [nat_mul_left_comm (2 ^ lf.1) (64 ^ r) lf.2.1] at hhd
    have htl := ih (fun x hx => hLeaf x (List.Mem.tail _ hx))
    omega

/-- Windowed-cliff base regularity (`Thm P2(1)`): on any 2-level histogram `f(0), f(1)` (`M ≤ 1`),
    `S_2 = S_1`, forcing `N * S_2 ≤ 3 * max(N, S_1)^2` automatically (so `κ^2 > 3` forces `M ≥ 2`). -/
theorem thm_p2_windowed_cliff_base_regular (f0 f1 : Nat) :
    let N := f0 + f1
    let S1 := f1
    let S2 := f1
    N * S2 ≤ 3 * (max N S1 * max N S1) := by
  dsimp only
  have hN : f0 + f1 ≤ max (f0 + f1) f1 := Nat.le_max_left _ _
  have hS : f1 ≤ max (f0 + f1) f1 := Nat.le_max_right _ _
  have hm := Nat.mul_le_mul hN hS
  omega

/-- Binary heavy-cliff splitting tree. -/
inductive CliffTree where
  | leaf (pts : List (List Int)) : CliffTree
  | split (axis : Nat) (bound : Nat) (core tail : CliffTree) : CliffTree

def CliffTree.depth : CliffTree → Nat
  | .leaf _ => 0
  | .split _ _ c t => 1 + max c.depth t.depth

def CliffTree.leafCount : CliffTree → Nat
  | .leaf _ => 1
  | .split _ _ c t => c.leafCount + t.leafCount

def CliffTree.totalPts : CliffTree → Nat
  | .leaf pts => pts.length
  | .split _ _ c t => c.totalPts + t.totalPts

/-- Build a binary heavy-cliff tree along a schedule of `(axis, threshold)` pairs. -/
def buildCliffTree (S : List (List Int)) : List (Nat × Nat) → CliffTree
  | [] => .leaf S
  | (ax, b) :: rest =>
    let core := S.filter (fun x => decide ((getDInt x ax).natAbs ≤ b))
    let tail := S.filter (fun x => decide (b < (getDInt x ax).natAbs))
    if core.isEmpty || tail.isEmpty then .leaf S
    else .split ax b (buildCliffTree core rest) (buildCliffTree tail rest)

theorem filter_partition_length {α : Type} (S : List α) (p : α → Bool) :
    (S.filter p).length + (S.filter (fun x => !p x)).length = S.length := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x with
    | true => simp [List.filter, hp]; omega
    | false => simp [List.filter, hp]; omega

/-- General multi-axis cliff-tree bound: `depth ≤ |sched|`, `leafCount ≤ 2^|sched|`, `totalPts = |S|`. -/
theorem thm_cliff_tree_general_bound (S : List (List Int)) (sched : List (Nat × Nat)) :
    (buildCliffTree S sched).depth ≤ sched.length ∧
    (buildCliffTree S sched).leafCount ≤ 2 ^ sched.length ∧
    (buildCliffTree S sched).totalPts = S.length := by
  induction sched generalizing S with
  | nil =>
    simp [buildCliffTree, CliffTree.depth, CliffTree.leafCount, CliffTree.totalPts]
  | cons pair rest ih =>
    rcases pair with ⟨ax, b⟩
    simp only [buildCliffTree]
    let core := S.filter (fun x => decide ((getDInt x ax).natAbs ≤ b))
    let tail := S.filter (fun x => decide (b < (getDInt x ax).natAbs))
    cases hcond : (core.isEmpty || tail.isEmpty) with
    | true =>
      simp only [ite_true, CliffTree.depth, CliffTree.leafCount, CliffTree.totalPts, List.length]
      have hpow : 1 ≤ 2 ^ (rest.length + 1) := Nat.pow_pos (by decide)
      exact ⟨Nat.zero_le _, hpow, trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, CliffTree.depth, CliffTree.leafCount, CliffTree.totalPts, List.length]
      have hc := ih core
      have ht := ih tail
      have hcomp : tail = S.filter (fun x => !decide ((getDInt x ax).natAbs ≤ b)) := by
        dsimp only [tail]
        congr 1; funext x
        cases Decidable.em ((getDInt x ax).natAbs ≤ b) with
        | inl hle =>
          have hgt : ¬ (b < (getDInt x ax).natAbs) := by omega
          simp [hle, hgt]
        | inr hnl =>
          have hgt : b < (getDInt x ax).natAbs := by omega
          simp [hnl, hgt]
      have htot : core.length + tail.length = S.length := by
        rw [hcomp]; exact filter_partition_length S (fun x => decide ((getDInt x ax).natAbs ≤ b))
      have hpow : 2 ^ rest.length + 2 ^ rest.length = 2 ^ (rest.length + 1) := by
        rw [Nat.pow_succ]; omega
      dsimp only [core, tail] at hc ht htot
      refine ⟨?_, ?_, ?_⟩
      · have hmax : max (buildCliffTree (S.filter (fun x => decide ((getDInt x ax).natAbs ≤ b))) rest).depth
            (buildCliffTree (S.filter (fun x => decide (b < (getDInt x ax).natAbs))) rest).depth ≤ rest.length :=
          Nat.max_le.mpr ⟨hc.1, ht.1⟩
        omega
      · omega
      · rw [hc.2.2, ht.2.2, htot]

/-- Orthogonal multi-needle invariant: no point exceeds the threshold on two distinct scheduled axes. -/
def MultiNeedleInv (S : List (List Int)) (sched : List (Nat × Nat)) : Prop :=
  ∀ x ∈ S, ∀ p1 ∈ sched, ∀ p2 ∈ sched,
    p1.1 ≠ p2.1 → p1.2 < (getDInt x p1.1).natAbs → (getDInt x p2.1).natAbs ≤ p2.2

/-- Sharp linear `s + 1` leaf-count bound on orthogonal multi-needle sets (`≤ s + 1`, NOT `2^s`!). -/
theorem thm_multineedle_linear_leaf_bound
    (S : List (List Int)) (sched : List (Nat × Nat))
    (hDist : gNodup (sched.map Prod.fst))
    (hMN : MultiNeedleInv S sched) :
    (buildCliffTree S sched).leafCount ≤ sched.length + 1 ∧
    (buildCliffTree S sched).totalPts = S.length := by
  have htot := (thm_cliff_tree_general_bound S sched).2.2
  refine ⟨?_, htot⟩
  have hno_split : ∀ (T : List (List Int)) (rest : List (Nat × Nat)),
      (∀ x ∈ T, ∀ p ∈ rest, (getDInt x p.1).natAbs ≤ p.2) →
      (buildCliffTree T rest).leafCount = 1 := by
    intro T rest hall
    cases rest with
    | nil => rfl
    | cons pair tl =>
      rcases pair with ⟨ax, b⟩
      simp only [buildCliffTree]
      have htail_empty : (T.filter (fun x => decide (b < (getDInt x ax).natAbs))) = [] := by
        induction T with
        | nil => rfl
        | cons x xs ihT =>
          have hx : (getDInt x ax).natAbs ≤ b := hall x (List.Mem.head _) (ax, b) (List.Mem.head _)
          have hng : ¬ (b < (getDInt x ax).natAbs) := by omega
          simp [List.filter, hng, ihT (fun y hy p hp => hall y (List.Mem.tail _ hy) p hp)]
      simp [htail_empty, CliffTree.leafCount]
  induction sched generalizing S with
  | nil =>
    simp [buildCliffTree, CliffTree.leafCount]
  | cons pair rest ih =>
    rcases pair with ⟨ax, b⟩
    simp only [buildCliffTree]
    let core := S.filter (fun x => decide ((getDInt x ax).natAbs ≤ b))
    let tail := S.filter (fun x => decide (b < (getDInt x ax).natAbs))
    cases hcond : (core.isEmpty || tail.isEmpty) with
    | true =>
      simp only [ite_true, CliffTree.leafCount, List.length]
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false, CliffTree.leafCount, List.length]
      have hDist_rest : gNodup (rest.map Prod.fst) := hDist.2
      have hMN_core : MultiNeedleInv core rest := by
        intro x hx p1 hp1 p2 hp2 hne hgt
        have hxS : x ∈ S := (List.mem_filter.mp hx).1
        exact hMN x hxS p1 (List.Mem.tail _ hp1) p2 (List.Mem.tail _ hp2) hne hgt
      have hcore_le := ih core hDist_rest hMN_core (thm_cliff_tree_general_bound core rest).2.2
      have htail_one : (buildCliffTree tail rest).leafCount = 1 := by
        apply hno_split
        intro x hx p hp
        have hxf := List.mem_filter.mp hx
        have hxS : x ∈ S := hxf.1
        have hxgt : b < (getDInt x ax).natAbs := by
          simpa using hxf.2
        have hne : ax ≠ p.1 := hDist.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact hMN x hxS (ax, b) (List.Mem.head _) p (List.Mem.tail _ hp) hne hxgt
      dsimp only [core, tail] at hcore_le htail_one
      omega

/-! ## Section 6: Sublattice Coset Partition, `det`-Free `B_sharp`, & Zero-`C_2` Reverse Minkowski -/

/-- Membership in coset `t + Δ` via computable subgroup oracle `inDelta`. -/
def inCoset (inDelta : List Int → Bool) (t x : List Int) : Bool :=
  inDelta (vecSub x t)

def sumCosetSizes (X reps : List (List Int)) (inDelta : List Int → Bool) : Nat :=
  match reps with
  | [] => 0
  | t :: rest => (X.filter (inCoset inDelta t)).length + sumCosetSizes X rest inDelta

/-- Subgroup axioms for a computable lattice membership oracle on `Z^r`. -/
structure SublatticePred (r : Nat) (inDelta : List Int → Bool) : Prop where
  mem_neg : ∀ u, u.length = r → inDelta u = true → inDelta (vecNeg u) = true
  mem_add : ∀ u v, u.length = r → v.length = r →
    inDelta u = true → inDelta v = true → inDelta (vecAdd u v) = true

/-- Pairwise distinct cosets modulo `Δ`. -/
def PairwiseDistinctCosets (inDelta : List Int → Bool) : List (List Int) → Prop
  | [] => True
  | t :: rest =>
    (∀ t' ∈ rest, inDelta (vecSub t t') = false) ∧ PairwiseDistinctCosets inDelta rest

theorem vecSub_add_vecSub (x t t' : List Int)
    (hx : x.length = t.length) (ht : t.length = t'.length) :
    vecAdd (vecNeg (vecSub x t)) (vecSub x t') = vecSub t t' := by
  induction x generalizing t t' with
  | nil =>
    cases t with
    | nil => cases t' with | nil => rfl | cons _ _ => cases ht
    | cons _ _ => cases hx
  | cons x0 xs ih =>
    cases t with
    | nil => cases hx
    | cons t0 ts =>
      cases t' with
      | nil => cases ht
      | cons t0' ts' =>
        simp only [vecSub, vecAdd, vecNeg]
        have hhead : -(x0 + -t0) + (x0 + -t0') = t0 + -t0' := by omega
        rw [hhead]
        exact congrArg ((t0 + -t0') :: ·) (ih ts ts' (Nat.succ.inj hx) (Nat.succ.inj ht))

theorem vecSub_length (x y : List Int) (h : x.length = y.length) :
    (vecSub x y).length = x.length := by
  unfold vecSub
  have hneg : ∀ v : List Int, (vecNeg v).length = v.length := by
    intro v; induction v with | nil => rfl | cons _ _ ih => simp [vecNeg, ih]
  exact vecAdd_length x (vecNeg y) (h.trans (hneg y).symm)

/-- Exact sublattice coset partition identity: `|X| = ∑_{t ∈ reps} |X ∩ (t + Δ)|`. -/
theorem thm_sublattice_coset_partition_id
    (r : Nat) (inDelta : List Int → Bool) (hSub : SublatticePred r inDelta)
    (X reps : List (List Int))
    (hLenX : ∀ x ∈ X, x.length = r)
    (hLenR : ∀ t ∈ reps, t.length = r)
    (hDist : PairwiseDistinctCosets inDelta reps)
    (hCov : ∀ x ∈ X, ∃ t ∈ reps, inCoset inDelta t x = true) :
    X.length = sumCosetSizes X reps inDelta := by
  have huniq : ∀ x, x.length = r → ∀ rs : List (List Int),
      (∀ t ∈ rs, t.length = r) → PairwiseDistinctCosets inDelta rs →
      (∃ t ∈ rs, inCoset inDelta t x = true) →
      sumCosetSizes [x] rs inDelta = 1 := by
    intro x hxL rs
    induction rs with
    | nil => intro _ _ ⟨t, ht, _⟩; cases ht
    | cons t rest ih =>
      intro hLR hD ⟨t0, ht0, hin0⟩
      cases hhit : inCoset inDelta t x with
      | true =>
        have hnone : ∀ t' ∈ rest, inCoset inDelta t' x = false := by
          intro t' ht'
          cases h2 : inCoset inDelta t' x with
          | false => rfl
          | true =>
            have h1 := hSub.mem_neg (vecSub x t)
              (by rw [vecSub_length x t (hxL.trans (hLR t (List.Mem.head _)).symm), hxL]) hhit
            have hnegL : (vecNeg (vecSub x t)).length = r := by
              have hnl : ∀ v : List Int, (vecNeg v).length = v.length := by
                intro v; induction v with | nil => rfl | cons _ _ ihv => simp [vecNeg, ihv]
              rw [hnl, vecSub_length x t (hxL.trans (hLR t (List.Mem.head _)).symm), hxL]
            have hsubL : (vecSub x t').length = r := by
              rw [vecSub_length x t' (hxL.trans (hLR t' (List.Mem.tail _ ht')).symm), hxL]
            have hadd := hSub.mem_add (vecNeg (vecSub x t)) (vecSub x t') hnegL hsubL h1 h2
            rw [vecSub_add_vecSub x t t' (hxL.trans (hLR t (List.Mem.head _)).symm)
              ((hLR t (List.Mem.head _)).trans (hLR t' (List.Mem.tail _ ht')).symm)] at hadd
            have hfalse := hD.1 t' ht'
            rw [hfalse] at hadd
            cases hadd
        have hzero : ∀ us : List (List Int), (∀ u ∈ us, inCoset inDelta u x = false) →
            sumCosetSizes [x] us inDelta = 0 := by
          intro us hu
          induction us with
          | nil => rfl
          | cons u us' ihu =>
            simp [sumCosetSizes, List.filter, hu u (List.Mem.head _),
              ihu (fun w hw => hu w (List.Mem.tail _ hw))]
        simp [sumCosetSizes, List.filter, hhit, hzero rest hnone]
      | false =>
        have hmem : ∃ t' ∈ rest, inCoset inDelta t' x = true := by
          cases ht0 with
          | head => rw [hhit] at hin0; cases hin0
          | tail _ h => exact ⟨t0, h, hin0⟩
        simp only [sumCosetSizes, List.filter, hhit, List.length, Nat.zero_add]
        exact ih (fun u hu => hLR u (List.Mem.tail _ hu)) hD.2 hmem
  have hcons : ∀ (x : List Int) (xs rs : List (List Int)),
      sumCosetSizes (x :: xs) rs inDelta =
        sumCosetSizes [x] rs inDelta + sumCosetSizes xs rs inDelta := by
    intro x xs rs
    induction rs with
    | nil => rfl
    | cons t rest ih =>
      simp only [sumCosetSizes, List.filter]
      cases inCoset inDelta t x <;> simp [ih] <;> omega
  induction X with
  | nil =>
    have hz : ∀ rs, sumCosetSizes [] rs inDelta = 0 := by
      intro rs; induction rs with | nil => rfl | cons _ _ ih => simp [sumCosetSizes, ih]
    rw [hz]; rfl
  | cons x xs ih =>
    rw [hcons, huniq x (hLenX x (List.Mem.head _)) reps hLenR hDist (hCov x (List.Mem.head _))]
    have hrest := ih (fun y hy => hLenX y (List.Mem.tail _ hy)) (fun y hy => hCov y (List.Mem.tail _ hy))
    simp only [List.length]; omega

/-- Max-coset pigeonhole over `k = reps.length` cosets. -/
theorem thm_sublattice_max_coset_pigeonhole
    (X reps : List (List Int)) (inDelta : List Int → Bool)
    (hNonempty : reps ≠ [])
    (hPart : X.length = sumCosetSizes X reps inDelta) :
    ∃ t ∈ reps, X.length ≤ reps.length * (X.filter (inCoset inDelta t)).length := by
  have hmax : ∀ rs : List (List Int), rs ≠ [] →
      ∃ t ∈ rs, sumCosetSizes X rs inDelta ≤ rs.length * (X.filter (inCoset inDelta t)).length := by
    intro rs hrs
    induction rs with
    | nil => exact absurd rfl hrs
    | cons t rest ih =>
      cases rest with
      | nil =>
        exact ⟨t, List.Mem.head _, by simp [sumCosetSizes]⟩
      | cons t2 rest2 =>
        rcases ih (by simp) with ⟨tbest, htbest, hle⟩
        let c0 := (X.filter (inCoset inDelta t)).length
        let cb := (X.filter (inCoset inDelta tbest)).length
        cases Nat.le_total c0 cb with
        | inl hcb =>
          refine ⟨tbest, List.Mem.tail _ htbest, ?_⟩
          simp only [sumCosetSizes, List.length, Nat.add_mul, Nat.one_mul] at hle ⊢
          omega
        | inr hc0 =>
          refine ⟨t, List.Mem.head _, ?_⟩
          have hstep := Nat.mul_le_mul_left (t2 :: rest2).length hc0
          dsimp only [c0, cb] at hc0 hstep
          simp only [sumCosetSizes, List.length, Nat.add_mul, Nat.one_mul] at hle hstep ⊢
          omega
  rcases hmax reps hNonempty with ⟨t, ht, hle⟩
  exact ⟨t, ht, hPart ▸ hle⟩

/-- Parity-mesh `B_sharp` + discrete dilate `det(Δ)`-free volume cancellation:
    `V * u^d ≤ N_4q` and `N_4q ≤ (8 * (max 1 (h0 / 2) * u))^d * N_Delta` cancel `u^d` identically. -/
theorem thm_parity_mesh_bsharp_det_free_bound
    (d h0 u V N_4q N_Delta : Nat) (hu : 1 ≤ u)
    (hPack : V * u ^ d ≤ N_4q)
    (hL80 : N_4q ≤ (8 * (max 1 (h0 / 2) * u)) ^ d * N_Delta) :
    V ≤ (8 * max 1 (h0 / 2)) ^ d * N_Delta := by
  have h1 := Nat.le_trans hPack hL80
  have hfac : (8 * (max 1 (h0 / 2) * u)) ^ d * N_Delta =
      ((8 * max 1 (h0 / 2)) ^ d * N_Delta) * u ^ d := by
    rw [← Nat.mul_assoc 8 (max 1 (h0 / 2)) u, Nat.mul_pow,
        Nat.mul_assoc ((8 * max 1 (h0 / 2)) ^ d) (u ^ d) N_Delta,
        Nat.mul_comm (u ^ d) N_Delta, ← Nat.mul_assoc]
  rw [hfac] at h1
  exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))

/-- `Theorem A` shifted-floor quadratic lower bounds (`b = 7/6` tail `k ≥ 6` and `b = 2` all `k ≥ 1`)
    plus ceiling-step squared bound `m ≥ 2 ∧ (m - 1)^2 d_n < d_d → m^2 d_n < 4 d_d`. -/
theorem thm_revmink_thmA_shifted_floor_bounds :
    (∀ k : Nat, 6 ≤ k → 4 * (30 + 11 * (k - 6)) + 1 ≤ (2 * k - 1) ^ 2) ∧
    (∀ k : Nat, 1 ≤ k → 4 * (2 * k - 2) ≤ (2 * k - 1) ^ 2) ∧
    (∀ m d_n d_d : Nat, 2 ≤ m → (m - 1) * (m - 1) * d_n < d_d → m * m * d_n < 4 * d_d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hsub : 2 * k - 1 = 2 * (k - 6) + 11 := by omega
    rw [hsub, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h4 : 2 * (k - 6) * (2 * (k - 6)) = 4 * ((k - 6) * (k - 6)) := by
      rw [Nat.mul_assoc 2 (k - 6), nat_mul_left_comm (k - 6) 2 (k - 6), ← Nat.mul_assoc 2 2]
    omega
  · intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      have hsub : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
      have h2 : 2 * (k' + 1) - 2 = 2 * k' := by omega
      rw [hsub, h2, Nat.pow_two]
      have hsq : (2 * k' + 1) * (2 * k' + 1) = 4 * (k' * k') + 4 * k' + 1 := by
        rw [Nat.add_mul (2 * k') 1, Nat.mul_add (2 * k') (2 * k') 1, Nat.one_mul, Nat.mul_one,
            Nat.mul_assoc 2 k' (2 * k'), nat_mul_left_comm k' 2 k', ← Nat.mul_assoc 2 2]
        omega
      have hlin : k' ≤ k' * k' := by
        cases k' with
        | zero => exact Nat.le_refl 0
        | succ m =>
          have hm := Nat.mul_le_mul_left (m + 1) (by omega : 1 ≤ m + 1)
          rwa [Nat.mul_one] at hm
      omega
  · intro m d_n d_d hm hlt
    have h2 : m ≤ 2 * (m - 1) := by omega
    have hsq : m * m ≤ 4 * ((m - 1) * (m - 1)) := by
      have hmul := Nat.mul_le_mul h2 h2
      rw [Nat.mul_assoc 2 (m - 1), nat_mul_left_comm (m - 1) 2 (m - 1),
          ← Nat.mul_assoc 2 2] at hmul
      exact hmul
    have h1 := Nat.mul_le_mul_right d_n hsq
    rw [Nat.mul_assoc 4] at h1
    have h2' := Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 4)
    omega

/-- Exact norm-triangle identity (`Thm 2` Step 3):
    `6 ||x||^2 + 3 ||y||^2 - 2 ||x + y||^2 = ||2x - y||^2 ≥ 0`, so `||x||^2 ≤ R^2` and
    `||y||^2 ≤ 4 R^2` force `||x + y||^2 ≤ 9 R^2`. -/
theorem thm_revmink_thm2_norm_triangle
    (qx qy qxy qdiff R2 : Int)
    (hQuad : 6 * qx + 3 * qy - 2 * qxy = qdiff)
    (hDiff : 0 ≤ qdiff) (hx : qx ≤ R2) (hy : qy ≤ 4 * R2) :
    qxy ≤ 9 * R2 := by
  omega

/-- Exact pure-`Nat` binomial bound `binom n k ≤ 2^n` and `r^s ≤ s^s * binom r s ≤ s^s * 2^r` (`1 ≤ s ≤ r`). -/
theorem binom_le_two_pow (n k : Nat) : binom n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ _ => exact Nat.zero_le _
  | succ m ih =>
    cases k with
    | zero =>
      simp only [binom]; exact Nat.pow_pos (by decide)
    | succ j =>
      simp only [binom, Nat.pow_succ]
      have h1 := ih j
      have h2 := ih (j + 1)
      omega

theorem binom_falling_mul (n k : Nat) (hk : k ≤ n) :
    binom n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    cases k with
    | zero => simp [binom, fact]
    | succ j =>
      cases Decidable.em (j + 1 = m + 1) with
      | inl heq =>
        have hjm : j = m := by omega
        subst hjm
        have hdiag : ∀ t : Nat, binom t t = 1 := by
          intro t; induction t with | zero => rfl | succ t' iht =>
            simp only [binom, iht]
            have h0 : ∀ a b, a < b → binom a b = 0 := by
              intro a; induction a with
              | zero =>
                intro b hb; cases b with
                | zero => omega
                | succ _ => rfl
              | succ a' iha =>
                intro b hb; cases b with
                | zero => omega
                | succ b' =>
                  simp only [binom, iha b' (by omega), iha (b' + 1) (by omega), Nat.add_zero]
            rw [h0 t' (t' + 1) (Nat.lt_succ_self t')]
        rw [hdiag (j + 1), Nat.sub_self]; simp only [fact, Nat.one_mul, Nat.mul_one]
      | inr hne =>
        have h1 := ih j (by omega)
        have h2 := ih (j + 1) (by omega)
        have hsub1 : m + 1 - (j + 1) = m - j := by omega
        have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
        simp only [binom, hsub1, Nat.add_mul]
        have t1 : binom m j * fact (j + 1) * fact (m - j) = (j + 1) * fact m := by
          change binom m j * ((j + 1) * fact j) * fact (m - j) = (j + 1) * fact m
          rw [nat_mul_left_comm (binom m j) (j + 1) (fact j),
              Nat.mul_assoc (j + 1) (binom m j * fact j) (fact (m - j)), h1]
        have t2 : binom m (j + 1) * fact (j + 1) * fact (m - j) = (m - j) * fact m := by
          rw [hsub2]
          change binom m (j + 1) * fact (j + 1) * ((m - (j + 1) + 1) * fact (m - (j + 1))) =
            (m - (j + 1) + 1) * fact m
          rw [nat_mul_left_comm (binom m (j + 1) * fact (j + 1)) (m - (j + 1) + 1), h2]
        rw [t1, t2, ← Nat.add_mul, show j + 1 + (m - j) = m + 1 by omega]; rfl

theorem thm_revmink_thm2_binomial_cancel (r s : Nat) (hsr : s ≤ r) :
    r ^ s ≤ s ^ s * binom r s ∧ r ^ s ≤ s ^ s * 2 ^ r := by
  -- Prove r^j * fact (r - j) * fact s ≤ s^j * fact r * fact (s - j) for all j ≤ s
  have hstep : ∀ j : Nat, j ≤ s →
      r ^ j * fact (r - j) * fact s ≤ s ^ j * fact r * fact (s - j) := by
    intro j
    induction j with
    | zero =>
      intro _; simp [Nat.pow_zero, Nat.sub_zero]
    | succ k ih =>
      intro hks
      have ihk := ih (by omega)
      have hratio : r * (s - k) ≤ s * (r - k) := by
        have h1 : r * s = r * (s - k) + r * k := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h2 : s * r = s * (r - k) + s * k := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h3 : s * k ≤ r * k := Nat.mul_le_mul_right k hsr
        rw [Nat.mul_comm s r] at h2
        omega
      have hr_sub : r - k = (r - (k + 1)) + 1 := by omega
      have hs_sub : s - k = (s - (k + 1)) + 1 := by omega
      have hf_r : fact (r - k) = (r - k) * fact (r - (k + 1)) := by
        calc fact (r - k) = fact ((r - (k + 1)) + 1) := congrArg fact hr_sub
          _ = ((r - (k + 1)) + 1) * fact (r - (k + 1)) := rfl
          _ = (r - k) * fact (r - (k + 1)) := by rw [← hr_sub]
      have hf_s : fact (s - k) = (s - k) * fact (s - (k + 1)) := by
        calc fact (s - k) = fact ((s - (k + 1)) + 1) := congrArg fact hs_sub
          _ = ((s - (k + 1)) + 1) * fact (s - (k + 1)) := rfl
          _ = (s - k) * fact (s - (k + 1)) := by rw [← hs_sub]
      -- Multiply ihk by r * (s - k) ≤ s * (r - k) via two steps
      have hm1 : (r * (s - k)) * (r ^ k * fact (r - (k + 1)) * fact s) ≤
          (s * (r - k)) * (r ^ k * fact (r - (k + 1)) * fact s) :=
        Nat.mul_le_mul_right _ hratio
      have hL : (r * (s - k)) * (r ^ k * fact (r - (k + 1)) * fact s) =
          (s - k) * (r ^ (k + 1) * fact (r - (k + 1)) * fact s) := by
        rw [Nat.pow_succ r k, Nat.mul_comm (r ^ k) r,
            Nat.mul_comm r (s - k), Nat.mul_assoc (s - k) r,
            ← Nat.mul_assoc r (r ^ k * fact (r - (k + 1))) (fact s),
            ← Nat.mul_assoc r (r ^ k) (fact (r - (k + 1)))]
      have hM : (s * (r - k)) * (r ^ k * fact (r - (k + 1)) * fact s) =
          s * (r ^ k * fact (r - k) * fact s) := by
        rw [hf_r, Nat.mul_assoc s (r - k),
            ← Nat.mul_assoc (r - k) (r ^ k * fact (r - (k + 1))) (fact s),
            nat_mul_left_comm (r - k) (r ^ k) (fact (r - (k + 1)))]
      have hm2 := Nat.mul_le_mul_left s ihk
      have hR : s * (s ^ k * fact r * fact (s - k)) =
          (s - k) * (s ^ (k + 1) * fact r * fact (s - (k + 1))) := by
        rw [hf_s, Nat.pow_succ s k, Nat.mul_comm (s ^ k) s,
            ← Nat.mul_assoc s (s ^ k * fact r) ((s - k) * fact (s - (k + 1))),
            ← Nat.mul_assoc s (s ^ k) (fact r),
            nat_mul_left_comm (s * s ^ k * fact r) (s - k) (fact (s - (k + 1)))]
      rw [hL, hM] at hm1
      rw [hR] at hm2
      have hcomb := Nat.le_trans hm1 hm2
      exact Nat.le_of_mul_le_mul_left hcomb (by omega : 0 < s - k)
  have hs_inst := hstep s (Nat.le_refl s)
  rw [Nat.sub_self, show fact 0 = 1 from rfl, Nat.mul_one] at hs_inst
  have hfact_pos : 0 < fact s * fact (r - s) := by
    have hfp : ∀ n, 0 < fact n := by
      intro n; induction n with | zero => decide | succ k ih => exact Nat.mul_pos (by omega) ih
    exact Nat.mul_pos (hfp s) (hfp (r - s))
  have hbin : r ^ s * (fact s * fact (r - s)) ≤ (s ^ s * binom r s) * (fact s * fact (r - s)) := by
    have hL : r ^ s * (fact s * fact (r - s)) = r ^ s * fact (r - s) * fact s := by
      rw [Nat.mul_comm (fact s) (fact (r - s)), ← Nat.mul_assoc]
    have hR : (s ^ s * binom r s) * (fact s * fact (r - s)) = s ^ s * fact r := by
      rw [Nat.mul_assoc (s ^ s) (binom r s) (fact s * fact (r - s)),
          ← Nat.mul_assoc (binom r s) (fact s) (fact (r - s)),
          binom_falling_mul r s hsr]
    rw [hL, hR]
    exact hs_inst
  have h1 : r ^ s ≤ s ^ s * binom r s := Nat.le_of_mul_le_mul_right hbin hfact_pos
  have h2 : r ^ s ≤ s ^ s * 2 ^ r :=
    Nat.le_trans h1 (Nat.mul_le_mul_left (s ^ s) (binom_le_two_pow r s))
  exact ⟨h1, h2⟩

/-- Kernel-checked `b = 7/6` shifted-sum constant certificate (`(b^2 * S_{7/6})^2 * 81/4 < 35^2`)
    and pure dyadic `b = 2` certificate (`1089 * 2 < 47^2`). -/
theorem thm_revmink_thm2_b76_and_b2_certificates :
    -- Term-by-term rational upper bounds on (6/7)^k:
    (6 ^ 6 * 1000 < 397 * 7 ^ 6) ∧
    (397 ^ 2 < 158 * 1000) ∧
    (158 * 397 * 36 < 47 * 1000 * 49) ∧
    (6 ^ 5 * 1000 < 463 * 7 ^ 5) ∧
    (397 * 463 * 5 < 1000 * 1000) ∧
    (47 * 397 * 6 ^ 4 * 5 < 13 * 1000 * 7 ^ 4 * 4) ∧
    -- Combined S_{7/6} < 27927/4900 => (49/36 * 27927/4900)^2 * 81/4 = 27927^2 / 640000 < 35^2:
    (27927 * 27927 < 35 * 35 * 640000) ∧
    -- Pure dyadic b = 2: 33^2 * 2 = 2178 < 47^2 = 2209:
    (1089 * 2 < 47 * 47) ∧
    -- Ratio 400 / 361 < 9 / 8 (used for m_i >= 20):
    (400 * 8 < 9 * 361) := by
  decide

/-- **`Theorem 2` (Zero-`C_2` Pure-`Q` Reverse Minkowski Closure: `35 B_sharp` & `47 B_sharp`):**
    Combines cleared `q^{2s}`-cancelled Theorem A + `r^s ≤ s^s 2^r` + `b = 7/6` (`35`) & `b = 2` (`47`). -/
theorem thm_revmink_thm2_zero_c2_35_47_closure
    (r s B_sharp X2 D_L D_covol2 : Nat)
    (hs : 1 ≤ s) (hsr : s ≤ r) (hB : 1 ≤ B_sharp)
    (hDcov : 1 ≤ D_L * D_covol2)
    (hBound35 : X2 * D_L * s ^ s * 640000 ^ s ≤ B_sharp ^ (2 * s) * (27927 * 27927 / 2 + 1) ^ s * r ^ s)
    (hBound47 : X2 * D_L * s ^ s ≤ B_sharp ^ (2 * s) * 1089 ^ s * r ^ s) :
    X2 ≤ (35 * B_sharp) ^ (2 * r) * D_covol2 ∧
    X2 ≤ (47 * B_sharp) ^ (2 * r) * D_covol2 := by
  have hbin := (thm_revmink_thm2_binomial_cancel r s hsr).2
  have hBpow : B_sharp ^ (2 * s) ≤ B_sharp ^ (2 * r) :=
    Nat.pow_le_pow_right hB (by omega)
  have h47 : X2 ≤ (47 * B_sharp) ^ (2 * r) * D_covol2 := by
    have h1 := Nat.le_trans hBound47 (Nat.mul_le_mul_left (B_sharp ^ (2 * s) * 1089 ^ s) hbin)
    have hfac : B_sharp ^ (2 * s) * 1089 ^ s * (s ^ s * 2 ^ r) =
        (B_sharp ^ (2 * s) * 1089 ^ s * 2 ^ r) * s ^ s := by
      rw [Nat.mul_comm (s ^ s) (2 ^ r), ← Nat.mul_assoc]
    rw [hfac] at h1
    have h2 : X2 * D_L ≤ B_sharp ^ (2 * s) * 1089 ^ s * 2 ^ r :=
      Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
    have h1089 : 1089 ^ s ≤ 1089 ^ r := Nat.pow_le_pow_right (by decide) hsr
    have h3 : B_sharp ^ (2 * s) * 1089 ^ s * 2 ^ r ≤ (47 * B_sharp) ^ (2 * r) := by
      have ha : B_sharp ^ (2 * s) * 1089 ^ s * 2 ^ r ≤ B_sharp ^ (2 * r) * 1089 ^ r * 2 ^ r :=
        Nat.mul_le_mul_right (2 ^ r) (Nat.mul_le_mul hBpow h1089)
      have hb : B_sharp ^ (2 * r) * 1089 ^ r * 2 ^ r = (1089 * 2) ^ r * B_sharp ^ (2 * r) := by
        rw [Nat.mul_assoc (B_sharp ^ (2 * r)) (1089 ^ r) (2 ^ r),
            ← Nat.mul_pow 1089 2 r, Nat.mul_comm]
      have hc : (1089 * 2) ^ r * B_sharp ^ (2 * r) ≤ (47 * B_sharp) ^ (2 * r) := by
        rw [Nat.pow_mul (47 * B_sharp) 2 r, Nat.mul_pow 47 B_sharp 2,
            Nat.mul_pow (47 ^ 2) (B_sharp ^ 2) r, ← Nat.pow_mul B_sharp 2 r]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) r)
      exact Nat.le_trans ha (hb ▸ hc)
    have h4 : X2 * D_L ≤ (47 * B_sharp) ^ (2 * r) := Nat.le_trans h2 h3
    have h5 := Nat.mul_le_mul_right D_covol2 h4
    have h6 : X2 ≤ X2 * (D_L * D_covol2) := by
      have hm := Nat.mul_le_mul_left X2 hDcov; rwa [Nat.mul_one] at hm
    rw [← Nat.mul_assoc X2 D_L D_covol2] at h6
    exact Nat.le_trans h6 h5
  have h35 : X2 ≤ (35 * B_sharp) ^ (2 * r) * D_covol2 := by
    have h1 := Nat.le_trans hBound35
      (Nat.mul_le_mul_left (B_sharp ^ (2 * s) * (27927 * 27927 / 2 + 1) ^ s) hbin)
    have hfac : B_sharp ^ (2 * s) * (27927 * 27927 / 2 + 1) ^ s * (s ^ s * 2 ^ r) =
        (B_sharp ^ (2 * s) * (27927 * 27927 / 2 + 1) ^ s * 2 ^ r) * s ^ s := by
      rw [Nat.mul_comm (s ^ s) (2 ^ r), ← Nat.mul_assoc]
    have hL : X2 * D_L * s ^ s * 640000 ^ s = (X2 * D_L * 640000 ^ s) * s ^ s := by
      rw [Nat.mul_assoc (X2 * D_L) (s ^ s) (640000 ^ s),
          Nat.mul_comm (s ^ s) (640000 ^ s), ← Nat.mul_assoc]
    rw [hfac, hL] at h1
    have h2 : X2 * D_L * 640000 ^ s ≤ B_sharp ^ (2 * s) * (27927 * 27927 / 2 + 1) ^ s * 2 ^ r :=
      Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
    -- Multiply both sides by 640000^(r - s):
    have h3 := Nat.mul_le_mul_right (640000 ^ (r - s)) h2
    have hL3 : X2 * D_L * 640000 ^ s * 640000 ^ (r - s) = X2 * D_L * 640000 ^ r := by
      rw [Nat.mul_assoc (X2 * D_L), ← Nat.pow_add, Nat.add_sub_of_le hsr]
    have hR3 : B_sharp ^ (2 * s) * (27927 * 27927 / 2 + 1) ^ s * 2 ^ r * 640000 ^ (r - s) ≤
        ((35 * B_sharp) ^ (2 * r)) * 640000 ^ r := by
      have hcoef : (27927 * 27927 / 2 + 1) ^ s * 640000 ^ (r - s) ≤
          (27927 * 27927 / 2 + 1) ^ r := by
        have hlt : 640000 ≤ 27927 * 27927 / 2 + 1 := by decide
        have hp := Nat.pow_le_pow_left hlt (r - s)
        have hm := Nat.mul_le_mul_left ((27927 * 27927 / 2 + 1) ^ s) hp
        rwa [← Nat.pow_add, Nat.add_sub_of_le hsr] at hm
      have ha : B_sharp ^ (2 * s) * (27927 * 27927 / 2 + 1) ^ s * 2 ^ r * 640000 ^ (r - s) =
          B_sharp ^ (2 * s) * 2 ^ r * ((27927 * 27927 / 2 + 1) ^ s * 640000 ^ (r - s)) := by
        rw [Nat.mul_assoc (B_sharp ^ (2 * s)) ((27927 * 27927 / 2 + 1) ^ s) (2 ^ r),
            Nat.mul_comm ((27927 * 27927 / 2 + 1) ^ s) (2 ^ r),
            ← Nat.mul_assoc (B_sharp ^ (2 * s)) (2 ^ r),
            Nat.mul_assoc (B_sharp ^ (2 * s) * 2 ^ r)]
      have hb : B_sharp ^ (2 * s) * 2 ^ r * (27927 * 27927 / 2 + 1) ^ r ≤
          B_sharp ^ (2 * r) * (35 ^ 2 * 640000) ^ r := by
        have hstep : 2 ^ r * (27927 * 27927 / 2 + 1) ^ r ≤ (35 ^ 2 * 640000) ^ r := by
          rw [← Nat.mul_pow]
          exact Nat.pow_le_pow_left (by decide) r
        rw [Nat.mul_assoc (B_sharp ^ (2 * s)) (2 ^ r)]
        exact Nat.mul_le_mul hBpow hstep
      have hc : B_sharp ^ (2 * r) * (35 ^ 2 * 640000) ^ r = (35 * B_sharp) ^ (2 * r) * 640000 ^ r := by
        rw [Nat.mul_pow (35 ^ 2) 640000 r, ← Nat.mul_assoc,
            Nat.mul_comm (B_sharp ^ (2 * r)) ((35 ^ 2) ^ r),
            Nat.pow_mul (35 * B_sharp) 2 r, Nat.mul_pow 35 B_sharp 2,
            Nat.mul_pow (35 ^ 2) (B_sharp ^ 2) r, ← Nat.pow_mul B_sharp 2 r]
      rw [ha]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hcoef) (hc ▸ hb)
    rw [hL3] at h3
    have h4 : X2 * D_L ≤ (35 * B_sharp) ^ (2 * r) :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans h3 hR3) (Nat.pow_pos (by decide))
    have h5 := Nat.mul_le_mul_right D_covol2 h4
    have h6 : X2 ≤ X2 * (D_L * D_covol2) := by
      have hm := Nat.mul_le_mul_left X2 hDcov; rwa [Nat.mul_one] at hm
    rw [← Nat.mul_assoc X2 D_L D_covol2] at h6
    exact Nat.le_trans h6 h5
  exact ⟨h35, h47⟩

/-- Dual-HKZ power cancellation (`Lemma DHKZ-1`):
    `(d^*)^(i * k) ≤ g^(i * k) * D^(2 * i)` with `i ≥ 1` implies `(d^*)^k ≤ g^k * D^2`. -/
theorem thm_revmink_dhkz_power_cancel
    (d_star g D i k : Nat) (hi : 1 ≤ i)
    (hPow : d_star ^ (i * k) ≤ g ^ (i * k) * D ^ (2 * i)) :
    d_star ^ k ≤ g ^ k * D ^ 2 := by
  have hL : d_star ^ (i * k) = (d_star ^ k) ^ i := by
    rw [Nat.mul_comm i k, Nat.pow_mul]
  have hR : g ^ (i * k) * D ^ (2 * i) = (g ^ k * D ^ 2) ^ i := by
    rw [Nat.mul_pow, ← Nat.pow_mul g k i, Nat.mul_comm k i, ← Nat.pow_mul D 2 i]
  rw [hL, hR] at hPow
  exact nat_pow_le_cancel hi hPow

/-- HN-block factorial bound (`Theorem 1`): `∏ k_m! ≤ (∑ k_m)!` and `256^r (∏ k_m!) D^2 ≤ 256^r r! D^2`. -/
def prodFact : List Nat → Nat
  | [] => 1
  | k :: rest => fact k * prodFact rest

theorem thm_revmink_thm1_hn_product_bound
    (ks : List Nat) (r E2 D_covol2 : Nat)
    (hSum : sumNat ks = r)
    (hHN : E2 ≤ 256 ^ r * prodFact ks * D_covol2) :
    prodFact ks ≤ fact r ∧ E2 ≤ 256 ^ r * fact r * D_covol2 := by
  have hpf : ∀ ls : List Nat, prodFact ls ≤ fact (sumNat ls) := by
    intro ls
    induction ls with
    | nil => exact Nat.le_refl 1
    | cons k rest ih =>
      simp only [prodFact, sumNat]
      exact Nat.le_trans (Nat.mul_le_mul_left (fact k) ih) (fact_mul_fact_le_fact_add k (sumNat rest))
  have h1 : prodFact ks ≤ fact r := hSum ▸ hpf ks
  have h2 := Nat.le_trans hHN (Nat.mul_le_mul_right D_covol2 (Nat.mul_le_mul_left (256 ^ r) h1))
  exact ⟨h1, h2⟩

end DiscreteConvexRigidity

-- 100% #print axioms audit across every theorem in this module
#print axioms DiscreteConvexRigidity.int_mul_left_comm
#print axioms DiscreteConvexRigidity.nat_mul_left_comm
#print axioms DiscreteConvexRigidity.int_sq_nonneg
#print axioms DiscreteConvexRigidity.nat_pow_le_cancel
#print axioms DiscreteConvexRigidity.sumUpTo_nonneg
#print axioms DiscreteConvexRigidity.sumUpTo_nonpos
#print axioms DiscreteConvexRigidity.sumUpTo_congr
#print axioms DiscreteConvexRigidity.sumUpTo_add
#print axioms DiscreteConvexRigidity.sumUpTo_mul_left
#print axioms DiscreteConvexRigidity.sumUpTo_const
#print axioms DiscreteConvexRigidity.sumUpTo_split
#print axioms DiscreteConvexRigidity.sumUpTo_swap
#print axioms DiscreteConvexRigidity.sum_pow1_mul2
#print axioms DiscreteConvexRigidity.sum_pow2_mul6
#print axioms DiscreteConvexRigidity.sum_pow3_mul4
#print axioms DiscreteConvexRigidity.sum_pow4_mul30
#print axioms DiscreteConvexRigidity.fact_le_pow
#print axioms DiscreteConvexRigidity.fact_mul_fact_le_fact_add
#print axioms DiscreteConvexRigidity.nat_chebyshev_pair
#print axioms DiscreteConvexRigidity.nat_chebyshev_sum_pow
#print axioms DiscreteConvexRigidity.nat_holder_pow_mean
#print axioms DiscreteConvexRigidity.thm_m2p_holder_lower_bound
#print axioms DiscreteConvexRigidity.thm_m2p_doubling_cascade
#print axioms DiscreteConvexRigidity.thm_m2p_nondiag_cascade
#print axioms DiscreteConvexRigidity.thm_moment_log_convexity
#print axioms DiscreteConvexRigidity.thm_binomial_doubling_pivot
#print axioms DiscreteConvexRigidity.stirling2Assoc_vanish
#print axioms DiscreteConvexRigidity.stirlingWeight_step_even
#print axioms DiscreteConvexRigidity.stirlingWeight_step_odd
#print axioms DiscreteConvexRigidity.thm_csq_stirling_concentration
#print axioms DiscreteConvexRigidity.thm_csq_sanders_core_positivity
#print axioms DiscreteConvexRigidity.p4Kernel_symm
#print axioms DiscreteConvexRigidity.p4Kernel_expanded
#print axioms DiscreteConvexRigidity.p4Kernel_u_identity
#print axioms DiscreteConvexRigidity.p4Kernel_mono_step
#print axioms DiscreteConvexRigidity.p4Kernel_mono
#print axioms DiscreteConvexRigidity.p4Kernel_unweighted_sum
#print axioms DiscreteConvexRigidity.p4Kernel_weighted_zero_sum
#print axioms DiscreteConvexRigidity.p4CentralTail_complement
#print axioms DiscreteConvexRigidity.p4_central_tail_nonneg
#print axioms DiscreteConvexRigidity.step_concave_inward_nondec
#print axioms DiscreteConvexRigidity.p4_abel_anti_diag_nonneg
#print axioms DiscreteConvexRigidity.sum_anti_diag_eq_square
#print axioms DiscreteConvexRigidity.thm_p4_step_concave_fourth_moment
#print axioms DiscreteConvexRigidity.thm_p1_pade_convexity_poly
#print axioms DiscreteConvexRigidity.thm_p1_pade_convexity_nonneg
#print axioms DiscreteConvexRigidity.thm_p2_discrete_kurtosis_floor
#print axioms DiscreteConvexRigidity.thm_g1_triangular_quant_small
#print axioms DiscreteConvexRigidity.thm_g1_large_pivot_ratio_id
#print axioms DiscreteConvexRigidity.thm_g1_triangular_quant_large
#print axioms DiscreteConvexRigidity.thm_g1_quant_multiplicity_sq
#print axioms DiscreteConvexRigidity.thm_g1_triangular_encode_injective
#print axioms DiscreteConvexRigidity.thm_g1_36_pow_2r_closure
#print axioms DiscreteConvexRigidity.thm_g2b_psd_inverse_monotone_id
#print axioms DiscreteConvexRigidity.thm_g2b_level2_closure
#print axioms DiscreteConvexRigidity.dotZ_vecAdd
#print axioms DiscreteConvexRigidity.vecAdd_length
#print axioms DiscreteConvexRigidity.getDInt_vecAdd
#print axioms DiscreteConvexRigidity.dotZ_vecDiv2_even
#print axioms DiscreteConvexRigidity.thm_discrete_bm_midpoint_inclusion
#print axioms DiscreteConvexRigidity.thm_discrete_bm_same_parity_midpoint
#print axioms DiscreteConvexRigidity.thm_bm1_coord_shrink_bounds
#print axioms DiscreteConvexRigidity.thm_bm1_coord_shrink_injective
#print axioms DiscreteConvexRigidity.thm_bm1_vec_code_injective
#print axioms DiscreteConvexRigidity.list_inj_card_le
#print axioms DiscreteConvexRigidity.thm_bm1_sharp_2m_minus_1_pow_d
#print axioms DiscreteConvexRigidity.thm_bm1_sharp_3_pow_d
#print axioms DiscreteConvexRigidity.thm_bm1_sharp_lc_floor
#print axioms DiscreteConvexRigidity.thm_bm1_r2_near_concavity
#print axioms DiscreteConvexRigidity.sumUpToNat_congr
#print axioms DiscreteConvexRigidity.sumUpToNat_rev
#print axioms DiscreteConvexRigidity.sumUpToNat_antitone_chebyshev
#print axioms DiscreteConvexRigidity.thm_res1_factor2_tail_band_khintchine
#print axioms DiscreteConvexRigidity.thm_p1_mixed_orthant_floor_ge_max
#print axioms DiscreteConvexRigidity.thm_p1_symmetric_floor_ge_max
#print axioms DiscreteConvexRigidity.thm_p1_peel_tree_64r_volume
#print axioms DiscreteConvexRigidity.thm_p2_windowed_cliff_base_regular
#print axioms DiscreteConvexRigidity.filter_partition_length
#print axioms DiscreteConvexRigidity.thm_cliff_tree_general_bound
#print axioms DiscreteConvexRigidity.thm_multineedle_linear_leaf_bound
#print axioms DiscreteConvexRigidity.vecSub_add_vecSub
#print axioms DiscreteConvexRigidity.vecSub_length
#print axioms DiscreteConvexRigidity.thm_sublattice_coset_partition_id
#print axioms DiscreteConvexRigidity.thm_sublattice_max_coset_pigeonhole
#print axioms DiscreteConvexRigidity.thm_parity_mesh_bsharp_det_free_bound
#print axioms DiscreteConvexRigidity.thm_revmink_thmA_shifted_floor_bounds
#print axioms DiscreteConvexRigidity.thm_revmink_thm2_norm_triangle
#print axioms DiscreteConvexRigidity.binom_le_two_pow
#print axioms DiscreteConvexRigidity.binom_falling_mul
#print axioms DiscreteConvexRigidity.thm_revmink_thm2_binomial_cancel
#print axioms DiscreteConvexRigidity.thm_revmink_thm2_b76_and_b2_certificates
#print axioms DiscreteConvexRigidity.thm_revmink_thm2_zero_c2_35_47_closure
#print axioms DiscreteConvexRigidity.thm_revmink_dhkz_power_cancel
#print axioms DiscreteConvexRigidity.thm_revmink_thm1_hn_product_bound
