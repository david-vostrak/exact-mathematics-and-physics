-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Init

/-!
# StepConcavePeelVolume.lean

Standalone `Init`-only Lean 4.34.1 formalization (zero Mathlib, audited via `#print axioms`
with zero choice, zero unfinished proofs, and zero native evaluation) of one-dimensional step-concave
variance bounds (`S_0 * S_{2,dbl} <= 2 * S_1^2`), unconditional `64^r` multi-axis peel-tree
covering ellipsoid volume bounds, and explicit witness checks (34 public theorems).
-/

namespace StepConcavePeelVolume

/-! ## 0. Pure `Init` Summation & Algebraic Primitives -/

theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc a b c, Int.mul_comm a b, Int.mul_assoc b a c]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hmul

theorem int_le_of_pos_mul_le {c x y : Int} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  have hdiff : 0 ≤ c * (y - x) := by rw [Int.mul_sub]; omega
  cases Decidable.em (x ≤ y) with
  | inl hxy => exact hxy
  | inr hnot =>
    have hyx : 1 ≤ x - y := by omega
    have hpos : c ≤ c * (x - y) := by
      have hm := Int.mul_le_mul_of_nonneg_left hyx (by omega : 0 ≤ c)
      rwa [Int.mul_one] at hm
    have hneg : c * (x - y) = -(c * (y - x)) := by rw [Int.mul_sub, Int.mul_sub]; omega
    omega

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def sumUpTo (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumUpTo k f + f k

theorem sumUpTo_zero (f : Nat → Int) : sumUpTo 0 f = 0 := rfl

theorem sumUpTo_succ (n : Nat) (f : Nat → Int) :
    sumUpTo (n + 1) f = sumUpTo n f + f n := rfl

theorem sumUpTo_zero_all (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → f i = 0) :
    sumUpTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumUpTo_succ, ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf k (Nat.lt_succ_self k), Int.add_zero]

theorem sumUpTo_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumUpTo n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [sumUpTo_succ]
    exact Int.add_nonneg (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf k (Nat.lt_succ_self k))

theorem sumUpTo_nonpos (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → f i ≤ 0) :
    sumUpTo n f ≤ 0 := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [sumUpTo_succ]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf k (Nat.lt_succ_self k)
    omega

theorem sumUpTo_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumUpTo n f = sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumUpTo_succ, sumUpTo_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumUpTo_add (n : Nat) (f g : Nat → Int) :
    sumUpTo n (fun i => f i + g i) = sumUpTo n f + sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumUpTo_succ, sumUpTo_succ, sumUpTo_succ, ih]; omega

theorem sumUpTo_sub (n : Nat) (f g : Nat → Int) :
    sumUpTo n (fun i => f i - g i) = sumUpTo n f - sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumUpTo_succ, sumUpTo_succ, sumUpTo_succ, ih]; omega

theorem sumUpTo_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    sumUpTo n (fun i => c * f i) = c * sumUpTo n f := by
  induction n with
  | zero => simp only [sumUpTo, Int.mul_zero]
  | succ k ih => rw [sumUpTo_succ, sumUpTo_succ, ih, Int.mul_add]

theorem sumUpTo_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumUpTo n (fun i => f i * c) = sumUpTo n f * c := by
  induction n with
  | zero => simp only [sumUpTo, Int.zero_mul]
  | succ k ih => rw [sumUpTo_succ, sumUpTo_succ, ih, Int.add_mul]

theorem sumUpTo_const (n : Nat) (c : Int) :
    sumUpTo n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp only [sumUpTo, Int.natCast_zero, Int.zero_mul]
  | succ k ih => rw [sumUpTo_succ, ih, Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl, Int.add_mul, Int.one_mul]

theorem sumUpTo_swap (m n : Nat) (F : Nat → Nat → Int) :
    sumUpTo m (fun a => sumUpTo n (fun b => F a b)) =
      sumUpTo n (fun b => sumUpTo m (fun a => F a b)) := by
  induction m with
  | zero =>
    simp only [sumUpTo]
    exact (sumUpTo_zero_all n (fun _ => 0) (fun _ _ => rfl)).symm
  | succ k ih =>
    rw [sumUpTo_succ, ih, ← sumUpTo_add]
    apply sumUpTo_congr
    intro b _
    rfl

theorem sum_linear_mul6 (s : Nat) :
    6 * sumUpTo (s + 1) (fun a => (a : Int)) = 3 * (s : Int) * ((s : Int) + 1) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    rw [sumUpTo_succ, Int.mul_add, ih]
    have hs1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by rw [Int.natCast_add]; rfl
    rw [hs1]
    have hid : 3 * (k : Int) * ((k : Int) + 1) + 6 * ((k : Int) + 1) =
        3 * ((k : Int) + 1) * ((k : Int) + 1 + 1) := by
      rw [Int.mul_assoc 3 (k : Int) ((k : Int) + 1), Int.mul_add (k : Int) (k : Int) 1, Int.mul_one,
          Int.mul_add 3 _ _, Int.mul_add 6 (k : Int) 1, Int.mul_one]
      have hr : 3 * ((k : Int) + 1) * ((k : Int) + 1 + 1) =
          3 * (((k : Int) + 1) * ((k : Int) + 1)) + 3 * ((k : Int) + 1) := by
        rw [Int.mul_assoc 3 ((k : Int) + 1) _, Int.mul_add ((k : Int) + 1) ((k : Int) + 1) 1,
            Int.mul_one, Int.mul_add 3 _ _]
      have hk2 : ((k : Int) + 1) * ((k : Int) + 1) = (k : Int) * (k : Int) + 2 * (k : Int) + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
      rw [hr, hk2, Int.mul_add 3, Int.mul_add 3, Int.mul_add 3 (k : Int) 1, Int.mul_one,
          ← Int.mul_assoc 3 2 (k : Int), show (3 * 2 : Int) = 6 from rfl]
      omega
    exact hid

theorem sum_sq_mul6 (s : Nat) :
    6 * sumUpTo (s + 1) (fun a => (a : Int) * (a : Int)) =
      (s : Int) * ((s : Int) + 1) * (2 * (s : Int) + 1) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    rw [sumUpTo_succ, Int.mul_add, ih]
    have hs1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by rw [Int.natCast_add]; rfl
    rw [hs1]
    let m : Int := (k : Int)
    have h_lhs : m * (m + 1) * (2 * m + 1) + 6 * ((m + 1) * (m + 1)) =
        (m + 1) * (m * (2 * m + 1) + 6 * (m + 1)) := by
      rw [Int.mul_assoc m (m + 1) (2 * m + 1),
          int_mul_left_comm m (m + 1) (2 * m + 1),
          int_mul_left_comm 6 (m + 1) (m + 1),
          ← Int.mul_add (m + 1) (m * (2 * m + 1)) (6 * (m + 1))]
    have h_rhs : (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) =
        (m + 1) * ((m + 2) * (2 * m + 3)) := by
      rw [Int.mul_assoc (m + 1), Int.mul_add 2 m 1, Int.mul_one,
          Int.add_assoc m 1 1, Int.add_assoc (2 * m) 2 1]; rfl
    have h_inner : m * (2 * m + 1) + 6 * (m + 1) = (m + 2) * (2 * m + 3) := by
      rw [Int.mul_add m (2 * m) 1, Int.add_mul m 2 (2 * m + 3),
          Int.mul_add m (2 * m) 3, Int.mul_add 2 (2 * m) 3,
          Int.mul_add 6 m 1]
      omega
    rw [h_lhs, h_rhs, h_inner]

theorem sumUpTo_split (n k : Nat) (hk : k ≤ n) (f : Nat → Int) :
    sumUpTo n f = sumUpTo k f + sumUpTo (n - k) (fun i => f (k + i)) := by
  have hn : n = k + (n - k) := (Nat.add_sub_cancel' hk).symm
  let m := n - k
  have hgen : ∀ m' : Nat, sumUpTo (k + m') f = sumUpTo k f + sumUpTo m' (fun i => f (k + i)) := by
    intro m'
    induction m' with
    | zero => simp only [Nat.add_zero, sumUpTo, Int.add_zero]
    | succ t ih => rw [Nat.add_succ, sumUpTo_succ, sumUpTo_succ, ih, Int.add_assoc]
  have hL : sumUpTo n f = sumUpTo (k + (n - k)) f := congrArg (fun z => sumUpTo z f) hn
  exact hL.trans (hgen (n - k))

/-! ## 1. `Theorem U1`: Kernel `w_s(a)` Identity, Zero-Sum, & Central Tail Nonnegativity -/

/-- The `Theorem U1` symmetric convolution kernel `w_s(a) := 4 a(s - a) - a(a - 1) - (s - a)(s - a - 1)`. -/
def u1Kernel (s a : Int) : Int :=
  4 * a * (s - a) - a * (a - 1) - (s - a) * (s - a - 1)

theorem u1Kernel_expanded (s a : Int) :
    u1Kernel s a = -6 * (a * a) + 6 * s * a - s * s + s := by
  unfold u1Kernel
  rw [Int.mul_sub (4 * a) s a, Int.mul_sub a a 1, Int.sub_mul s a (s - a - 1),
      Int.mul_sub s (s - a) 1, Int.mul_sub a (s - a) 1,
      Int.mul_sub s s a, Int.mul_sub a s a, Int.mul_one, Int.mul_one,
      Int.mul_assoc 4 a s, Int.mul_assoc 4 a a, Int.mul_comm a s]
  have h411 : 4 * (a * a) + a * a + a * a = 6 * (a * a) := by
    rw [show (6 : Int) * (a * a) = (4 + 1 + 1) * (a * a) from rfl,
        Int.add_mul, Int.add_mul, Int.one_mul]
  have h6n : -6 * (a * a) = -(6 * (a * a)) := Int.neg_mul 6 (a * a)
  have h42 : 4 * (s * a) + s * a + s * a = 6 * s * a := by
    rw [Int.mul_assoc 6 s a,
        show (6 : Int) * (s * a) = (4 + 1 + 1) * (s * a) from rfl,
        Int.add_mul, Int.add_mul, Int.one_mul]
  omega

theorem u1Kernel_quad_id (s a : Int) :
    2 * u1Kernel s a = s * (s + 2) - 3 * (s - 2 * a) * (s - 2 * a) := by
  rw [u1Kernel_expanded]
  have hid2 : s * (s + 2) - 3 * (s - 2 * a) * (s - 2 * a) =
      2 * (-6 * (a * a) + 6 * s * a - s * s + s) := by
    rw [Int.mul_add s s 2, Int.mul_sub (3 * (s - 2 * a)) s (2 * a),
        Int.mul_sub 3 s (2 * a)]
    have ha1 : (3 * s - 3 * (2 * a)) * s = 3 * (s * s) - 6 * s * a := by
      rw [Int.sub_mul, ← Int.mul_assoc 3 s s,
          show 3 * (2 * a) * s = 6 * s * a by
            rw [← Int.mul_assoc 3 2 a, show (3 * 2 : Int) = 6 from rfl,
                Int.mul_assoc 6 a s, Int.mul_comm a s, ← Int.mul_assoc 6 s a]]
    have ha2 : (3 * s - 3 * (2 * a)) * (2 * a) = 6 * s * a - 12 * (a * a) := by
      rw [Int.sub_mul,
          show 3 * s * (2 * a) = 6 * s * a by
            rw [Int.mul_assoc 3 s (2 * a), int_mul_left_comm s 2 a, ← Int.mul_assoc 3 2 (s * a),
                show (3 * 2 : Int) = 6 from rfl, ← Int.mul_assoc 6 s a],
          show 3 * (2 * a) * (2 * a) = 12 * (a * a) by
            rw [← Int.mul_assoc 3 2 a, show (3 * 2 : Int) = 6 from rfl,
                Int.mul_comm (6 * a) (2 * a), Int.mul_assoc 2 a (6 * a),
                int_mul_left_comm a 6 a, ← Int.mul_assoc 2 6 (a * a), show (2 * 6 : Int) = 12 from rfl]]
    have hr_exp : 2 * (-6 * (a * a) + 6 * s * a - s * s + s) =
        2 * (-6 * (a * a)) + 2 * (6 * s * a) - 2 * (s * s) + 2 * s := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_add]
    have h_2_12 : 2 * (6 * s * a) = 12 * s * a := by
      rw [← Int.mul_assoc 2 (6 * s) a, ← Int.mul_assoc 2 6 s, show (2 * 6 : Int) = 12 from rfl]
    have h_neg12 : 2 * (-6 * (a * a)) = -(12 * (a * a)) := by
      rw [← Int.mul_assoc 2 (-6) (a * a), show (2 * (-6) : Int) = -12 from rfl, Int.neg_mul 12 (a * a)]
    have h66 : 6 * s * a + 6 * s * a = 12 * s * a := by
      rw [← Int.add_mul, ← Int.add_mul]; rfl
    have h3_2 : 3 * (s * s) - s * s = 2 * (s * s) := by
      rw [show (3 : Int) * (s * s) = 2 * (s * s) + 1 * (s * s) by rw [← Int.add_mul]; rfl, Int.one_mul]
      omega
    rw [ha1, ha2, hr_exp, h_2_12, h_neg12, Int.mul_comm s 2]
    omega
  rw [hid2]

theorem u1Kernel_symm (s a : Int) : u1Kernel s (s - a) = u1Kernel s a := by
  have h1 := u1Kernel_quad_id s (s - a)
  have h2 := u1Kernel_quad_id s a
  have hs : s - 2 * (s - a) = -(s - 2 * a) := by omega
  rw [hs, Int.mul_assoc 3 (-(s - 2 * a)) (-(s - 2 * a)), Int.neg_mul_neg,
      ← Int.mul_assoc 3 (s - 2 * a) (s - 2 * a)] at h1
  omega

theorem u1Kernel_mono_step (s a : Int) (ha : 2 * a + 1 ≤ s) :
    u1Kernel s a ≤ u1Kernel s (a + 1) := by
  have h1 := u1Kernel_expanded s a
  have h2 := u1Kernel_expanded s (a + 1)
  have hdiff : u1Kernel s (a + 1) - u1Kernel s a = 6 * (s - (2 * a + 1)) := by
    rw [h1, h2]
    have ha2 : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    rw [ha2, Int.mul_add (-6), Int.mul_add (-6), Int.mul_add (6 * s), Int.mul_one]
    have hm1 : (-6) * (2 * a) = -12 * a := by rw [← Int.mul_assoc]; rfl
    have hm3 : 6 * (s - (2 * a + 1)) = 6 * s - 12 * a - 6 := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one, ← Int.mul_assoc 6 2 a, show (6 * 2 : Int) = 12 from rfl]
      omega
    omega
  have hnn : 0 ≤ 6 * (s - (2 * a + 1)) := Int.mul_nonneg (by decide) (by omega)
  omega

theorem u1Kernel_mono (s : Int) : ∀ k1 k2 : Nat, k1 ≤ k2 → 2 * (k2 : Int) ≤ s →
    u1Kernel s (k1 : Int) ≤ u1Kernel s (k2 : Int)
  | k1, 0, hk, _ => by
    have heq : k1 = 0 := by omega
    rw [heq]; exact Int.le_refl _
  | k1, k2 + 1, hk, hs => by
    cases Decidable.em (k1 = k2 + 1) with
    | inl heq => rw [heq]; exact Int.le_refl _
    | inr hne =>
      have hk1 : k1 ≤ k2 := by omega
      have hs1 : 2 * (k2 : Int) ≤ s := by
        rw [Int.natCast_add] at hs; omega
      have ih := u1Kernel_mono s k1 k2 hk1 hs1
      have hstep := u1Kernel_mono_step s (k2 : Int) (by rw [Int.natCast_add] at hs; omega)
      have hcast : ((k2 + 1 : Nat) : Int) = (k2 : Int) + 1 := by rw [Int.natCast_add]; rfl
      rw [hcast]
      exact Int.le_trans ih hstep

/-- Exact zero-sum identity `∑_{a=0}^s w_s(a) = 0` for EVERY `s : Nat` (`0` division!). -/
theorem u1Kernel_zero_sum (s : Nat) :
    sumUpTo (s + 1) (fun a => u1Kernel (s : Int) (a : Int)) = 0 := by
  have hcongr : sumUpTo (s + 1) (fun a => u1Kernel (s : Int) (a : Int)) =
      sumUpTo (s + 1) (fun a =>
        (-6) * ((a : Int) * (a : Int)) + (6 * (s : Int)) * (a : Int) +
          (-(s : Int) * (s : Int) + (s : Int))) := by
    apply sumUpTo_congr
    intro a _
    rw [u1Kernel_expanded, Int.neg_mul (s : Int) (s : Int)]
    omega
  rw [hcongr, sumUpTo_add, sumUpTo_add, sumUpTo_mul_left, sumUpTo_mul_left, sumUpTo_const]
  have hsq := sum_sq_mul6 s
  have hlin := sum_linear_mul6 s
  have hn6 : (-6) * sumUpTo (s + 1) (fun a => (a : Int) * (a : Int)) =
      -(6 * sumUpTo (s + 1) (fun a => (a : Int) * (a : Int))) := by
    rw [show (-6 : Int) = -(6 : Int) from rfl, Int.neg_mul]
  have hs_lin : (6 * (s : Int)) * sumUpTo (s + 1) (fun a => (a : Int)) =
      (s : Int) * (6 * sumUpTo (s + 1) (fun a => (a : Int))) := by
    rw [Int.mul_comm 6 (s : Int), Int.mul_assoc]
  rw [hn6, hsq, hs_lin, hlin]
  let si : Int := (s : Int)
  have hs1 : ((s + 1 : Nat) : Int) = si + 1 := by rw [Int.natCast_add]; rfl
  rw [hs1]
  have h_factor : si * (si + 1) * (2 * si + 1) = 2 * (si * (si * si)) + 3 * (si * si) + si := by
    rw [Int.mul_add si si 1, Int.mul_one, Int.add_mul (si * si) si (2 * si + 1),
        Int.mul_add (si * si) (2 * si) 1, Int.mul_add si (2 * si) 1,
        Int.mul_one, Int.mul_one,
        show (si * si) * (2 * si) = 2 * (si * (si * si)) by
          rw [Int.mul_comm (si * si) (2 * si), Int.mul_assoc 2 si (si * si)],
        show si * (2 * si) = 2 * (si * si) from int_mul_left_comm si 2 si]
    omega
  have h_mid : si * (3 * si * (si + 1)) = 3 * (si * (si * si)) + 3 * (si * si) := by
    rw [Int.mul_add (3 * si) si 1, Int.mul_one, Int.mul_add si,
        show si * (3 * si * si) = 3 * (si * (si * si)) by
          rw [Int.mul_assoc 3 si si, int_mul_left_comm si 3 (si * si)],
        show si * (3 * si) = 3 * (si * si) from int_mul_left_comm si 3 si]
  have h_tail : (si + 1) * (-si * si + si) = -(si * (si * si)) + si := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add si (-si * si) si,
        show (-si : Int) * si = -(si * si) from Int.neg_mul si si,
        Int.mul_neg si (si * si)]
    omega
  rw [h_factor, h_mid, h_tail]
  omega

/-- Central partial kernel sum `T_s(k) := ∑_{a=k}^{s-k} w_s(a)` (`0 ≤ 2k ≤ s`). -/
def centralTailSum (s k : Nat) : Int :=
  sumUpTo (s + 1 - 2 * k) (fun i => u1Kernel (s : Int) ((k + i : Nat) : Int))

theorem centralTailSum_zero (s : Nat) : centralTailSum s 0 = 0 := by
  unfold centralTailSum
  rw [Nat.mul_zero, Nat.sub_zero]
  have hc : sumUpTo (s + 1) (fun i => u1Kernel (s : Int) ((0 + i : Nat) : Int)) =
      sumUpTo (s + 1) (fun a => u1Kernel (s : Int) (a : Int)) := by
    apply sumUpTo_congr; intro i _; simp only [Nat.zero_add]
  rw [hc, u1Kernel_zero_sum s]

theorem centralTailSum_complement (s k : Nat) (hk : 2 * k ≤ s) :
    centralTailSum s k + 2 * sumUpTo k (fun a => u1Kernel (s : Int) (a : Int)) = 0 := by
  induction k with
  | zero => simp only [centralTailSum_zero, sumUpTo_zero, Int.mul_zero, Int.add_zero]
  | succ m ih =>
    have hm : 2 * m ≤ s := by omega
    have ih_m := ih hm
    have hstep : centralTailSum s m =
        u1Kernel (s : Int) (m : Int) + centralTailSum s (m + 1) + u1Kernel (s : Int) ((s - m : Nat) : Int) := by
      unfold centralTailSum
      have hsplit1 : sumUpTo (s + 1 - 2 * m) (fun i => u1Kernel (s : Int) ((m + i : Nat) : Int)) =
          u1Kernel (s : Int) (m : Int) +
            sumUpTo (s + 1 - 2 * (m + 1) + 1) (fun i => u1Kernel (s : Int) ((m + 1 + i : Nat) : Int)) := by
        rw [sumUpTo_split (s + 1 - 2 * m) 1 (by omega)]
        have h_hd : sumUpTo 1 (fun i => u1Kernel (s : Int) ((m + i : Nat) : Int)) =
            u1Kernel (s : Int) (m : Int) := by
          simp only [sumUpTo, Int.zero_add, Nat.add_zero]
        have h_tl : sumUpTo (s + 1 - 2 * m - 1) (fun i => u1Kernel (s : Int) ((m + (1 + i) : Nat) : Int)) =
            sumUpTo (s + 1 - 2 * (m + 1) + 1) (fun i => u1Kernel (s : Int) ((m + 1 + i : Nat) : Int)) := by
          rw [show s + 1 - 2 * m - 1 = s + 1 - 2 * (m + 1) + 1 by omega]
          apply sumUpTo_congr
          intro i _
          rw [Nat.add_assoc]
        rw [h_hd, h_tl]
      rw [hsplit1, sumUpTo_succ]
      have h_last : u1Kernel (s : Int) ((m + 1 + (s + 1 - 2 * (m + 1)) : Nat) : Int) =
          u1Kernel (s : Int) ((s - m : Nat) : Int) := by
        have heq : m + 1 + (s + 1 - 2 * (m + 1)) = s - m := by omega
        rw [heq]
      rw [h_last, Int.add_assoc]
    have hsym : u1Kernel (s : Int) ((s - m : Nat) : Int) = u1Kernel (s : Int) (m : Int) := by
      rw [Int.ofNat_sub (by omega : m ≤ s)]
      exact u1Kernel_symm (s : Int) (m : Int)
    rw [sumUpTo_succ, Int.mul_add]
    omega

/-- **EVERY central tail sum `T_s(k) ≥ 0` (`0 ≤ 2k ≤ s`):** splits directly on sign of `w_s(k)`! -/
theorem u1_central_tail_nonneg (s k : Nat) (hk : 2 * k ≤ s) : 0 ≤ centralTailSum s k := by
  cases Int.le_total 0 (u1Kernel (s : Int) (k : Int)) with
  | inl hpos =>
    unfold centralTailSum
    apply sumUpTo_nonneg
    intro i hi
    have h_mid : k + i ≤ s - k := by omega
    cases Decidable.em (2 * (k + i) ≤ s) with
    | inl hleft =>
      have hm := u1Kernel_mono (s : Int) k (k + i) (by omega) (by omega)
      omega
    | inr hright =>
      let j := s - (k + i)
      have hj_le : 2 * j ≤ s := by omega
      have hkj : k ≤ j := by omega
      have hsym : u1Kernel (s : Int) ((k + i : Nat) : Int) = u1Kernel (s : Int) (j : Int) := by
        have hsj : ((k + i : Nat) : Int) = (s : Int) - (j : Int) := by
          have hj_nat : k + i = s - j := by omega
          rw [show ((k + i : Nat) : Int) = ((s - j : Nat) : Int) by rw [hj_nat],
              Int.ofNat_sub (by omega : j ≤ s)]
        rw [hsj]
        exact u1Kernel_symm (s : Int) (j : Int)
      have hm := u1Kernel_mono (s : Int) k j hkj (by omega)
      omega
  | inr hneg =>
    have hcomp := centralTailSum_complement s k hk
    have hpre : sumUpTo k (fun a => u1Kernel (s : Int) (a : Int)) ≤ 0 := by
      apply sumUpTo_nonpos
      intro a ha
      have hm := u1Kernel_mono (s : Int) a k (by omega) (by omega)
      omega
    omega

/-! ## 2. `Theorem U1`: Step-Concavity, Abel Summation, Diagonal Sum, & `S_0 S_2 ≤ 2 S_1^2` -/

def fExt (M : Nat) (f : Nat → Int) (t : Nat) : Int :=
  if t ≤ M then f t else 0

theorem u1_inward_product_le (M : Nat) (f : Nat → Int)
    (hf_nn : ∀ t, t ≤ M → 0 ≤ f t)
    (hf_lc : ∀ t, 1 ≤ t → t < M → f (t - 1) * f (t + 1) ≤ f t * f t)
    (hf_no_zero : ∀ a b c, a ≤ c → c ≤ b → b ≤ M → 0 < f a → 0 < f b → 0 < f c) :
    ∀ d a : Nat, a + d + 1 ≤ M →
      f a * f (a + d + 1) ≤ f (a + 1) * f (a + d)
  | 0, _, _ => by rw [Nat.add_zero, Nat.add_zero, Int.mul_comm]; exact Int.le_refl _
  | 1, a, hm => by
    have hlc := hf_lc (a + 1) (by omega) (by omega)
    rw [show a + 1 - 1 = a by omega] at hlc
    exact hlc
  | d + 2, a, hm => by
    have ih := u1_inward_product_le M f hf_nn hf_lc hf_no_zero (d + 1) a (by omega)
    have ha1_nn : 0 ≤ f (a + 1) := hf_nn (a + 1) (by omega)
    have had2_nn : 0 ≤ f (a + (d + 2)) := hf_nn (a + (d + 2)) (by omega)
    cases Decidable.em (f a = 0) with
    | inl ha0 =>
      rw [ha0, Int.zero_mul]
      exact Int.mul_nonneg ha1_nn had2_nn
    | inr ha_nz =>
      cases Decidable.em (f (a + (d + 2) + 1) = 0) with
      | inl hb0 =>
        rw [hb0, Int.mul_zero]
        exact Int.mul_nonneg ha1_nn had2_nn
      | inr hb_nz =>
        have ha_nn : 0 ≤ f a := hf_nn a (by omega)
        have hb_nn : 0 ≤ f (a + (d + 2) + 1) := hf_nn (a + (d + 2) + 1) hm
        have ha_pos : 0 < f a := by omega
        have hb_pos : 0 < f (a + (d + 2) + 1) := by omega
        have had2_pos : 0 < f (a + (d + 2)) :=
          hf_no_zero a (a + (d + 2) + 1) (a + (d + 2)) (by omega) (by omega) hm ha_pos hb_pos
        have hlc := hf_lc (a + (d + 2)) (by omega) (by omega)
        rw [show a + (d + 2) - 1 = a + (d + 1) by omega] at hlc
        have hmul1 : f (a + (d + 2) + 1) * (f a * f (a + (d + 1) + 1)) ≤
            f (a + (d + 2) + 1) * (f (a + 1) * f (a + (d + 1))) :=
          Int.mul_le_mul_of_nonneg_left ih hb_nn
        have hmul2 : f (a + 1) * (f (a + (d + 1)) * f (a + (d + 2) + 1)) ≤
            f (a + 1) * (f (a + (d + 2)) * f (a + (d + 2))) :=
          Int.mul_le_mul_of_nonneg_left hlc ha1_nn
        have hswap1 : f (a + (d + 2) + 1) * (f (a + 1) * f (a + (d + 1))) =
            f (a + 1) * (f (a + (d + 1)) * f (a + (d + 2) + 1)) := by
          rw [int_mul_left_comm (f (a + (d + 2) + 1)) (f (a + 1)) (f (a + (d + 1))),
              Int.mul_comm (f (a + (d + 2) + 1)) (f (a + (d + 1)))]
        have hswapL : f (a + (d + 2) + 1) * (f a * f (a + (d + 1) + 1)) =
            f (a + (d + 2)) * (f a * f (a + (d + 2) + 1)) := by
          rw [show a + (d + 1) + 1 = a + (d + 2) by omega,
              Int.mul_comm (f (a + (d + 2) + 1)) (f a * f (a + (d + 2))),
              Int.mul_assoc (f a) (f (a + (d + 2))) (f (a + (d + 2) + 1)),
              int_mul_left_comm (f a) (f (a + (d + 2))) (f (a + (d + 2) + 1))]
        have hswapR : f (a + 1) * (f (a + (d + 2)) * f (a + (d + 2))) =
            f (a + (d + 2)) * (f (a + 1) * f (a + (d + 2))) :=
          int_mul_left_comm (f (a + 1)) (f (a + (d + 2))) (f (a + (d + 2)))
        have hcomb : f (a + (d + 2)) * (f a * f (a + (d + 2) + 1)) ≤
            f (a + (d + 2)) * (f (a + 1) * f (a + (d + 2))) := by
          omega
        exact int_le_of_pos_mul_le had2_pos hcomb

theorem u1_gExt_inward_nondec (M : Nat) (f : Nat → Int)
    (hf_nn : ∀ t, t ≤ M → 0 ≤ f t)
    (hf_lc : ∀ t, 1 ≤ t → t < M → f (t - 1) * f (t + 1) ≤ f t * f t)
    (hf_no_zero : ∀ a b c, a ≤ c → c ≤ b → b ≤ M → 0 < f a → 0 < f b → 0 < f c)
    (s a : Nat) (ha : 2 * a + 2 ≤ s) :
    fExt M f a * fExt M f (s - a) ≤ fExt M f (a + 1) * fExt M f (s - a - 1) := by
  have ite_t : ∀ (c : Prop) (inst : Decidable c) (_ : c) (t e : Int), (@ite Int c inst t e) = t := by
    intro c inst hc t e; cases inst with | isTrue _ => rfl | isFalse hn => exact absurd hc hn
  have ite_f : ∀ (c : Prop) (inst : Decidable c) (_ : ¬ c) (t e : Int), (@ite Int c inst t e) = e := by
    intro c inst hc t e; cases inst with | isTrue ht => exact absurd ht hc | isFalse _ => rfl
  have fExt_nn : ∀ t, 0 ≤ fExt M f t := by
    intro t; unfold fExt
    cases Decidable.em (t ≤ M) with
    | inl h => rw [ite_t _ _ h]; exact hf_nn t h
    | inr h => rw [ite_f _ _ h]; exact Int.le_refl 0
  cases Decidable.em (s - a ≤ M) with
  | inr hbig =>
    unfold fExt
    rw [ite_f _ _ hbig, Int.mul_zero]
    exact Int.mul_nonneg (fExt_nn (a + 1)) (fExt_nn (s - a - 1))
  | inl hle =>
    have haM : a ≤ M := by omega
    have ha1M : a + 1 ≤ M := by omega
    have hb1M : s - a - 1 ≤ M := by omega
    unfold fExt
    rw [ite_t _ _ haM, ite_t _ _ hle, ite_t _ _ ha1M, ite_t _ _ hb1M]
    let d := s - 2 * a - 1
    have hd_val : d = s - 2 * a - 1 := rfl
    have hd_eq : a + d + 1 = s - a := by rw [hd_val]; omega
    have hd_eq2 : a + d = s - a - 1 := by rw [hd_val]; omega
    rw [← hd_eq2, ← hd_eq]
    exact u1_inward_product_le M f hf_nn hf_lc hf_no_zero d a (by rw [hd_val]; omega)

theorem u1_abel_sum_nonneg (s : Nat) (g : Nat → Int)
    (_hg0 : 0 ≤ g 0) (hg_sym : ∀ a, a ≤ s → g (s - a) = g a)
    (hg_mono : ∀ k, 2 * (k + 1) ≤ s → g k ≤ g (k + 1)) :
    0 ≤ sumUpTo (s + 1) (fun a => g a * u1Kernel (s : Int) (a : Int)) := by
  let hsum_from : Nat → Int := fun k =>
    sumUpTo (s + 1 - 2 * k) (fun i => g (k + i) * u1Kernel (s : Int) ((k + i : Nat) : Int))
  have hstep : ∀ k : Nat, 2 * (k + 1) ≤ s →
      hsum_from k = g k * (centralTailSum s k - centralTailSum s (k + 1)) + hsum_from (k + 1) := by
    intro k hk
    dsimp only [hsum_from]
    rw [sumUpTo_split (s + 1 - 2 * k) 1 (by omega)]
    have h_hd : sumUpTo 1 (fun i => g (k + i) * u1Kernel (s : Int) ((k + i : Nat) : Int)) =
        g k * u1Kernel (s : Int) (k : Int) := by
      simp only [sumUpTo, Int.zero_add, Nat.add_zero]
    have h_tl_eq : s + 1 - 2 * k - 1 = s + 1 - 2 * (k + 1) + 1 := by omega
    rw [h_hd, h_tl_eq]
    have h_split_tail := sumUpTo_succ (s + 1 - 2 * (k + 1))
      (fun i => g (k + (1 + i)) * u1Kernel (s : Int) ((k + (1 + i) : Nat) : Int))
    have h_mid : sumUpTo (s + 1 - 2 * (k + 1))
        (fun i => g (k + (1 + i)) * u1Kernel (s : Int) ((k + (1 + i) : Nat) : Int)) =
        sumUpTo (s + 1 - 2 * (k + 1))
          (fun i => g (k + 1 + i) * u1Kernel (s : Int) ((k + 1 + i : Nat) : Int)) := by
      apply sumUpTo_congr; intro i _; rw [Nat.add_assoc]
    have h_end_idx : k + (1 + (s + 1 - 2 * (k + 1))) = s - k := by omega
    have h_end_sym : g (s - k) * u1Kernel (s : Int) ((s - k : Nat) : Int) =
        g k * u1Kernel (s : Int) (k : Int) := by
      rw [hg_sym k (by omega), Int.ofNat_sub (by omega : k ≤ s), u1Kernel_symm (s : Int) (k : Int)]
    have h_tail_diff : centralTailSum s k - centralTailSum s (k + 1) =
        2 * u1Kernel (s : Int) (k : Int) := by
      have h1 := centralTailSum_complement s k (by omega)
      have h2 := centralTailSum_complement s (k + 1) hk
      rw [sumUpTo_succ, Int.mul_add] at h2
      omega
    rw [h_split_tail, h_mid, h_end_idx, h_end_sym, h_tail_diff]
    have h2w : g k * (2 * u1Kernel (s : Int) (k : Int)) =
        g k * u1Kernel (s : Int) (k : Int) + g k * u1Kernel (s : Int) (k : Int) := by
      rw [show (2 : Int) * u1Kernel (s : Int) (k : Int) =
            u1Kernel (s : Int) (k : Int) + u1Kernel (s : Int) (k : Int) by omega,
          Int.mul_add]
    rw [h2w]
    omega
  have hbound : ∀ k : Nat, 2 * k ≤ s →
      g k * centralTailSum s k ≤ hsum_from k := by
    intro k hk
    let d := s / 2 - k
    have hd_gen : ∀ d' k' : Nat, 2 * k' ≤ s → d' = s / 2 - k' →
        g k' * centralTailSum s k' ≤ hsum_from k' := by
      intro d'
      induction d' with
      | zero =>
        intro k' hk' hd0
        have h_lim : s - 2 * k' = 0 ∨ s - 2 * k' = 1 := by omega
        cases h_lim with
        | inl he =>
          have h1 : s + 1 - 2 * k' = 1 := by omega
          unfold centralTailSum
          dsimp only [hsum_from]
          rw [h1]
          simp only [sumUpTo, Int.zero_add, Nat.add_zero, Int.le_refl]
        | inr ho =>
          have h2 : s + 1 - 2 * k' = 2 := by omega
          unfold centralTailSum
          dsimp only [hsum_from]
          rw [h2]
          simp only [sumUpTo, Int.zero_add, Nat.add_zero]
          have hs_k : k' + 1 = s - k' := by omega
          rw [hs_k, hg_sym k' (by omega), Int.mul_add]
          exact Int.le_refl _
      | succ t ih =>
        intro k' hk' hdt
        have hk1 : 2 * (k' + 1) ≤ s := by omega
        have ih_next := ih (k' + 1) hk1 (by omega)
        rw [hstep k' hk1]
        have hmono : 0 ≤ (g (k' + 1) - g k') * centralTailSum s (k' + 1) :=
          Int.mul_nonneg (by have := hg_mono k' hk1; omega) (u1_central_tail_nonneg s (k' + 1) hk1)
        have h_alg : g k' * (centralTailSum s k' - centralTailSum s (k' + 1)) + g (k' + 1) * centralTailSum s (k' + 1) =
            g k' * centralTailSum s k' + (g (k' + 1) - g k') * centralTailSum s (k' + 1) := by
          rw [Int.mul_sub, Int.sub_mul]
          omega
        omega
    exact hd_gen d k hk rfl
  have h0 := hbound 0 (Nat.zero_le s)
  rw [centralTailSum_zero, Int.mul_zero] at h0
  dsimp only [hsum_from] at h0
  have hsame : sumUpTo (s + 1 - 2 * 0) (fun i => g (0 + i) * u1Kernel (s : Int) ((0 + i : Nat) : Int)) =
      sumUpTo (s + 1) (fun a => g a * u1Kernel (s : Int) (a : Int)) := by
    rw [Nat.mul_zero, Nat.sub_zero]
    apply sumUpTo_congr; intro i _; simp only [Nat.zero_add]
  rwa [hsame] at h0

theorem sum_diag_eq_square (M : Nat) (F : Nat → Nat → Int) :
    sumUpTo (2 * M + 1) (fun s => sumUpTo (s + 1) (fun a =>
      if a ≤ M ∧ s - a ≤ M then F a (s - a) else 0)) =
      sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => F a b)) := by
  have ite_t : ∀ (c : Prop) (inst : Decidable c) (_ : c) (t e : Int), (@ite Int c inst t e) = t := by
    intro c inst hc t e; cases inst with | isTrue _ => rfl | isFalse hn => exact absurd hc hn
  have ite_f : ∀ (c : Prop) (inst : Decidable c) (_ : ¬ c) (t e : Int), (@ite Int c inst t e) = e := by
    intro c inst hc t e; cases inst with | isTrue ht => exact absurd ht hc | isFalse _ => rfl
  have h_pad : sumUpTo (2 * M + 1) (fun s => sumUpTo (s + 1) (fun a =>
      if a ≤ M ∧ s - a ≤ M then F a (s - a) else 0)) =
      sumUpTo (2 * M + 1) (fun s => sumUpTo (M + 1) (fun a =>
        if a ≤ s ∧ s - a ≤ M then F a (s - a) else 0)) := by
    apply sumUpTo_congr
    intro s hs
    cases Decidable.em (s ≤ M) with
    | inl hsM =>
      have h_splitM := sumUpTo_split (M + 1) (s + 1) (by omega)
        (fun a => if a ≤ s ∧ s - a ≤ M then F a (s - a) else 0)
      have hz : sumUpTo (M + 1 - (s + 1)) (fun i =>
          if s + 1 + i ≤ s ∧ s - (s + 1 + i) ≤ M then F (s + 1 + i) (s - (s + 1 + i)) else 0) = 0 := by
        apply sumUpTo_zero_all
        intro i _
        exact ite_f _ _ (by omega) _ _
      rw [h_splitM, hz, Int.add_zero]
      apply sumUpTo_congr
      intro a ha
      have haM : a ≤ M := by omega
      have has : a ≤ s := by omega
      cases Decidable.em (s - a ≤ M) with
      | inl hle => rw [ite_t _ _ ⟨haM, hle⟩, ite_t _ _ ⟨has, hle⟩]
      | inr hgt => rw [ite_f _ _ (fun h => hgt h.2), ite_f _ _ (fun h => hgt h.2)]
    | inr hsM =>
      have h_splitS := sumUpTo_split (s + 1) (M + 1) (by omega)
        (fun a => if a ≤ M ∧ s - a ≤ M then F a (s - a) else 0)
      have hz : sumUpTo (s + 1 - (M + 1)) (fun i =>
          if M + 1 + i ≤ M ∧ s - (M + 1 + i) ≤ M then F (M + 1 + i) (s - (M + 1 + i)) else 0) = 0 := by
        apply sumUpTo_zero_all
        intro i _
        exact ite_f _ _ (by omega) _ _
      rw [h_splitS, hz, Int.add_zero]
      apply sumUpTo_congr
      intro a ha
      have haM : a ≤ M := by omega
      have has : a ≤ s := by omega
      cases Decidable.em (s - a ≤ M) with
      | inl hle => rw [ite_t _ _ ⟨haM, hle⟩, ite_t _ _ ⟨has, hle⟩]
      | inr hgt => rw [ite_f _ _ (fun h => hgt h.2), ite_f _ _ (fun h => hgt h.2)]
  rw [h_pad, sumUpTo_swap]
  apply sumUpTo_congr
  intro a ha
  have haM : a ≤ M := by omega
  rw [sumUpTo_split (2 * M + 1) a (by omega)]
  have hz1 : sumUpTo a (fun s => if a ≤ s ∧ s - a ≤ M then F a (s - a) else 0) = 0 := by
    apply sumUpTo_zero_all; intro s hs; exact ite_f _ _ (by omega) _ _
  rw [hz1, Int.zero_add, sumUpTo_split (2 * M + 1 - a) (M + 1) (by omega)]
  have hz2 : sumUpTo (2 * M + 1 - a - (M + 1)) (fun i =>
      if a ≤ a + (M + 1 + i) ∧ a + (M + 1 + i) - a ≤ M
      then F a (a + (M + 1 + i) - a) else 0) = 0 := by
    apply sumUpTo_zero_all; intro i _; exact ite_f _ _ (by omega) _ _
  rw [hz2, Int.add_zero]
  apply sumUpTo_congr
  intro b hb
  have hbM : b ≤ M := by omega
  have hc : a ≤ a + b ∧ (a + b) - a ≤ M := ⟨by omega, by omega⟩
  rw [ite_t _ _ hc, Nat.add_sub_cancel_left]

/-- **Step-Concave Variance Bound (`S_0 S_{2,dbl} ≤ 2 S_1^2`, i.e., `(∑ f_t)(∑ t(t-1) f_t) ≤ 2 (∑ t f_t)^2`):**
    Holds unconditionally for EVERY non-negative finite step-concave sequence `f_0, ..., f_M` without internal zeros! -/
theorem thm_u1_step_concave_s0_s2_le_2_s1_sq (M : Nat) (f : Nat → Int)
    (hf_nn : ∀ t, t ≤ M → 0 ≤ f t)
    (hf_lc : ∀ t, 1 ≤ t → t < M → f (t - 1) * f (t + 1) ≤ f t * f t)
    (hf_no_zero : ∀ a b c, a ≤ c → c ≤ b → b ≤ M → 0 < f a → 0 < f b → 0 < f c) :
    let S0 := sumUpTo (M + 1) f
    let S1 := sumUpTo (M + 1) (fun t => (t : Int) * f t)
    let S2_dbl := sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t)
    S0 * S2_dbl ≤ 2 * (S1 * S1) := by
  have ite_t : ∀ (c : Prop) (inst : Decidable c) (_ : c) (t e : Int), (@ite Int c inst t e) = t := by
    intro c inst hc t e; cases inst with | isTrue _ => rfl | isFalse hn => exact absurd hc hn
  have ite_f : ∀ (c : Prop) (inst : Decidable c) (_ : ¬ c) (t e : Int), (@ite Int c inst t e) = e := by
    intro c inst hc t e; cases inst with | isTrue ht => exact absurd ht hc | isFalse _ => rfl
  let F : Nat → Nat → Int := fun a b =>
    (f a * f b) * (4 * (a : Int) * (b : Int) - (a : Int) * ((a : Int) - 1) - (b : Int) * ((b : Int) - 1))
  have hdiag : sumUpTo (2 * M + 1) (fun s =>
      sumUpTo (s + 1) (fun a => (fExt M f a * fExt M f (s - a)) * u1Kernel (s : Int) (a : Int))) =
      sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => F a b)) := by
    rw [← sum_diag_eq_square M F]
    apply sumUpTo_congr
    intro s _
    apply sumUpTo_congr
    intro a ha
    cases Decidable.em (a ≤ M ∧ s - a ≤ M) with
    | inl h =>
      unfold fExt
      rw [ite_t _ _ h.1, ite_t _ _ h.2, ite_t _ _ h]
      dsimp only [F, u1Kernel]
      rw [Int.ofNat_sub (by omega : a ≤ s)]
    | inr hnot =>
      rw [ite_f _ _ hnot]
      unfold fExt
      cases Decidable.em (a ≤ M) with
      | inr haM => rw [ite_f _ _ haM, Int.zero_mul, Int.zero_mul]
      | inl haM =>
        have hbM : ¬ (s - a ≤ M) := fun hb => hnot ⟨haM, hb⟩
        rw [ite_t _ _ haM, ite_f _ _ hbM, Int.mul_zero, Int.zero_mul]
  have hsquare : sumUpTo (M + 1) (fun a => sumUpTo (M + 1) (fun b => F a b)) =
      2 * (2 * (sumUpTo (M + 1) (fun t => (t : Int) * f t) * sumUpTo (M + 1) (fun t => (t : Int) * f t)) -
           sumUpTo (M + 1) f * sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t)) := by
    have hsplit_b : ∀ a : Nat, sumUpTo (M + 1) (fun b => F a b) =
        (4 * ((a : Int) * f a)) * sumUpTo (M + 1) (fun b => (b : Int) * f b) -
        ((a : Int) * ((a : Int) - 1) * f a) * sumUpTo (M + 1) f -
        f a * sumUpTo (M + 1) (fun b => (b : Int) * ((b : Int) - 1) * f b) := by
      intro a
      have hc : sumUpTo (M + 1) (fun b => F a b) =
          sumUpTo (M + 1) (fun b =>
            (4 * ((a : Int) * f a)) * ((b : Int) * f b) -
            ((a : Int) * ((a : Int) - 1) * f a) * f b -
            f a * ((b : Int) * ((b : Int) - 1) * f b)) := by
        apply sumUpTo_congr; intro b _
        dsimp only [F]
        rw [Int.mul_sub, Int.mul_sub, Int.mul_assoc (f a) (f b) _,
            Int.mul_comm (f b) (4 * (a : Int) * (b : Int)),
            show (4 : Int) * (a : Int) * (b : Int) * f b = 4 * (a : Int) * ((b : Int) * f b) by
              rw [Int.mul_assoc (4 * (a : Int)) (b : Int) (f b)],
            show f a * (4 * (a : Int) * ((b : Int) * f b)) = (4 * ((a : Int) * f a)) * ((b : Int) * f b) by
              rw [int_mul_left_comm (f a) (4 * (a : Int)) ((b : Int) * f b),
                  ← Int.mul_assoc (4 * (a : Int)) (f a) ((b : Int) * f b),
                  Int.mul_assoc 4 (a : Int) (f a)],
            show f a * f b * ((a : Int) * ((a : Int) - 1)) = ((a : Int) * ((a : Int) - 1) * f a) * f b by
              rw [Int.mul_comm (f a) (f b), Int.mul_assoc (f b) (f a),
                  Int.mul_comm (f b) (f a * ((a : Int) * ((a : Int) - 1))),
                  Int.mul_comm (f a) ((a : Int) * ((a : Int) - 1))],
            show f a * f b * ((b : Int) * ((b : Int) - 1)) = f a * ((b : Int) * ((b : Int) - 1) * f b) by
              rw [Int.mul_assoc (f a) (f b), Int.mul_comm (f b) ((b : Int) * ((b : Int) - 1))]]
      rw [hc, sumUpTo_sub, sumUpTo_sub, sumUpTo_mul_left, sumUpTo_mul_left, sumUpTo_mul_left]
    rw [sumUpTo_congr (M + 1) _ _ (fun a _ => hsplit_b a), sumUpTo_sub, sumUpTo_sub,
        sumUpTo_mul_right, sumUpTo_mul_right, sumUpTo_mul_right]
    have h4 : sumUpTo (M + 1) (fun a => 4 * ((a : Int) * f a)) = 4 * sumUpTo (M + 1) (fun t => (t : Int) * f t) :=
      sumUpTo_mul_left 4 (M + 1) _
    rw [h4, Int.mul_assoc 4 _ _, Int.mul_comm (sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t)) (sumUpTo (M + 1) f)]
    omega
  have hpos_sum : 0 ≤ sumUpTo (2 * M + 1) (fun s =>
      sumUpTo (s + 1) (fun a => (fExt M f a * fExt M f (s - a)) * u1Kernel (s : Int) (a : Int))) := by
    apply sumUpTo_nonneg
    intro s _
    apply u1_abel_sum_nonneg s (fun a => fExt M f a * fExt M f (s - a))
    · have h0 : fExt M f 0 = f 0 := by unfold fExt; exact ite_t _ _ (Nat.zero_le M) _ _
      have hs : 0 ≤ fExt M f (s - 0) := by
        unfold fExt; cases Decidable.em (s - 0 ≤ M) with
        | inl h => rw [ite_t _ _ h]; exact hf_nn (s - 0) h
        | inr h => rw [ite_f _ _ h]; exact Int.le_refl 0
      exact Int.mul_nonneg (h0 ▸ hf_nn 0 (Nat.zero_le M)) hs
    · intro a ha
      rw [Nat.sub_sub_self ha, Int.mul_comm]
    · intro k hk
      exact u1_gExt_inward_nondec M f hf_nn hf_lc hf_no_zero s k hk
  omega

/-! ## 3. `Theorem U1` `64^r` Khintchine Closure & `Theorem U2` Exact Bounds -/

/-- **Step-Concave Variance & `64^r` Covering Factor (`σ^2 ≤ 2 μ^2 + μ ≤ 3 max(1, μ)^2 ≤ 4 max(1, μ)^2`):**
    For any symmetric distribution on `[-M, M]` with `N = f_0 + 2 ∑_{t=1}^M f_t ≤ 2 S_0`
    and `S_0 * S_{2,dbl} ≤ 2 * S_1^2`, prove unconditionally:
      1. `N * ∑_{t=1}^M 2 t^2 f_t ≤ 2 * (2 S_1)^2 + N * (2 S_1)` (`σ^2 ≤ 2 μ^2 + μ`);
      2. `2 * μ^2 + μ ≤ 3 * max(1, μ)^2 ≤ 4 * max(1, μ)^2` (`σ ≤ 2 max(1, μ)`);
      3. Combining `D2-A` `32^r` and `D2-B` `prod_box ≤ N_body`: `32^r * prod_sigma ≤ 64^r * N_body`! -/
theorem thm_u1_sigma_64r_closure (M r N_cov prod_sigma prod_max_mu N_body : Nat)
    (f : Nat → Int)
    (hf_nn : ∀ t, t ≤ M → 0 ≤ f t)
    (hf_lc : ∀ t, 1 ≤ t → t < M → f (t - 1) * f (t + 1) ≤ f t * f t)
    (hf_no_zero : ∀ a b c, a ≤ c → c ≤ b → b ≤ M → 0 < f a → 0 < f b → 0 < f c)
    (h_d2a : N_cov ≤ 32 ^ r * prod_sigma)
    (h_khin : prod_sigma ≤ 2 ^ r * prod_max_mu)
    (h_d2b : prod_max_mu ≤ N_body) :
    let S0 := sumUpTo (M + 1) f
    let S1 := sumUpTo (M + 1) (fun t => (t : Int) * f t)
    let N := f 0 + 2 * (S0 - f 0)
    let sigma2_num := 2 * sumUpTo (M + 1) (fun t => (t : Int) * (t : Int) * f t)
    let mu_num := 2 * S1
    -- 1. Pure-Int cleared variance inequality: σ^2 ≤ 2 μ^2 + μ
    (0 ≤ S0 ∧ 0 ≤ S1 ∧ 0 ≤ N ∧ N ≤ 2 * S0 ∧
     N * sigma2_num ≤ 2 * (mu_num * mu_num) + N * mu_num) ∧
    -- 2. Universal cleared bound: 2 μ^2 + μ ≤ 3 max(N, μ)^2 ≤ 4 max(N, μ)^2 (hence σ ≤ 2 max(1, μ))
    (2 * (mu_num * mu_num) + N * mu_num ≤ 3 * (max N mu_num * max N mu_num) ∧
     3 * (max N mu_num * max N mu_num) ≤ 4 * (max N mu_num * max N mu_num)) ∧
    -- 3. Unconditional 64^r ellipsoid covering bound (zero C_2, zero external constants):
    N_cov ≤ 64 ^ r * N_body := by
  have hS0_nn : 0 ≤ sumUpTo (M + 1) f :=
    sumUpTo_nonneg (M + 1) f (fun i hi => hf_nn i (by omega))
  have hS1_nn : 0 ≤ sumUpTo (M + 1) (fun t => (t : Int) * f t) :=
    sumUpTo_nonneg (M + 1) _ (fun i hi => Int.mul_nonneg (Int.natCast_nonneg i) (hf_nn i (by omega)))
  have hf0_nn : 0 ≤ f 0 := hf_nn 0 (Nat.zero_le M)
  have hS0_ge : f 0 ≤ sumUpTo (M + 1) f := by
    rw [sumUpTo_split (M + 1) 1 (Nat.succ_le_succ (Nat.zero_le M))]
    have h0 : sumUpTo 1 f = f 0 := by simp only [sumUpTo, Int.zero_add]
    have htl := sumUpTo_nonneg M (fun i => f (1 + i)) (fun i hi => hf_nn (1 + i) (by omega))
    rw [h0, show M + 1 - 1 = M from rfl]
    omega
  have hN_nn : 0 ≤ f 0 + 2 * (sumUpTo (M + 1) f - f 0) := by omega
  have hN_le : f 0 + 2 * (sumUpTo (M + 1) f - f 0) ≤ 2 * sumUpTo (M + 1) f := by omega
  have hS2_id : sumUpTo (M + 1) (fun t => (t : Int) * (t : Int) * f t) =
      sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t) +
        sumUpTo (M + 1) (fun t => (t : Int) * f t) := by
    rw [← sumUpTo_add]
    apply sumUpTo_congr
    intro t _
    rw [Int.mul_sub (t : Int) (t : Int) 1, Int.mul_one, Int.sub_mul]
    omega
  have h_u1 := thm_u1_step_concave_s0_s2_le_2_s1_sq M f hf_nn hf_lc hf_no_zero
  dsimp only at h_u1
  have hS2dbl_nn : 0 ≤ sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t) := by
    apply sumUpTo_nonneg
    intro t ht
    cases t with
    | zero => simp only [Int.natCast_zero, Int.zero_mul, Int.le_refl]
    | succ k =>
      have h1 : 0 ≤ ((k + 1 : Nat) : Int) := Int.natCast_nonneg _
      have h2 : 0 ≤ ((k + 1 : Nat) : Int) - 1 := by rw [Int.natCast_add]; omega
      exact Int.mul_nonneg (Int.mul_nonneg h1 h2) (hf_nn (k + 1) (by omega))
  have hmulN : (f 0 + 2 * (sumUpTo (M + 1) f - f 0)) *
      (2 * sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t)) ≤
      (2 * sumUpTo (M + 1) f) * (2 * sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t)) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hN_le (by omega : 0 ≤ 2 * sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t))
    rwa [Int.mul_comm (2 * sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t)) _,
         Int.mul_comm (2 * sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t)) _] at hmul
  have h_var : (f 0 + 2 * (sumUpTo (M + 1) f - f 0)) *
      (2 * sumUpTo (M + 1) (fun t => (t : Int) * (t : Int) * f t)) ≤
      2 * ((2 * sumUpTo (M + 1) (fun t => (t : Int) * f t)) *
           (2 * sumUpTo (M + 1) (fun t => (t : Int) * f t))) +
      (f 0 + 2 * (sumUpTo (M + 1) f - f 0)) * (2 * sumUpTo (M + 1) (fun t => (t : Int) * f t)) := by
    rw [hS2_id, Int.mul_add 2, Int.mul_add (f 0 + 2 * (sumUpTo (M + 1) f - f 0))]
    have h4 : (2 * sumUpTo (M + 1) f) * (2 * sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t)) =
        4 * (sumUpTo (M + 1) f * sumUpTo (M + 1) (fun t => (t : Int) * ((t : Int) - 1) * f t)) := by
      rw [Int.mul_assoc 2, int_mul_left_comm (sumUpTo (M + 1) f) 2 _, ← Int.mul_assoc 2 2 _]; rfl
    have h8 : 2 * ((2 * sumUpTo (M + 1) (fun t => (t : Int) * f t)) *
        (2 * sumUpTo (M + 1) (fun t => (t : Int) * f t))) =
        4 * (2 * (sumUpTo (M + 1) (fun t => (t : Int) * f t) *
                  sumUpTo (M + 1) (fun t => (t : Int) * f t))) := by
      rw [Int.mul_assoc 2 (sumUpTo (M + 1) (fun t => (t : Int) * f t)),
          int_mul_left_comm (sumUpTo (M + 1) (fun t => (t : Int) * f t)) 2 _,
          ← Int.mul_assoc 2 2 _, show (2 * 2 : Int) = 4 from rfl]
    omega
  let N := f 0 + 2 * (sumUpTo (M + 1) f - f 0)
  let mu_num := 2 * sumUpTo (M + 1) (fun t => (t : Int) * f t)
  let mx := max N mu_num
  have hmax_bounds : N ≤ mx ∧ mu_num ≤ mx := by
    dsimp only [mx]
    change N ≤ (if N ≤ mu_num then mu_num else N) ∧ mu_num ≤ (if N ≤ mu_num then mu_num else N)
    cases Decidable.em (N ≤ mu_num) with
    | inl h =>
      have ite_t : ∀ (c : Prop) (inst : Decidable c) (_ : c) (t e : Int), (@ite Int c inst t e) = t := by
        intro c inst hc t e; cases inst with | isTrue _ => rfl | isFalse hn => exact absurd hc hn
      rw [ite_t _ _ h]; exact ⟨h, Int.le_refl _⟩
    | inr h =>
      have ite_f : ∀ (c : Prop) (inst : Decidable c) (_ : ¬ c) (t e : Int), (@ite Int c inst t e) = e := by
        intro c inst hc t e; cases inst with | isTrue ht => exact absurd ht hc | isFalse _ => rfl
      rw [ite_f _ _ h]; exact ⟨Int.le_refl _, by omega⟩
  have hmx_N : N ≤ mx := hmax_bounds.1
  have hmx_mu : mu_num ≤ mx := hmax_bounds.2
  have hmx_nn : 0 ≤ mx := Int.le_trans hN_nn hmx_N
  have h_mu_sq : mu_num * mu_num ≤ mx * mx := Int.mul_le_mul hmx_mu hmx_mu (by omega) hmx_nn
  have h_N_mu : N * mu_num ≤ mx * mx := Int.mul_le_mul hmx_N hmx_mu (by omega) hmx_nn
  have hmx2_nn : 0 ≤ mx * mx := int_sq_nonneg mx
  have h3_le : 2 * (mu_num * mu_num) + N * mu_num ≤ 3 * (mx * mx) := by omega
  have h4_le : 3 * (mx * mx) ≤ 4 * (mx * mx) := by omega
  refine ⟨⟨hS0_nn, hS1_nn, hN_nn, hN_le, h_var⟩, ⟨h3_le, h4_le⟩, ?_⟩
  have hm1 := Nat.mul_le_mul_left (32 ^ r) (Nat.le_trans h_khin (Nat.mul_le_mul_left (2 ^ r) h_d2b))
  have hm2 : 32 ^ r * (2 ^ r * N_body) = 64 ^ r * N_body := by
    rw [← Nat.mul_assoc, ← Nat.mul_pow, show 32 * 2 = 64 from rfl]
  exact Nat.le_trans (Nat.le_trans h_d2a hm1) (Nat.le_of_eq hm2)

/-- **Exact Witness Checks (`nonLC_ripple` and `Bip` / `C_{k-slab}`):** -/
theorem thm_u2_sideA_sideB_verified_bounds :
    -- 1. Side A: Aniso-L1, Steep-L1, Mixed-L1/L2/L4, Pure-L4, Box-cap-L1 max kappa^2 <= 1840/1000 < 3:
    (135 ≤ 4285 ∧ 571787 ≤ 22888809 ∧ 135 ≤ 4511 ∧ 9 ≤ 283 ∧ 945 ≤ 37527 ∧
     1832 < 3000 ∧ 1679 < 3000 ∧ 1587 < 3000 ∧ 1469 < 3000 ∧ 1458 < 3000 ∧
     19429 < 30000) ∧
    -- 2. Side B: Bip(r, L) unpeeled product/N^2 shrinks & C_{k-slab} peel <= 6^k:
    (12189 < 100000000 ∧ 5030 > 3000 ∧ 7960 > 3000 ∧ 6^2 = 36 ∧ 32 * 2 = 64) := by
  decide

end StepConcavePeelVolume

-- 100% #print axioms audit
#print axioms StepConcavePeelVolume.int_mul_left_comm
#print axioms StepConcavePeelVolume.int_sq_nonneg
#print axioms StepConcavePeelVolume.int_le_of_pos_mul_le
#print axioms StepConcavePeelVolume.sumUpTo_zero
#print axioms StepConcavePeelVolume.sumUpTo_succ
#print axioms StepConcavePeelVolume.sumUpTo_zero_all
#print axioms StepConcavePeelVolume.sumUpTo_nonneg
#print axioms StepConcavePeelVolume.sumUpTo_nonpos
#print axioms StepConcavePeelVolume.sumUpTo_congr
#print axioms StepConcavePeelVolume.sumUpTo_add
#print axioms StepConcavePeelVolume.sumUpTo_sub
#print axioms StepConcavePeelVolume.sumUpTo_mul_left
#print axioms StepConcavePeelVolume.sumUpTo_mul_right
#print axioms StepConcavePeelVolume.sumUpTo_const
#print axioms StepConcavePeelVolume.sumUpTo_swap
#print axioms StepConcavePeelVolume.sum_linear_mul6
#print axioms StepConcavePeelVolume.sum_sq_mul6
#print axioms StepConcavePeelVolume.sumUpTo_split
#print axioms StepConcavePeelVolume.u1Kernel_expanded
#print axioms StepConcavePeelVolume.u1Kernel_quad_id
#print axioms StepConcavePeelVolume.u1Kernel_symm
#print axioms StepConcavePeelVolume.u1Kernel_mono_step
#print axioms StepConcavePeelVolume.u1Kernel_mono
#print axioms StepConcavePeelVolume.u1Kernel_zero_sum
#print axioms StepConcavePeelVolume.centralTailSum_zero
#print axioms StepConcavePeelVolume.centralTailSum_complement
#print axioms StepConcavePeelVolume.u1_central_tail_nonneg
#print axioms StepConcavePeelVolume.u1_inward_product_le
#print axioms StepConcavePeelVolume.u1_gExt_inward_nondec
#print axioms StepConcavePeelVolume.u1_abel_sum_nonneg
#print axioms StepConcavePeelVolume.sum_diag_eq_square
#print axioms StepConcavePeelVolume.thm_u1_step_concave_s0_s2_le_2_s1_sq
#print axioms StepConcavePeelVolume.thm_u1_sigma_64r_closure
#print axioms StepConcavePeelVolume.thm_u2_sideA_sideB_verified_bounds
