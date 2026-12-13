/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  DiscreteProb/Khintchine.lean
  Pillar 2: Universal Exact Even-Moment Khintchine / Sub-Gaussian Rademacher Concentration
  and Khintchine L1-L2 Lower Bound (constant 1/sqrt(3)) over choice-free Q.
  Pure combinatorial binomial proof for ALL n : Nat, ALL k : Nat, ALL a : Fin n → Q.
-/
import DiscreteProb.Concentration

namespace DiscreteProb
open Q ProbSpace

/-! ### Pure Nat Combinatorics: Factorial, Odd Double Factorial, Binomial Coefficients -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

/-- Odd double factorial: oddDoubleFact k = (2k - 1)!!, with oddDoubleFact 0 = 1. -/
def oddDoubleFact : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddDoubleFact k

theorem oddDoubleFact_pos (k : Nat) : 0 < oddDoubleFact k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ j ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem oddDoubleFact_succ (k : Nat) :
    oddDoubleFact (k + 1) = (2 * k + 1) * oddDoubleFact k := rfl

theorem fact_two_mul (k : Nat) : fact (2 * k) = 2 ^ k * fact k * oddDoubleFact k := by
  induction k with
  | zero => rfl
  | succ j ih =>
      have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by
        rw [Nat.mul_add, Nat.mul_one]
      have h2j2 : 2 * j + 1 + 1 = 2 * (j + 1) := h2.symm
      rw [h2, fact_succ, fact_succ, ih, fact_succ, oddDoubleFact_succ, Nat.pow_succ, h2j2]
      calc
        2 * (j + 1) * ((2 * j + 1) * (2 ^ j * fact j * oddDoubleFact j))
            = (2 * 2 ^ j) * ((j + 1) * fact j) * ((2 * j + 1) * oddDoubleFact j) := by
                simp only [Nat.mul_assoc]
                rw [Nat.mul_left_comm (j + 1) (2 * j + 1),
                    Nat.mul_left_comm (j + 1) (2 ^ j),
                    Nat.mul_left_comm (2 * j + 1) (2 ^ j),
                    Nat.mul_left_comm (2 * j + 1) (j + 1),
                    Nat.mul_left_comm (2 * j + 1) (fact j)]
        _ = 2 ^ j * 2 * ((j + 1) * fact j) * ((2 * j + 1) * oddDoubleFact j) := by
                rw [Nat.mul_comm 2 (2 ^ j)]

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => exact absurd h (Nat.lt_irrefl 0)
      | succ j => rfl
  | succ m ih =>
      cases k with
      | zero => exact absurd h (Nat.not_lt_zero _)
      | succ j =>
          unfold choose
          have hj : m < j := Nat.lt_of_succ_lt_succ h
          have hj1 : m < j + 1 := Nat.lt_trans hj (Nat.lt_succ_self j)
          rw [ih hj, ih hj1]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
      unfold choose
      rw [ih, choose_eq_zero_of_lt (Nat.lt_succ_self m)]

theorem choose_mul_fact (n k : Nat) (hk : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rfl
  | succ m ih =>
      cases k with
      | zero =>
          rw [choose_zero, Nat.sub_zero]
          simp [fact]
      | succ j =>
          have hjm : j ≤ m := Nat.le_of_succ_le_succ hk
          rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
          · rw [choose_self, Nat.sub_self]
            simp [fact]
          · rw [choose_succ_succ]
            have hsub1 : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
            have hsub2 : m - j = (m - (j + 1)) + 1 := by
              have h1 : j + 1 ≤ m := hlt
              have h2 : (m - (j + 1)) + (j + 1) = m := Nat.sub_add_cancel h1
              have h3 : (m - (j + 1) + 1) + j = m := by
                rw [Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc]
                exact h2
              exact (Nat.sub_eq_of_eq_add h3.symm)
            rw [hsub1, Nat.add_mul, Nat.add_mul]
            have t1 : choose m j * fact (j + 1) * fact (m - j) = fact m * (j + 1) := by
              calc
                choose m j * fact (j + 1) * fact (m - j)
                    = choose m j * ((j + 1) * fact j) * fact (m - j) := rfl
                _ = (choose m j * fact j * fact (m - j)) * (j + 1) := by
                      rw [Nat.mul_comm (j + 1) (fact j), ← Nat.mul_assoc,
                          Nat.mul_right_comm _ (j + 1)]
                _ = fact m * (j + 1) := by rw [ih j hjm]
            have t2 : choose m (j + 1) * fact (j + 1) * fact (m - j) = fact m * (m - j) := by
              have hfact_sub : fact (m - j) = (m - j) * fact (m - (j + 1)) := by
                conv => lhs; rw [hsub2]
                rw [fact_succ, ← hsub2]
              calc
                choose m (j + 1) * fact (j + 1) * fact (m - j)
                    = choose m (j + 1) * fact (j + 1) * ((m - j) * fact (m - (j + 1))) := by
                        rw [hfact_sub]
                _ = (choose m (j + 1) * fact (j + 1) * fact (m - (j + 1))) * (m - j) := by
                        rw [Nat.mul_comm (m - j) (fact (m - (j + 1))), ← Nat.mul_assoc]
                _ = fact m * (m - j) := by rw [ih (j + 1) hlt]
            rw [t1, t2, ← Nat.mul_add]
            have hsum : (j + 1) + (m - j) = m + 1 := by
              rw [Nat.add_comm j 1, Nat.add_assoc, Nat.add_sub_of_le hjm, Nat.add_comm]
            rw [hsum, Nat.mul_comm]
            rfl

/-- Exact Khintchine combinatorial identity:
    choose (2k) (2r) * (2r - 1)!! * (2(k-r) - 1)!! = choose k r * (2k - 1)!!. -/
theorem khintchine_coeff_eq (k r : Nat) (hr : r ≤ k) :
    choose (2 * k) (2 * r) * oddDoubleFact r * oddDoubleFact (k - r) =
      choose k r * oddDoubleFact k := by
  have h2r : 2 * r ≤ 2 * k := Nat.mul_le_mul_left 2 hr
  have hsub : 2 * k - 2 * r = 2 * (k - r) := (Nat.mul_sub_left_distrib 2 k r).symm
  have hpow : 2 ^ r * 2 ^ (k - r) = 2 ^ k := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hr]
  have hmain : choose (2 * k) (2 * r) * fact (2 * r) * fact (2 * (k - r)) = fact (2 * k) := by
    rw [← hsub]
    exact choose_mul_fact (2 * k) (2 * r) h2r
  rw [fact_two_mul r, fact_two_mul (k - r), fact_two_mul k] at hmain
  rw [← choose_mul_fact k r hr] at hmain
  -- Both sides share common positive factor C = 2^k * fact r * fact (k - r)
  let C := 2 ^ k * fact r * fact (k - r)
  have hC_pos : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (fact_pos r)) (fact_pos (k - r))
  have hL : choose (2 * k) (2 * r) * (2 ^ r * fact r * oddDoubleFact r) *
      (2 ^ (k - r) * fact (k - r) * oddDoubleFact (k - r)) =
      C * (choose (2 * k) (2 * r) * oddDoubleFact r * oddDoubleFact (k - r)) := by
    dsimp [C]
    rw [← hpow]
    simp only [Nat.mul_assoc]
    -- Reorder factors cleanly on both sides
    have hswap : ∀ a b c d e f g : Nat,
        a * (b * (c * (d * (e * (f * g))))) = b * (e * (c * (f * (a * (d * g))))) := by
      intro a b c d e f g
      rw [Nat.mul_left_comm a b, Nat.mul_left_comm a c, Nat.mul_left_comm a d,
          Nat.mul_left_comm a e, Nat.mul_left_comm a f]
      congr 1
      rw [Nat.mul_left_comm c d, Nat.mul_left_comm c e, Nat.mul_left_comm d e]
      congr 1
      rw [Nat.mul_left_comm d c, Nat.mul_left_comm d f, Nat.mul_left_comm d a]
    exact hswap _ _ _ _ _ _ _
  have hR : 2 ^ k * (choose k r * fact r * fact (k - r)) * oddDoubleFact k =
      C * (choose k r * oddDoubleFact k) := by
    dsimp [C]
    simp only [Nat.mul_assoc]
    congr 1
    rw [Nat.mul_left_comm (choose k r) (fact r), Nat.mul_left_comm (choose k r) (fact (k - r))]
  rw [hL, hR] at hmain
  exact Nat.eq_of_mul_eq_mul_left hC_pos hmain

/-- Core Khintchine combinatorial inequality for all r ≤ k:
    choose (2k) (2r) * (2(k-r) - 1)!! ≤ (2k - 1)!! * choose k r. -/
theorem khintchine_coeff_le (k r : Nat) (hr : r ≤ k) :
    choose (2 * k) (2 * r) * oddDoubleFact (k - r) ≤ oddDoubleFact k * choose k r := by
  have heq := khintchine_coeff_eq k r hr
  have h1 : 1 ≤ oddDoubleFact r := oddDoubleFact_pos r
  calc
    choose (2 * k) (2 * r) * oddDoubleFact (k - r)
        = choose (2 * k) (2 * r) * 1 * oddDoubleFact (k - r) := by rw [Nat.mul_one]
    _ ≤ choose (2 * k) (2 * r) * oddDoubleFact r * oddDoubleFact (k - r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    _ = choose k r * oddDoubleFact k := heq
    _ = oddDoubleFact k * choose k r := Nat.mul_comm _ _

/-! ### Binomial Expansion and Even-Term Averaging over Q -/

theorem binomial_expansion (x y : Q) (n : Nat) :
    (x + y) ^ n =
      finSum (fun j : Fin (n + 1) => ofNat (choose n j.val) * x ^ (n - j.val) * y ^ j.val) := by
  induction n with
  | zero =>
      rw [pow_zero, finSum_succ, finSum_zero_len, add_zero]
      change (1 : Q) = ofNat 1 * x ^ 0 * y ^ 0
      rw [ofNat_one, pow_zero, pow_zero, one_mul, one_mul]
  | succ m ih =>
      rw [pow_succ, ih, left_distrib]
      -- Expand (sum) * x + (sum) * y
      rw [← finSum_mul_right _ x, ← finSum_mul_right _ y]
      -- Split LHS target into j = 0, middle j = i + 1 (i < m), and j = m + 1
      let F : Fin (m + 2) → Q :=
        fun j => ofNat (choose (m + 1) j.val) * x ^ (m + 1 - j.val) * y ^ j.val
      -- Express sum1 (mul x) = F 0 + middle1, and sum2 (mul y) = middle2 + F (last)
      have hS1 : finSum (fun j : Fin (m + 1) => ofNat (choose m j.val) * x ^ (m - j.val) * y ^ j.val * x) =
          F 0 + finSum (fun i : Fin m => ofNat (choose m (i.val + 1)) * x ^ (m - i.val) * y ^ (i.val + 1)) := by
        rw [finSum_succ]
        congr 1
        · dsimp [F]
          change ofNat (choose m 0) * x ^ (m - 0) * y ^ 0 * x =
                 ofNat (choose (m + 1) 0) * x ^ (m + 1 - 0) * y ^ 0
          rw [choose_zero, choose_zero, Nat.sub_zero, Nat.sub_zero, pow_zero, mul_one, mul_one,
              pow_succ, mul_assoc]
        · apply finSum_congr; intro i
          have hpow : x ^ (m - (i.val + 1)) * x = x ^ (m - i.val) := by
            have hle : i.val + 1 ≤ m := i.isLt
            have hstep : (m - (i.val + 1)) + 1 = m - i.val := by
              have h1 : (m - (i.val + 1)) + (i.val + 1) = m := Nat.sub_add_cancel hle
              have h2 : (m - (i.val + 1) + 1) + i.val = m := by
                rw [Nat.add_assoc, Nat.add_comm 1 i.val, ← Nat.add_assoc]
                exact h1
              exact (Nat.sub_eq_of_eq_add h2.symm).symm
            rw [← pow_succ, hstep]
          change ofNat (choose m (i.val + 1)) * x ^ (m - (i.val + 1)) * y ^ (i.val + 1) * x =
                 ofNat (choose m (i.val + 1)) * x ^ (m - i.val) * y ^ (i.val + 1)
          rw [mul_assoc (ofNat (choose m (i.val + 1)) * x ^ (m - (i.val + 1))) (y ^ (i.val + 1)) x,
              mul_comm (y ^ (i.val + 1)) x,
              ← mul_assoc (ofNat (choose m (i.val + 1)) * x ^ (m - (i.val + 1))) x (y ^ (i.val + 1)),
              mul_assoc (ofNat (choose m (i.val + 1))), hpow]
      have hS2 : finSum (fun j : Fin (m + 1) => ofNat (choose m j.val) * x ^ (m - j.val) * y ^ j.val * y) =
          finSum (fun i : Fin m => ofNat (choose m i.val) * x ^ (m - i.val) * y ^ (i.val + 1)) +
          F (Fin.last (m + 1)) := by
        rw [finSum_snoc]
        congr 1
        · apply finSum_congr; intro i
          change ofNat (choose m i.val) * x ^ (m - i.val) * y ^ i.val * y =
                 ofNat (choose m i.val) * x ^ (m - i.val) * y ^ (i.val + 1)
          rw [mul_assoc, ← pow_succ]
        · dsimp [F]
          change ofNat (choose m m) * x ^ (m - m) * y ^ m * y =
                 ofNat (choose (m + 1) (m + 1)) * x ^ (m + 1 - (m + 1)) * y ^ (m + 1)
          rw [choose_self, choose_self, Nat.sub_self, Nat.sub_self, pow_zero, mul_one,
              mul_assoc, ← pow_succ]
      have hTarget : finSum F =
          F 0 + finSum (fun i : Fin m => F i.succ.castSucc) + F (Fin.last (m + 1)) := by
        rw [finSum_snoc F, finSum_succ]
        rfl
      rw [hS1, hS2, hTarget]
      rw [add_assoc (F 0), ← add_assoc (finSum (fun i : Fin m => _)), ← add_assoc (F 0)]
      congr 1
      congr 1
      rw [← finSum_add]
      apply finSum_congr; intro i
      dsimp [F]
      have hsub : m + 1 - (i.val + 1) = m - i.val := Nat.succ_sub_succ m i.val
      change ofNat (choose m (i.val + 1)) * x ^ (m - i.val) * y ^ (i.val + 1) +
             ofNat (choose m i.val) * x ^ (m - i.val) * y ^ (i.val + 1) =
             ofNat (choose (m + 1) (i.val + 1)) * x ^ (m + 1 - (i.val + 1)) * y ^ (i.val + 1)
      rw [hsub, choose_succ_succ, ofNat_add, right_distrib, right_distrib, add_comm]

theorem neg_pow_even (y : Q) (r : Nat) : (-y) ^ (2 * r) = y ^ (2 * r) := by
  rw [pow_mul, pow_mul, sq_neg]

theorem neg_pow_odd (y : Q) (r : Nat) : (-y) ^ (2 * r + 1) = -(y ^ (2 * r + 1)) := by
  rw [pow_succ, pow_succ, neg_pow_even, mul_neg]

/-- Summing a function on Fin (2*k + 1) whose odd-index values vanish equals the sum over even indices. -/
theorem finSum_even_collapse {k : Nat} (g : Fin (2 * k + 1) → Q)
    (hodd : ∀ j : Fin (2 * k + 1), j.val % 2 = 1 → g j = 0) :
    finSum g = finSum (fun r : Fin (k + 1) =>
      g ⟨2 * r.val, Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ r.isLt))⟩) := by
  induction k with
  | zero =>
      rw [finSum_succ, finSum_zero_len, finSum_succ, finSum_zero_len]
      rfl
  | succ m ih =>
      have h2m : 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 := by
        rw [Nat.mul_add, Nat.mul_one]
      have hlt_odd : 2 * m + 1 < 2 * (m + 1) + 1 := by
        rw [h2m]
        exact Nat.lt_succ_of_lt (Nat.lt_succ_self (2 * m + 1))
      have hsplit : finSum g =
          finSum (fun j : Fin (2 * m + 1) => g ⟨j.val, Nat.lt_trans j.isLt hlt_odd⟩) +
          g ⟨2 * m + 1, hlt_odd⟩ +
          g ⟨2 * (m + 1), Nat.lt_succ_self _⟩ := by
        rw [← finSum_cast h2m.symm g]
        rw [finSum_snoc, finSum_snoc]
        rfl
      rw [hsplit]
      have hodd_last : g ⟨2 * m + 1, hlt_odd⟩ = 0 := by
        apply hodd
        rw [Nat.add_mod, Nat.mul_mod_right]
      rw [hodd_last, add_zero]
      rw [ih _ (fun j hj => hodd ⟨j.val, Nat.lt_trans j.isLt hlt_odd⟩ hj)]
      rw [finSum_snoc (fun r : Fin (m + 2) => g ⟨2 * r.val, Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ r.isLt))⟩)]
      rfl

/-- Exact even-term averaging identity over Q:
    ((x + y)^(2k) + (x - y)^(2k)) / 2 = ∑_{r=0}^k C(2k, 2r) x^{2(k-r)} y^{2r}. -/
theorem binomial_even_avg (x y : Q) (k : Nat) :
    ((x + y) ^ (2 * k) + (x - y) ^ (2 * k)) / 2 =
      finSum (fun r : Fin (k + 1) =>
        ofNat (choose (2 * k) (2 * r.val)) * x ^ (2 * (k - r.val)) * y ^ (2 * r.val)) := by
  rw [sub_eq_add_neg, binomial_expansion x y (2 * k), binomial_expansion x (-y) (2 * k),
      ← finSum_add, ← finSum_div_right]
  have hterm : ∀ j : Fin (2 * k + 1),
      (ofNat (choose (2 * k) j.val) * x ^ (2 * k - j.val) * y ^ j.val +
       ofNat (choose (2 * k) j.val) * x ^ (2 * k - j.val) * (-y) ^ j.val) / 2 =
      ofNat (choose (2 * k) j.val) * x ^ (2 * k - j.val) * ((y ^ j.val + (-y) ^ j.val) / 2) := by
    intro j
    rw [← left_distrib, mul_div_assoc]
  rw [finSum_congr hterm]
  rw [finSum_even_collapse _ (fun j hj => by
    have hj_eq : j.val = 2 * (j.val / 2) + 1 := by
      have hdiv := Nat.div_add_mod j.val 2
      rw [hj] at hdiv
      exact hdiv.symm
    rw [hj_eq, neg_pow_odd, add_neg_cancel, zero_div, mul_zero])]
  apply finSum_congr; intro r
  have hsub : 2 * k - 2 * r.val = 2 * (k - r.val) := (Nat.mul_sub_left_distrib 2 k r.val).symm
  rw [hsub, neg_pow_even]
  have h2 : (y ^ (2 * r.val) + y ^ (2 * r.val)) / 2 = y ^ (2 * r.val) := by
    have hadd : y ^ (2 * r.val) + y ^ (2 * r.val) = 2 * y ^ (2 * r.val) := by
      rw [two_eq_one_add_one, right_distrib, one_mul]
    rw [hadd, mul_div_cancel_left₀ _ two_ne_zero]
  rw [h2]

/-! ### Rademacher Sums, Expectation, and Uniform Hypercube ProbSpace -/

/-- Prepending a head element to a Fin n → α function (Init-only Fin.cons). -/
def finCons {n : Nat} {α : Type} (x : α) (f : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases x f

/-- Rademacher sign: true ↦ +1, false ↦ -1. -/
def radSign (b : Bool) : Q := if b then 1 else -1

/-- Weighted Rademacher sum S(ε) = ∑_{i=0}^{n-1} ε_i a_i. -/
def rademacherSum {n : Nat} (a : Fin n → Q) (eps : Fin n → Bool) : Q :=
  finSum (fun i => radSign (eps i) * a i)

/-- Recursive uniform expectation over {-1, +1}^n. -/
def rademacherE : {n : Nat} → ((Fin n → Bool) → Q) → Q
  | 0, f => f Fin.elim0
  | _ + 1, f =>
      (rademacherE (fun eps => f (finCons true eps)) +
       rademacherE (fun eps => f (finCons false eps))) / 2

theorem rademacherE_zero (f : (Fin 0 → Bool) → Q) : rademacherE f = f Fin.elim0 := rfl

theorem rademacherE_succ {n : Nat} (f : (Fin (n + 1) → Bool) → Q) :
    rademacherE f =
      (rademacherE (fun eps => f (finCons true eps)) +
       rademacherE (fun eps => f (finCons false eps))) / 2 := rfl

theorem rademacherE_congr {n : Nat} {f g : (Fin n → Bool) → Q} (h : ∀ eps, f eps = g eps) :
    rademacherE f = rademacherE g := by
  induction n with
  | zero => exact h Fin.elim0
  | succ m ih =>
      rw [rademacherE_succ, rademacherE_succ]
      rw [ih (fun eps => h (finCons true eps)), ih (fun eps => h (finCons false eps))]

theorem rademacherE_const {n : Nat} (c : Q) : rademacherE (n := n) (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [rademacherE_succ, ih]
      have hadd : c + c = 2 * c := by rw [two_eq_one_add_one, right_distrib, one_mul]
      rw [hadd, mul_div_cancel_left₀ c two_ne_zero]

theorem rademacherE_add {n : Nat} (f g : (Fin n → Bool) → Q) :
    rademacherE (fun eps => f eps + g eps) = rademacherE f + rademacherE g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [rademacherE_succ, rademacherE_succ, rademacherE_succ, ih, ih, add_div, add_div, add_div]
      rw [add_assoc, ← add_assoc (rademacherE (fun eps => g (finCons true eps)) / 2),
          add_comm (rademacherE (fun eps => g (finCons true eps)) / 2),
          add_assoc, ← add_assoc]
      rw [← add_div, ← add_div]

theorem rademacherE_mul_left {n : Nat} (c : Q) (f : (Fin n → Bool) → Q) :
    rademacherE (fun eps => c * f eps) = c * rademacherE f := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [rademacherE_succ, rademacherE_succ, ih, ih, ← left_distrib, mul_div_assoc]

theorem rademacherE_mul_right {n : Nat} (f : (Fin n → Bool) → Q) (c : Q) :
    rademacherE (fun eps => f eps * c) = rademacherE f * c := by
  rw [mul_comm, ← rademacherE_mul_left]
  apply rademacherE_congr; intro eps; exact mul_comm _ _

theorem rademacherE_finSum {n m : Nat} (F : Fin m → (Fin n → Bool) → Q) :
    rademacherE (fun eps => finSum (fun r => F r eps)) =
      finSum (fun r => rademacherE (F r)) := by
  induction m with
  | zero =>
      simp only [finSum_zero_len]
      exact rademacherE_const 0
  | succ k ih =>
      simp only [finSum_succ]
      rw [rademacherE_add, ih (fun r => F r.succ)]

theorem rademacherE_sub {n : Nat} (f g : (Fin n → Bool) → Q) :
    rademacherE (fun eps => f eps - g eps) = rademacherE f - rademacherE g := by
  have hneg : ∀ h : (Fin n → Bool) → Q, rademacherE (fun eps => -h eps) = -rademacherE h := by
    intro h
    have : (fun eps => -h eps) = (fun eps => (-1 : Q) * h eps) := by
      funext eps; rw [neg_mul, one_mul]
    rw [this, rademacherE_mul_left, neg_mul, one_mul]
  simp only [sub_eq_add_neg, rademacherE_add, hneg]

/-! ### Explicit Hypercube ProbSpace (2^n) Equivalence -/

/-- Uniform probability space on the boolean hypercube Fin (2^n). -/
def uniformHypercube (n : Nat) : ProbSpace (2 ^ n) where
  w := fun _ => (1 : Q) / ofNat (2 ^ n)
  w_nonneg := fun _ => div_nonneg zero_le_one (ofNat_nonneg _)
  w_sum := by
    rw [finSum_const, mul_div_assoc, mul_one, div_self (ne_of_gt (ofNat_pos (Nat.pow_pos (by decide))))]

/-- Binary decoding bijection Fin (2^n) → (Fin n → Bool). -/
def decodeBits : (n : Nat) → Fin (2 ^ n) → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, idx =>
      if h : idx.val < 2 ^ n then
        finCons false (decodeBits n ⟨idx.val, h⟩)
      else
        finCons true (decodeBits n ⟨idx.val - 2 ^ n, by
          have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
          have hlt : idx.val < 2 ^ n + 2 ^ n := hpow ▸ idx.isLt
          have hge : 2 ^ n ≤ idx.val := Nat.not_lt.mp h
          exact Nat.sub_lt_right_of_lt_add hge hlt⟩)

theorem decodeBits_succ (n : Nat) (idx : Fin (2 ^ (n + 1))) :
    decodeBits (n + 1) idx =
      if h : idx.val < 2 ^ n then
        finCons false (decodeBits n ⟨idx.val, h⟩)
      else
        finCons true (decodeBits n ⟨idx.val - 2 ^ n, by
          have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
          have hlt : idx.val < 2 ^ n + 2 ^ n := hpow ▸ idx.isLt
          have hge : 2 ^ n ≤ idx.val := Nat.not_lt.mp h
          exact Nat.sub_lt_right_of_lt_add hge hlt⟩) := rfl

/-- Exact identification: expectation on uniformHypercube n equals recursive rademacherE. -/
theorem E_uniformHypercube_eq_rademacherE (n : Nat) (f : (Fin n → Bool) → Q) :
    E (uniformHypercube n) (fun idx => f (decodeBits n idx)) = rademacherE f := by
  induction n with
  | zero =>
      unfold E rademacherE
      rw [finSum_succ, finSum_zero_len, add_zero]
      change ((1 : Q) / ofNat (2 ^ 0)) * f (decodeBits 0 0) = f Fin.elim0
      have h1 : (1 : Q) / ofNat (2 ^ 0) = 1 := by
        change (1 : Q) / 1 = 1; exact div_one 1
      rw [h1, one_mul]
      rfl
  | succ m ih =>
      unfold E uniformHypercube
      have hpow : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      rw [← finSum_cast hpow]
      rw [finSum_add_split]
      have hdiv : (1 : Q) / ofNat (2 ^ (m + 1)) = ((1 : Q) / ofNat (2 ^ m)) / 2 := by
        rw [div_div]
        have hmul : ofNat (2 ^ (m + 1)) = ofNat (2 ^ m) * 2 := by
          rw [Nat.pow_succ, ofNat_mul]; rfl
        rw [hmul]
      have hlo : finSum (fun i : Fin (2 ^ m) =>
          (1 : Q) / ofNat (2 ^ (m + 1)) * f (decodeBits (m + 1) (Fin.cast hpow (Fin.castAdd (2 ^ m) i)))) =
          rademacherE (fun eps => f (finCons false eps)) / 2 := by
        have hstep : finSum (fun i : Fin (2 ^ m) =>
            (1 : Q) / ofNat (2 ^ (m + 1)) * f (decodeBits (m + 1) (Fin.cast hpow (Fin.castAdd (2 ^ m) i)))) =
            finSum (fun i : Fin (2 ^ m) =>
              ((1 : Q) / ofNat (2 ^ m) * f (finCons false (decodeBits m i))) / 2) := by
          apply finSum_congr; intro i
          have hdec : decodeBits (m + 1) (Fin.cast hpow (Fin.castAdd (2 ^ m) i)) =
              finCons false (decodeBits m i) := by
            rw [decodeBits_succ]
            simp [i.isLt]
          rw [hdec, hdiv, div_mul_eq_mul_div]
        rw [hstep, finSum_div_right]
        congr 1
        exact ih (fun eps => f (finCons false eps))
      have hhi : finSum (fun j : Fin (2 ^ m) =>
          (1 : Q) / ofNat (2 ^ (m + 1)) * f (decodeBits (m + 1) (Fin.cast hpow (Fin.natAdd (2 ^ m) j)))) =
          rademacherE (fun eps => f (finCons true eps)) / 2 := by
        have hstep : finSum (fun j : Fin (2 ^ m) =>
            (1 : Q) / ofNat (2 ^ (m + 1)) * f (decodeBits (m + 1) (Fin.cast hpow (Fin.natAdd (2 ^ m) j)))) =
            finSum (fun j : Fin (2 ^ m) =>
              ((1 : Q) / ofNat (2 ^ m) * f (finCons true (decodeBits m j))) / 2) := by
          apply finSum_congr; intro j
          have hdec : decodeBits (m + 1) (Fin.cast hpow (Fin.natAdd (2 ^ m) j)) =
              finCons true (decodeBits m j) := by
            rw [decodeBits_succ]
            have hnot : ¬ (2 ^ m + j.val < 2 ^ m) := Nat.not_lt.mpr (Nat.le_add_right _ _)
            simp only [Fin.val_cast, Fin.val_natAdd, hnot, dite_false]
            congr 1
            congr 1
            apply Fin.ext
            exact Nat.add_sub_cancel_left (2 ^ m) j.val
          rw [hdec, hdiv, div_mul_eq_mul_div]
        rw [hstep, finSum_div_right]
        congr 1
        exact ih (fun eps => f (finCons true eps))
      rw [hlo, hhi, ← add_div, add_comm]
      rfl

/-! ### PILLAR 2 MAIN THEOREMS: Universal Exact Even-Moment Khintchine Bounds -/

/-- Helper: peeling the first coordinate from rademacherSum. -/
theorem rademacherSum_cons {n : Nat} (a : Fin (n + 1) → Q) (b : Bool) (eps : Fin n → Bool) :
    rademacherSum a (finCons b eps) = radSign b * a 0 + rademacherSum (fun i => a i.succ) eps := by
  unfold rademacherSum
  rw [finSum_succ]
  rfl

theorem rademacherE_div_right {n : Nat} (f : (Fin n → Bool) → Q) (c : Q) :
    rademacherE (fun eps => f eps / c) = rademacherE f / c := by
  simp only [div_eq_mul_inv, rademacherE_mul_right]

/-- THEOREM 2a (Universal Exact Even-Moment Khintchine / Sub-Gaussian Bound):
    For ALL n : Nat, ALL k : Nat, and ALL rational vectors a : Fin n → Q,
    E_{ε ∈ {±1}^n}[ (∑_i ε_i a_i)^(2k) ] ≤ (2k - 1)!! * (∑_i a_i^2)^k. -/
theorem khintchine_even_moment_all_nk (n : Nat) :
    ∀ (k : Nat) (a : Fin n → Q),
      rademacherE (fun eps => (rademacherSum a eps) ^ (2 * k)) ≤
        ofNat (oddDoubleFact k) * (finSum (fun i => (a i) ^ 2)) ^ k := by
  induction n with
  | zero =>
      intro k a
      rw [rademacherE_zero]
      change (finSum (fun i : Fin 0 => radSign (Fin.elim0 i) * a i)) ^ (2 * k) ≤
             ofNat (oddDoubleFact k) * (finSum (fun i : Fin 0 => (a i) ^ 2)) ^ k
      rw [finSum_zero_len, finSum_zero_len]
      cases k with
      | zero =>
          change (0 : Q) ^ 0 ≤ ofNat 1 * (0 : Q) ^ 0
          rw [pow_zero, ofNat_one, one_mul]
          exact le_refl 1
      | succ j =>
          rw [zero_pow (by intro h; exact absurd h (Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.succ_pos j)))),
              zero_pow (Nat.succ_ne_zero j), mul_zero]
          exact le_refl 0
  | succ m ih =>
      intro k a
      let a' : Fin m → Q := fun i => a i.succ
      let x : Q := a 0
      let A : Q := finSum (fun i => (a' i) ^ 2)
      have hA_nn : 0 ≤ A := finSum_nonneg (fun i => sq_nonneg _)
      -- Expand rademacherE on the first sign ε_0 ∈ {+1, -1}
      have hstep :
          rademacherE (fun eps => (rademacherSum a eps) ^ (2 * k)) =
          rademacherE (fun eps =>
            ((rademacherSum a' eps + x) ^ (2 * k) + (rademacherSum a' eps - x) ^ (2 * k)) / 2) := by
        rw [rademacherE_succ, ← rademacherE_add, ← rademacherE_div_right]
        apply rademacherE_congr; intro eps
        rw [rademacherSum_cons a true eps, rademacherSum_cons a false eps]
        change ((1 * x + rademacherSum a' eps) ^ (2 * k) +
                ((-1) * x + rademacherSum a' eps) ^ (2 * k)) / 2 =
               ((rademacherSum a' eps + x) ^ (2 * k) +
                (rademacherSum a' eps - x) ^ (2 * k)) / 2
        rw [one_mul, neg_mul, one_mul, add_comm x, add_comm (-x), ← sub_eq_add_neg]
      -- Apply exact even-term binomial averaging identity
      have havg :
          rademacherE (fun eps => (rademacherSum a eps) ^ (2 * k)) =
          finSum (fun r : Fin (k + 1) =>
            ofNat (choose (2 * k) (2 * r.val)) *
              rademacherE (fun eps => (rademacherSum a' eps) ^ (2 * (k - r.val))) *
              x ^ (2 * r.val)) := by
        rw [hstep]
        rw [rademacherE_congr (fun eps => binomial_even_avg (rademacherSum a' eps) x k)]
        rw [rademacherE_finSum]
        apply finSum_congr; intro r
        rw [rademacherE_mul_right, rademacherE_mul_left]
      -- Expand RHS: (2k-1)!! * (x^2 + A)^k = (2k-1)!! * (A + x^2)^k
      have hRHS :
          ofNat (oddDoubleFact k) * (finSum (fun i => (a i) ^ 2)) ^ k =
          finSum (fun r : Fin (k + 1) =>
            ofNat (oddDoubleFact k * choose k r.val) * A ^ (k - r.val) * x ^ (2 * r.val)) := by
        have hsum : finSum (fun i => (a i) ^ 2) = A + x ^ 2 := by
          rw [finSum_succ, add_comm]
        rw [hsum, binomial_expansion A (x ^ 2) k, ← finSum_mul_left]
        apply finSum_congr; intro r
        rw [ofNat_mul, ← pow_mul x 2 r.val, ← mul_assoc, ← mul_assoc]
      rw [havg, hRHS]
      apply finSum_le_finSum; intro r
      have hr : r.val ≤ k := Nat.le_of_lt_succ r.isLt
      have hih := ih (k - r.val) a'
      have hterm1 :
          ofNat (choose (2 * k) (2 * r.val)) *
            rademacherE (fun eps => (rademacherSum a' eps) ^ (2 * (k - r.val))) *
            x ^ (2 * r.val) ≤
          ofNat (choose (2 * k) (2 * r.val)) *
            (ofNat (oddDoubleFact (k - r.val)) * A ^ (k - r.val)) *
            x ^ (2 * r.val) := by
        apply mul_le_mul_of_nonneg_right _ (even_pow_nonneg x r.val)
        exact mul_le_mul_of_nonneg_left hih (ofNat_nonneg _)
      refine le_trans hterm1 ?_
      rw [← mul_assoc (ofNat (choose (2 * k) (2 * r.val))), ← ofNat_mul]
      apply mul_le_mul_of_nonneg_right _ (even_pow_nonneg x r.val)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hA_nn (k - r.val))
      exact ofNat_le_ofNat.mpr (khintchine_coeff_le k r.val hr)

/-- Exact 2nd moment identity: E[(∑ ε_i a_i)^2] = ∑ a_i^2. -/
theorem rademacher_second_moment (n : Nat) (a : Fin n → Q) :
    rademacherE (fun eps => (rademacherSum a eps) ^ 2) = finSum (fun i => (a i) ^ 2) := by
  induction n with
  | zero =>
      rw [rademacherE_zero]
      change (finSum (fun i : Fin 0 => radSign (Fin.elim0 i) * a i)) ^ 2 = finSum (fun i : Fin 0 => (a i) ^ 2)
      rw [finSum_zero_len, finSum_zero_len, zero_pow (n := 2) (by decide)]
  | succ m ih =>
      let a' : Fin m → Q := fun i => a i.succ
      let x : Q := a 0
      rw [rademacherE_succ]
      have h1 : ∀ eps, (rademacherSum a (finCons true eps)) ^ 2 =
          (rademacherSum a' eps) ^ 2 + 2 * rademacherSum a' eps * x + x ^ 2 := by
        intro eps
        rw [rademacherSum_cons a true eps]
        change (1 * x + rademacherSum a' eps) ^ 2 = _
        rw [one_mul, add_comm x, add_sq]
      have h2 : ∀ eps, (rademacherSum a (finCons false eps)) ^ 2 =
          (rademacherSum a' eps) ^ 2 - 2 * rademacherSum a' eps * x + x ^ 2 := by
        intro eps
        rw [rademacherSum_cons a false eps]
        change ((-1) * x + rademacherSum a' eps) ^ 2 = _
        rw [neg_mul, one_mul, add_comm (-x), ← sub_eq_add_neg, sub_sq]
      rw [rademacherE_congr h1, rademacherE_congr h2,
          ← rademacherE_add, ← rademacherE_div_right]
      have hcombine : ∀ eps,
          ((rademacherSum a' eps) ^ 2 + 2 * rademacherSum a' eps * x + x ^ 2 +
           ((rademacherSum a' eps) ^ 2 - 2 * rademacherSum a' eps * x + x ^ 2)) / 2 =
          (rademacherSum a' eps) ^ 2 + x ^ 2 := by
        intro eps
        let s := (rademacherSum a' eps) ^ 2
        let u := 2 * rademacherSum a' eps * x
        let v := x ^ 2
        change (s + u + v + (s - u + v)) / 2 = s + v
        have hsum : s + u + v + (s - u + v) = 2 * (s + v) := by
          rw [sub_eq_add_neg, two_eq_one_add_one, right_distrib, one_mul]
          have hcancel : s + u + (s + -u) = s + s := by
            rw [add_assoc s u, ← add_assoc u s, add_comm u s, add_assoc s u,
                add_neg_cancel, add_zero]
          calc
            s + u + v + (s + -u + v)
                = (s + u + (s + -u)) + (v + v) := by
                    rw [add_assoc (s + u) v, add_comm v (s + -u + v), ← add_assoc,
                        ← add_assoc (s + u) (s + -u) v, add_assoc (s + u + (s + -u)) v v]
            _ = (s + s) + (v + v) := by rw [hcancel]
            _ = (s + v) + (s + v) := by
                    rw [add_assoc s s, ← add_assoc s v v, add_comm s v, add_assoc v s v,
                        ← add_assoc s v (s + v)]
                    rw [add_comm v s]
        rw [hsum, mul_div_cancel_left₀ _ two_ne_zero]
      rw [rademacherE_congr hcombine, rademacherE_add, rademacherE_const, ih a', finSum_succ, add_comm]

/-- THEOREM 2b (Universal Sub-Gaussian Rademacher 2k-th Moment Tail Bound):
    For ALL n, ALL k ≥ 1, ALL a : Fin n → Q, and ALL t > 0,
    Pr_{ε ∈ {±1}^n}[ |∑_i ε_i a_i| ≥ t ] ≤ (2k - 1)!! * ( (∑_i a_i^2) / t^2 )^k. -/
theorem rademacher_subgaussian_tail_all_nk (n : Nat) {k : Nat} (hk : 0 < k)
    (a : Fin n → Q) {t : Q} (ht : 0 < t) :
    prob (uniformHypercube n) (fun idx => t ≤ Q.abs (rademacherSum a (decodeBits n idx))) ≤
      ofNat (oddDoubleFact k) * (finSum (fun i => (a i) ^ 2) / t ^ 2) ^ k := by
  have heq_event :
      prob (uniformHypercube n) (fun idx => t ≤ Q.abs (rademacherSum a (decodeBits n idx))) =
      prob (uniformHypercube n) (fun idx => t ^ (2 * k) ≤ (rademacherSum a (decodeBits n idx)) ^ (2 * k)) := by
    unfold prob
    apply finSum_congr; intro idx
    have hiff := le_abs_iff_even_pow (le_of_lt ht) (x := rademacherSum a (decodeBits n idx)) hk
    by_cases h : t ≤ Q.abs (rademacherSum a (decodeBits n idx))
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  rw [heq_event]
  have hmarkov := markov_ineq (uniformHypercube n)
    (fun idx => (rademacherSum a (decodeBits n idx)) ^ (2 * k))
    (fun idx => even_pow_nonneg _ k)
    (pow_pos ht (2 * k))
  refine le_trans hmarkov ?_
  rw [E_uniformHypercube_eq_rademacherE n (fun eps => (rademacherSum a eps) ^ (2 * k))]
  have hkh := khintchine_even_moment_all_nk n k a
  have hdiv := div_le_div_of_nonneg_right hkh (le_of_lt (pow_pos ht (2 * k)))
  refine le_trans hdiv ?_
  rw [← mul_div_assoc, pow_mul t 2 k, ← div_pow]
  exact le_refl _

/-- THEOREM 2c (Exact Khintchine L1-L2 Lower Bound via Littlewood's L4 Trick):
    For ALL n : Nat and ALL a : Fin n → Q,
    (1 / 3) * E[S^2] ≤ E[|S|]^2, equivalently ∑ a_i^2 ≤ 3 * E[|∑ ε_i a_i|]^2. -/
theorem khintchine_l1_l2_sqrt_third (n : Nat) (a : Fin n → Q) :
    ((1 : Q) / 3) * rademacherE (fun eps => (rademacherSum a eps) ^ 2) ≤
      (rademacherE (fun eps => Q.abs (rademacherSum a eps))) ^ 2 := by
  let P := uniformHypercube n
  let S : Fin (2 ^ n) → Q := fun idx => rademacherSum a (decodeBits n idx)
  have hL4 := holder_l1_l2_l4 P S
  have hE1 : E P (fun idx => Q.abs (S idx)) = rademacherE (fun eps => Q.abs (rademacherSum a eps)) :=
    E_uniformHypercube_eq_rademacherE n (fun eps => Q.abs (rademacherSum a eps))
  have hE2 : E P (fun idx => (S idx) ^ 2) = rademacherE (fun eps => (rademacherSum a eps) ^ 2) :=
    E_uniformHypercube_eq_rademacherE n (fun eps => (rademacherSum a eps) ^ 2)
  have hE4 : E P (fun idx => (S idx) ^ 4) = rademacherE (fun eps => (rademacherSum a eps) ^ 4) :=
    E_uniformHypercube_eq_rademacherE n (fun eps => (rademacherSum a eps) ^ 4)
  rw [hE1, hE2, hE4] at hL4
  -- From khintchine_even_moment_all_nk at k = 2: E[S^4] ≤ 3 * (∑ a_i^2)^2 = 3 * E[S^2]^2
  have hkh4 : rademacherE (fun eps => (rademacherSum a eps) ^ 4) ≤
      3 * (rademacherE (fun eps => (rademacherSum a eps) ^ 2)) ^ 2 := by
    have h := khintchine_even_moment_all_nk n 2 a
    rw [← rademacher_second_moment n a] at h
    exact h
  let e1 := rademacherE (fun eps => Q.abs (rademacherSum a eps))
  let e2 := rademacherE (fun eps => (rademacherSum a eps) ^ 2)
  have he2_nn : 0 ≤ e2 := by
    dsimp [e2]
    rw [rademacher_second_moment]
    exact finSum_nonneg (fun i => sq_nonneg _)
  have h3_pos : (0 : Q) < 3 := ofNat_pos (by decide)
  change ((1 : Q) / 3) * e2 ≤ e1 ^ 2
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h3_pos, mul_comm (e1 ^ 2) 3]
  rcases eq_or_lt_of_le he2_nn with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (le_of_lt h3_pos) (sq_nonneg _)
  · have hcube : e2 ^ 3 ≤ 3 * e1 ^ 2 * e2 ^ 2 := by
      refine le_trans hL4 ?_
      have hmul := mul_le_mul_of_nonneg_left hkh4 (sq_nonneg e1)
      have hrw : e1 ^ 2 * (3 * e2 ^ 2) = 3 * e1 ^ 2 * e2 ^ 2 := by
        rw [← mul_assoc, mul_comm (e1 ^ 2) 3]
      rwa [hrw] at hmul
    have hmul' : e2 * e2 ^ 2 ≤ (3 * e1 ^ 2) * e2 ^ 2 := by
      have h3 : e2 * e2 ^ 2 = e2 ^ 3 := by
        rw [mul_comm]; rfl
      rwa [h3]
    exact le_of_mul_le_mul_right hmul' (pow_pos hpos 2)

end DiscreteProb
