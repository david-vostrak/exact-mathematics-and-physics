-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import AllLayerDiamond.Rat

/-!
# Exact Integer Bernstein Positivity Engine & 35-Box Certification

This module provides a choice-free, zero-float (`Init`-only) 1D/2D/3D integer
polynomial and unnormalized Bernstein basis certification engine, and certifies:
1. Monotonicity and baseline bounds `(P0)` and `(P1)` for the cubic `A(x)`.
2. All 33 dyadic rational Bernstein boxes covering Regions I (4 boxes),
   II (27 boxes), and III (2 boxes, after exact divisibility `F_III = (1-x')*G_III`),
   yielding the unified master inductive inequality (`master_inductive_ineq`).
3. The outer dual symmetric cubic `P(α, γ) ≥ 0` on all of `[0, 1]² ∩ ℚ²` via
   exact affine-in-`(α+γ)` reduction to `P(α*γ, 1)` and exact square completion
   with negative discriminant `Δ < 0`, PLUS Bernstein certification of the 2 boxes
   for `P(t, t)` on `[0, 1]` (all 35 boxes from `cert_alllayer_diamond_exact.json`).
-/

namespace AllLayerDiamond

/-! ## Helper: Exact Integer Sums and Binomial Theorem over `Q` -/

/-- Exact integer sum over a list. -/
def sumInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  xs.foldr (fun x acc => f x + acc) 0

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt ([] : List α) f = 0 := rfl

theorem sumInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := rfl

theorem ofInt_sumInt {α : Type} (xs : List α) (f : α → Int) :
    Q.ofInt (sumInt xs f) ≈ sumQ xs (fun x => Q.ofInt (f x)) := by
  induction xs with
  | nil => exact Q.eq_refl 0
  | cons x xs ih =>
    simp only [sumInt_cons, sumQ_cons]
    exact Q.eq_trans (Q.ofInt_add _ _) (Q.add_congr (Q.eq_refl _) ih)

theorem sumQ_range_succ (n : Nat) (f : Nat → Q) :
    sumQ (List.range (n + 1)) f ≈ sumQ (List.range n) f + f n := by
  rw [List.range_succ]
  exact Q.eq_trans (sumQ_append (List.range n) [n] f)
    (Q.add_congr (Q.eq_refl _) (Q.add_zero (f n)))

theorem sumQ_range_succ_left (n : Nat) (f : Nat → Q) :
    sumQ (List.range (n + 1)) f ≈ f 0 + sumQ (List.range n) (fun i => f (i + 1)) := by
  induction n with
  | zero =>
    simp only [List.range_succ, List.range_zero, List.nil_append, sumQ_cons, sumQ_nil]
    exact Q.eq_refl _
  | succ n ih =>
    have h1 := sumQ_range_succ (n + 1) f
    have h2 := Q.add_congr ih (Q.eq_refl (f (n + 1)))
    have h3 := Q.add_assoc (f 0) (sumQ (List.range n) (fun i => f (i + 1))) (f (n + 1))
    have h4 := Q.add_congr (Q.eq_refl (f 0)) (Q.eq_symm (sumQ_range_succ n (fun i => f (i + 1))))
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans h3 h4))

theorem Q_pow_add (a : Q) (m n : Nat) : a ^ (m + n) ≈ (a ^ m) * (a ^ n) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add]
    exact Q.eq_symm (Q.one_mul _)
  | succ m ih =>
    have h1 : (m + 1) + n = (m + n) + 1 := by omega
    rw [h1]
    show a * (a ^ (m + n)) ≈ (a * (a ^ m)) * (a ^ n)
    exact Q.eq_trans (Q.mul_congr (Q.eq_refl a) ih) (Q.eq_symm (Q.mul_assoc a (a ^ m) (a ^ n)))

theorem Q_mul_pow (a b : Q) (k : Nat) : (a * b) ^ k ≈ (a ^ k) * (b ^ k) := by
  induction k with
  | zero => exact Q.eq_symm (Q.mul_one 1)
  | succ k ih =>
    show (a * b) * ((a * b) ^ k) ≈ (a * a ^ k) * (b * b ^ k)
    have h1 := Q.mul_congr (Q.eq_refl (a * b)) ih
    have h2 : (a * b) * (a ^ k * b ^ k) ≈ (a * a ^ k) * (b * b ^ k) := by
      have s1 := Q.mul_assoc a b (a ^ k * b ^ k)
      have s2 := Q.mul_congr (Q.eq_refl a) (Q.eq_symm (Q.mul_assoc b (a ^ k) (b ^ k)))
      have s3 := Q.mul_congr (Q.eq_refl a) (Q.mul_congr (Q.mul_comm b (a ^ k)) (Q.eq_refl (b ^ k)))
      have s4 := Q.mul_congr (Q.eq_refl a) (Q.mul_assoc (a ^ k) b (b ^ k))
      have s5 := Q.eq_symm (Q.mul_assoc a (a ^ k) (b * b ^ k))
      exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (Q.eq_trans s4 s5)))
    exact Q.eq_trans h1 h2

/-- Binomial theorem over `Q`: `(x + y)^m ≈ ∑_{r=0}^m choose m r * x^r * y^(m - r)`. -/
theorem binomial_Q (x y : Q) (m : Nat) :
    (x + y) ^ m ≈
    sumQ (List.range (m + 1)) (fun r => Q.ofNat (choose m r) * (x ^ r * y ^ (m - r))) := by
  induction m with
  | zero =>
    simp only [List.range_succ, List.range_zero, List.nil_append, sumQ_cons, sumQ_nil, choose_zero, Nat.sub_zero]
    show (1 : Q) ≈ 1 * (1 * 1) + 0
    exact Q.eq_symm (Q.eq_trans (Q.add_zero _) (Q.eq_trans (Q.one_mul _) (Q.one_mul _)))
  | succ m ih =>
    have hstep : (x + y) ^ (m + 1) ≈
        x * sumQ (List.range (m + 1)) (fun r => Q.ofNat (choose m r) * (x ^ r * y ^ (m - r))) +
        y * sumQ (List.range (m + 1)) (fun r => Q.ofNat (choose m r) * (x ^ r * y ^ (m - r))) := by
      show (x + y) * (x + y) ^ m ≈ _
      exact Q.eq_trans (Q.mul_congr (Q.eq_refl (x + y)) ih) (Q.add_mul x y _)
    -- Term A: x * ∑_{r=0}^m choose m r * x^r * y^(m-r) = ∑_{r=0}^m choose m r * x^(r+1) * y^(m-r)
    have hA : x * sumQ (List.range (m + 1)) (fun r => Q.ofNat (choose m r) * (x ^ r * y ^ (m - r))) ≈
        sumQ (List.range (m + 1)) (fun r => Q.ofNat (choose m r) * (x ^ (r + 1) * y ^ (m - r))) := by
      refine Q.eq_trans (Q.eq_symm (sumQ_mul_left _ x _)) (sumQ_congr (fun r _ => ?_))
      have s1 := Q.eq_symm (Q.mul_assoc x (Q.ofNat (choose m r)) (x ^ r * y ^ (m - r)))
      have s2 := Q.mul_congr (Q.mul_comm x (Q.ofNat (choose m r))) (Q.eq_refl (x ^ r * y ^ (m - r)))
      have s3 := Q.mul_assoc (Q.ofNat (choose m r)) x (x ^ r * y ^ (m - r))
      have s4 := Q.mul_congr (Q.eq_refl (Q.ofNat (choose m r))) (Q.eq_symm (Q.mul_assoc x (x ^ r) (y ^ (m - r))))
      exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 s4))
    -- Term B: y * ∑_{r=0}^m choose m r * x^r * y^(m-r) = ∑_{r=0}^m choose m r * x^r * y^(m+1-r)
    have hB : y * sumQ (List.range (m + 1)) (fun r => Q.ofNat (choose m r) * (x ^ r * y ^ (m - r))) ≈
        sumQ (List.range (m + 1)) (fun r => Q.ofNat (choose m r) * (x ^ r * y ^ (m + 1 - r))) := by
      refine Q.eq_trans (Q.eq_symm (sumQ_mul_left _ y _)) (sumQ_congr (fun r hr => ?_))
      have hrm : r ≤ m := by
        have := List.mem_range.mp hr; omega
      have hsub : m + 1 - r = (m - r) + 1 := by omega
      rw [hsub]
      have s1 := Q.eq_symm (Q.mul_assoc y (Q.ofNat (choose m r)) (x ^ r * y ^ (m - r)))
      have s2 := Q.mul_congr (Q.mul_comm y (Q.ofNat (choose m r))) (Q.eq_refl (x ^ r * y ^ (m - r)))
      have s3 := Q.mul_assoc (Q.ofNat (choose m r)) y (x ^ r * y ^ (m - r))
      have s4 := Q.mul_congr (Q.eq_refl (Q.ofNat (choose m r))) (Q.eq_symm (Q.mul_assoc y (x ^ r) (y ^ (m - r))))
      have s5 := Q.mul_congr (Q.eq_refl (Q.ofNat (choose m r))) (Q.mul_congr (Q.mul_comm y (x ^ r)) (Q.eq_refl (y ^ (m - r))))
      have s6 := Q.mul_congr (Q.eq_refl (Q.ofNat (choose m r))) (Q.mul_assoc (x ^ r) y (y ^ (m - r)))
      exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (Q.eq_trans s4 (Q.eq_trans s5 s6))))
    -- Split A at top (r = m) and B at bottom (r = 0), and combine middle indices.
    have hA_split := sumQ_range_succ m (fun r => Q.ofNat (choose m r) * (x ^ (r + 1) * y ^ (m - r)))
    have hB_split := sumQ_range_succ_left m (fun r => Q.ofNat (choose m r) * (x ^ r * y ^ (m + 1 - r)))
    -- Split RHS at bottom (r = 0) and top (r = m + 1):
    have hR1 := sumQ_range_succ_left (m + 1) (fun r => Q.ofNat (choose (m + 1) r) * (x ^ r * y ^ (m + 1 - r)))
    have hR2 := sumQ_range_succ m (fun i => Q.ofNat (choose (m + 1) (i + 1)) * (x ^ (i + 1) * y ^ (m + 1 - (i + 1))))
    -- Middle sum matches Pascal's identity:
    have hmid : sumQ (List.range m) (fun r => Q.ofNat (choose m r) * (x ^ (r + 1) * y ^ (m - r))) +
                sumQ (List.range m) (fun r => Q.ofNat (choose m (r + 1)) * (x ^ (r + 1) * y ^ (m + 1 - (r + 1)))) ≈
                sumQ (List.range m) (fun i => Q.ofNat (choose (m + 1) (i + 1)) * (x ^ (i + 1) * y ^ (m + 1 - (i + 1)))) := by
      refine Q.eq_trans (Q.eq_symm (sumQ_add _ _ _)) (sumQ_congr (fun i _ => ?_))
      have hsub : m + 1 - (i + 1) = m - i := by omega
      rw [hsub]
      simp only [choose]
      exact Q.eq_trans (Q.eq_symm (Q.add_mul _ _ _)) (Q.mul_congr (Q.eq_symm (Q.ofNat_add _ _)) (Q.eq_refl _))
    -- Endpoint r = 0 matches:
    have h0_eq : Q.ofNat (choose m 0) * (x ^ 0 * y ^ (m + 1 - 0)) ≈
                 Q.ofNat (choose (m + 1) 0) * (x ^ 0 * y ^ (m + 1 - 0)) := by
      rw [choose_zero, choose_zero]; exact Q.eq_refl _
    -- Endpoint r = m + 1 matches:
    have hm_eq : Q.ofNat (choose m m) * (x ^ (m + 1) * y ^ (m - m)) ≈
                 Q.ofNat (choose (m + 1) (m + 1)) * (x ^ (m + 1) * y ^ (m + 1 - (m + 1))) := by
      rw [choose_self, choose_self, Nat.sub_self, Nat.sub_self]; exact Q.eq_refl _
    -- Combine: (A_mid + A_top) + (B_bot + B_mid) = B_bot + ((A_mid + B_mid) + A_top)
    have hrearr : ∀ a1 a2 b1 b2 : Q, (a1 + a2) + (b1 + b2) ≈ b1 + ((a1 + b2) + a2) := by
      intro a1 a2 b1 b2
      have s1 := Q.add_assoc a1 a2 (b1 + b2)
      have s2 := Q.add_congr (Q.eq_refl a1) (Q.eq_symm (Q.add_assoc a2 b1 b2))
      have s3 := Q.add_congr (Q.eq_refl a1) (Q.add_congr (Q.add_comm a2 b1) (Q.eq_refl b2))
      have s4 := Q.add_congr (Q.eq_refl a1) (Q.add_assoc b1 a2 b2)
      have s5 := Q.add_congr (Q.eq_refl a1) (Q.add_congr (Q.eq_refl b1) (Q.add_comm a2 b2))
      have s6 := Q.eq_symm (Q.add_assoc a1 b1 (b2 + a2))
      have s7 := Q.add_congr (Q.add_comm a1 b1) (Q.eq_refl (b2 + a2))
      have s8 := Q.add_assoc b1 a1 (b2 + a2)
      have s9 := Q.add_congr (Q.eq_refl b1) (Q.eq_symm (Q.add_assoc a1 b2 a2))
      exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (Q.eq_trans s4
        (Q.eq_trans s5 (Q.eq_trans s6 (Q.eq_trans s7 (Q.eq_trans s8 s9)))))))
    have hAB := Q.add_congr (Q.eq_trans hA hA_split) (Q.eq_trans hB hB_split)
    have hcomb := Q.eq_trans hAB (hrearr _ _ _ _)
    have hRHS_all := Q.eq_trans hR1 (Q.add_congr (Q.eq_refl _) hR2)
    exact Q.eq_trans hstep (Q.eq_trans hcomb (Q.eq_trans
      (Q.add_congr h0_eq (Q.add_congr hmid hm_eq)) (Q.eq_symm hRHS_all)))

/-- Identity `u^i ≈ ∑_{I=i}^d choose (d - i) (I - i) * u^I * (1 - u)^(d - I)`. -/
theorem pow_eq_bern_sum (u : Q) {d i : Nat} (hi : i ≤ d) :
    u ^ i ≈
    sumQ (List.range (d + 1)) (fun I =>
      if i ≤ I then Q.ofNat (choose (d - i) (I - i)) * (u ^ I * (1 - u) ^ (d - I)) else 0) := by
  have h1 : u + (1 - u) ≈ 1 := Q.eq_trans (Q.add_comm u (1 - u)) (Q.sub_add_cancel 1 u)
  have hpow1 : (u + (1 - u)) ^ (d - i) ≈ 1 := by
    have hp := Q.pow_congr h1 (d - i)
    have hone : ∀ k : Nat, (1 : Q) ^ k ≈ 1 := by
      intro k; induction k with
      | zero => exact Q.eq_refl 1
      | succ k ih => exact Q.eq_trans (Q.one_mul _) ih
    exact Q.eq_trans hp (hone (d - i))
  have hmul : u ^ i ≈ u ^ i * (u + (1 - u)) ^ (d - i) :=
    Q.eq_symm (Q.eq_trans (Q.mul_congr (Q.eq_refl (u ^ i)) hpow1) (Q.mul_one (u ^ i)))
  have hbin := binomial_Q u (1 - u) (d - i)
  have hdist : u ^ i * (u + (1 - u)) ^ (d - i) ≈
      sumQ (List.range (d - i + 1)) (fun r =>
        Q.ofNat (choose (d - i) r) * (u ^ (i + r) * (1 - u) ^ (d - (i + r)))) := by
    refine Q.eq_trans (Q.mul_congr (Q.eq_refl (u ^ i)) hbin)
      (Q.eq_trans (Q.eq_symm (sumQ_mul_left _ (u ^ i) _)) (sumQ_congr (fun r _ => ?_)))
    have hsub : d - i - r = d - (i + r) := by omega
    rw [hsub]
    have s1 := Q.eq_symm (Q.mul_assoc (u ^ i) (Q.ofNat (choose (d - i) r)) (u ^ r * (1 - u) ^ (d - (i + r))))
    have s2 := Q.mul_congr (Q.mul_comm (u ^ i) (Q.ofNat (choose (d - i) r))) (Q.eq_refl (u ^ r * (1 - u) ^ (d - (i + r))))
    have s3 := Q.mul_assoc (Q.ofNat (choose (d - i) r)) (u ^ i) (u ^ r * (1 - u) ^ (d - (i + r)))
    have s4 := Q.mul_congr (Q.eq_refl (Q.ofNat (choose (d - i) r))) (Q.eq_symm (Q.mul_assoc (u ^ i) (u ^ r) ((1 - u) ^ (d - (i + r)))))
    have s5 := Q.mul_congr (Q.eq_refl (Q.ofNat (choose (d - i) r))) (Q.mul_congr (Q.eq_symm (Q_pow_add u i r)) (Q.eq_refl ((1 - u) ^ (d - (i + r)))))
    exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (Q.eq_trans s4 s5)))
  -- Relate range (d + 1) split at i to range (d - i + 1) shifted by i
  have hsplit : ∀ (m : Nat) (f : Nat → Q),
      sumQ (List.range (i + m)) (fun I => if i ≤ I then f I else 0) ≈
      sumQ (List.range m) (fun r => f (i + r)) := by
    intro m f
    induction m with
    | zero =>
      simp only [Nat.add_zero, List.range_zero, sumQ_nil]
      have hz : ∀ k, sumQ (List.range k) (fun I => if i ≤ I then f I else 0) ≈ 0 → True := fun _ _ => trivial
      have hall0 : ∀ I, I ∈ List.range i → (if i ≤ I then f I else 0) ≈ 0 := by
        intro I hI
        have hlt := List.mem_range.mp hI
        have hnot : ¬(i ≤ I) := by omega
        simp only [hnot, ↓reduceIte]; exact Q.eq_refl 0
      exact Q.eq_trans (sumQ_congr hall0) (sumQ_zero _)
    | succ m ihm =>
      have h1 : i + (m + 1) = (i + m) + 1 := by omega
      rw [h1]
      have hs1 := sumQ_range_succ (i + m) (fun I => if i ≤ I then f I else 0)
      have hs2 := sumQ_range_succ m (fun r => f (i + r))
      have hle : i ≤ i + m := by omega
      simp only [hle, ↓reduceIte] at hs1
      exact Q.eq_trans hs1 (Q.eq_trans (Q.add_congr ihm (Q.eq_refl _)) (Q.eq_symm hs2))
  have hdi : i + (d - i + 1) = d + 1 := by omega
  have hrel := hsplit (d - i + 1) (fun I => Q.ofNat (choose (d - i) (I - i)) * (u ^ I * (1 - u) ^ (d - I)))
  rw [hdi] at hrel
  have hrel' : sumQ (List.range (d - i + 1)) (fun r =>
      Q.ofNat (choose (d - i) (i + r - i)) * (u ^ (i + r) * (1 - u) ^ (d - (i + r)))) ≈
      sumQ (List.range (d - i + 1)) (fun r =>
      Q.ofNat (choose (d - i) r) * (u ^ (i + r) * (1 - u) ^ (d - (i + r)))) := by
    refine sumQ_congr (fun r _ => ?_)
    have : i + r - i = r := by omega
    rw [this]; exact Q.eq_refl _
  exact Q.eq_trans hmul (Q.eq_trans hdist (Q.eq_trans (Q.eq_symm hrel') (Q.eq_symm hrel)))

/-! ## 1D Integer Polynomials (`Poly1`) & Unnormalized Bernstein Transform -/

/-- Univariate integer polynomial `[c0, c1, ..., cd]` representing `∑ c_i x^i`. -/
abbrev Poly1 := List Int

/-- Horner evaluation of a 1D integer polynomial at `x : Q`. -/
def eval1 : Poly1 → Q → Q
  | [], _ => 0
  | c :: cs, x => Q.ofInt c + x * eval1 cs x

/-- Add two 1D integer polynomials. -/
def p1Add : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: p1Add p q

/-- Subtract two 1D integer polynomials. -/
def p1Sub : Poly1 → Poly1 → Poly1
  | [], q => q.map (- ·)
  | p, [] => p
  | a :: p, b :: q => (a - b) :: p1Sub p q

/-- Scale a 1D integer polynomial by an integer. -/
def p1Scale (s : Int) (p : Poly1) : Poly1 :=
  if s = 0 then [] else p.map (s * ·)

/-- Multiply two 1D integer polynomials. -/
def p1Mul : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: p, q => p1Add (p1Scale a q) (0 :: p1Mul p q)

/-- Natural power of a 1D integer polynomial. -/
def p1Pow (p : Poly1) : Nat → Poly1
  | 0 => [1]
  | k + 1 => p1Mul p (p1Pow p k)

theorem eval1_add (p q : Poly1) (x : Q) : eval1 (p1Add p q) x ≈ eval1 p x + eval1 q x := by
  induction p generalizing q with
  | nil =>
    simp only [p1Add, eval1]
    exact Q.eq_symm (Q.zero_add _)
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [p1Add, eval1]
      exact Q.eq_symm (Q.add_zero _)
    | cons b q =>
      simp only [p1Add, eval1]
      have h1 := Q.add_congr (Q.ofInt_add a b) (Q.eq_trans (Q.mul_congr (Q.eq_refl x) (ih q)) (Q.mul_add x _ _))
      have hrearr : ∀ p1 p2 q1 q2 : Q, (p1 + p2) + (q1 + q2) ≈ (p1 + q1) + (p2 + q2) := by
        intro p1 p2 q1 q2
        have s1 := Q.add_assoc p1 p2 (q1 + q2)
        have s2 := Q.add_congr (Q.eq_refl p1) (Q.eq_symm (Q.add_assoc p2 q1 q2))
        have s3 := Q.add_congr (Q.eq_refl p1) (Q.add_congr (Q.add_comm p2 q1) (Q.eq_refl q2))
        have s4 := Q.add_congr (Q.eq_refl p1) (Q.add_assoc q1 p2 q2)
        have s5 := Q.eq_symm (Q.add_assoc p1 q1 (p2 + q2))
        exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (Q.eq_trans s4 s5)))
      exact Q.eq_trans h1 (hrearr _ _ _ _)

theorem eval1_scale (s : Int) (p : Poly1) (x : Q) : eval1 (p1Scale s p) x ≈ Q.ofInt s * eval1 p x := by
  unfold p1Scale
  split
  · rename_i hs; subst hs
    simp only [eval1]
    exact Q.eq_symm (Q.zero_mul _)
  · induction p with
    | nil =>
      simp only [List.map_nil, eval1]
      exact Q.eq_symm (Q.mul_zero _)
    | cons a p ih =>
      simp only [List.map_cons, eval1]
      have h1 := Q.ofInt_mul s a
      have h2 : x * (Q.ofInt s * eval1 p x) ≈ Q.ofInt s * (x * eval1 p x) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc x (Q.ofInt s) _))
          (Q.eq_trans (Q.mul_congr (Q.mul_comm x (Q.ofInt s)) (Q.eq_refl _))
            (Q.mul_assoc (Q.ofInt s) x _))
      exact Q.eq_trans (Q.add_congr h1 (Q.eq_trans (Q.mul_congr (Q.eq_refl x) ih) h2))
        (Q.eq_symm (Q.mul_add (Q.ofInt s) _ _))

theorem eval1_mul (p q : Poly1) (x : Q) : eval1 (p1Mul p q) x ≈ eval1 p x * eval1 q x := by
  induction p with
  | nil =>
    simp only [p1Mul, eval1]
    exact Q.eq_symm (Q.zero_mul _)
  | cons a p ih =>
    simp only [p1Mul, eval1]
    have h1 := eval1_add (p1Scale a q) (0 :: p1Mul p q) x
    have h2 := eval1_scale a q x
    have h3 : eval1 (0 :: p1Mul p q) x ≈ (x * eval1 p x) * eval1 q x := by
      simp only [eval1]
      exact Q.eq_trans (Q.zero_add _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl x) ih) (Q.eq_symm (Q.mul_assoc x _ _)))
    exact Q.eq_trans h1 (Q.eq_trans (Q.add_congr h2 h3) (Q.eq_symm (Q.add_mul _ _ _)))

theorem eval1_pow (p : Poly1) (k : Nat) (x : Q) : eval1 (p1Pow p k) x ≈ (eval1 p x) ^ k := by
  induction k with
  | zero =>
    simp only [p1Pow, eval1]
    exact Q.eq_trans (Q.add_congr (Q.eq_refl 1) (Q.mul_zero x)) (Q.add_zero 1)
  | succ k ih =>
    simp only [p1Pow]
    exact Q.eq_trans (eval1_mul p (p1Pow p k) x) (Q.mul_congr (Q.eq_refl _) ih)

/-- Power-sum characterization of Horner `eval1`. -/
theorem eval1_eq_sumQ (p : Poly1) (d : Nat) (hd : p.length ≤ d + 1) (x : Q) :
    eval1 p x ≈ sumQ (List.range (d + 1)) (fun i => Q.ofInt (p.getD i 0) * x ^ i) := by
  induction p generalizing d with
  | nil =>
    simp only [eval1]
    have h0 : ∀ i, i ∈ List.range (d + 1) → Q.ofInt (([] : Poly1).getD i 0) * x ^ i ≈ 0 := by
      intro i _; simp only [List.getD_nil]; exact Q.zero_mul _
    exact Q.eq_symm (Q.eq_trans (sumQ_congr h0) (sumQ_zero _))
  | cons c cs ih =>
    simp only [eval1]
    have hsplit := sumQ_range_succ_left d (fun i => Q.ofInt ((c :: cs).getD i 0) * x ^ i)
    have hhead : Q.ofInt ((c :: cs).getD 0 0) * x ^ 0 ≈ Q.ofInt c := Q.mul_one _
    cases d with
    | zero =>
      simp only [List.length_cons] at hd
      have hcs : cs = [] := by cases cs with | nil => rfl | cons _ _ => simp at hd
      subst hcs
      simp only [eval1, List.range_zero, sumQ_nil] at hsplit ⊢
      exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.mul_zero x))
        (Q.eq_trans (Q.add_zero _) (Q.eq_symm (Q.eq_trans hsplit (Q.eq_trans (Q.add_zero _) hhead))))
    | succ d' =>
      simp only [List.length_cons] at hd
      have hih := ih d' (by omega)
      have htail : x * eval1 cs x ≈ sumQ (List.range (d' + 1)) (fun i => Q.ofInt ((c :: cs).getD (i + 1) 0) * x ^ (i + 1)) := by
        refine Q.eq_trans (Q.mul_congr (Q.eq_refl x) hih)
          (Q.eq_trans (Q.eq_symm (sumQ_mul_left _ x _)) (sumQ_congr (fun i _ => ?_)))
        simp only [List.getD_cons_succ]
        exact Q.eq_trans (Q.eq_symm (Q.mul_assoc x (Q.ofInt (cs.getD i 0)) (x ^ i)))
          (Q.eq_trans (Q.mul_congr (Q.mul_comm x _) (Q.eq_refl _))
            (Q.mul_assoc (Q.ofInt (cs.getD i 0)) x (x ^ i)))
      exact Q.eq_trans (Q.add_congr (Q.eq_symm hhead) htail) (Q.eq_symm hsplit)

/-- Unnormalized 1D Bernstein coefficients of `p` at degree `d`:
    `(toBern1 d p)[I] = ∑_{i=0}^I p[i] * choose (d - i) (I - i)`. -/
def toBern1 (d : Nat) (p : Poly1) : List Int :=
  (List.range (d + 1)).map (fun I =>
    sumInt (List.range (I + 1)) (fun i => p.getD i 0 * (choose (d - i) (I - i) : Int)))

theorem eval1_eq_bern1 (p : Poly1) (d : Nat) (hd : p.length ≤ d + 1) (u : Q) :
    eval1 p u ≈
    sumQ (List.range (d + 1)) (fun I =>
      Q.ofInt ((toBern1 d p).getD I 0) * (u ^ I * (1 - u) ^ (d - I))) := by
  have h1 := eval1_eq_sumQ p d hd u
  have h2 : sumQ (List.range (d + 1)) (fun i => Q.ofInt (p.getD i 0) * u ^ i) ≈
      sumQ (List.range (d + 1)) (fun i => sumQ (List.range (d + 1)) (fun I =>
        if i ≤ I then Q.ofInt (p.getD i 0 * (choose (d - i) (I - i) : Int)) * (u ^ I * (1 - u) ^ (d - I))
        else 0)) := by
    refine sumQ_congr (fun i hi => ?_)
    have hil : i ≤ d := by have := List.mem_range.mp hi; omega
    have hbi := pow_eq_bern_sum u hil
    refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) hbi)
      (Q.eq_trans (Q.eq_symm (sumQ_mul_left _ _ _)) (sumQ_congr (fun I _ => ?_)))
    by_cases hle : i ≤ I
    · simp only [hle, ↓reduceIte]
      exact Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
        (Q.mul_congr (Q.eq_symm (Q.ofInt_mul _ _)) (Q.eq_refl _))
    · simp only [hle, ↓reduceIte]
      exact Q.mul_zero _
  have hswap := sumQ_swap (List.range (d + 1)) (List.range (d + 1)) (fun i I =>
    if i ≤ I then Q.ofInt (p.getD i 0 * (choose (d - i) (I - i) : Int)) * (u ^ I * (1 - u) ^ (d - I)) else 0)
  have h3 : sumQ (List.range (d + 1)) (fun I => sumQ (List.range (d + 1)) (fun i =>
      if i ≤ I then Q.ofInt (p.getD i 0 * (choose (d - i) (I - i) : Int)) * (u ^ I * (1 - u) ^ (d - I)) else 0)) ≈
      sumQ (List.range (d + 1)) (fun I =>
        Q.ofInt ((toBern1 d p).getD I 0) * (u ^ I * (1 - u) ^ (d - I))) := by
    refine sumQ_congr (fun I hI => ?_)
    have hId : I ≤ d := by have := List.mem_range.mp hI; omega
    have hIlt : I < d + 1 := List.mem_range.mp hI
    have hget : (toBern1 d p).getD I 0 =
        sumInt (List.range (I + 1)) (fun i => p.getD i 0 * (choose (d - i) (I - i) : Int)) := by
      unfold toBern1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hIlt, Option.map_some, Option.getD_some]
    rw [hget]
    -- Restrict sum over i ∈ range (d + 1) with `if i ≤ I` to i ∈ range (I + 1)
    have htrunc : ∀ (k : Nat) (g : Nat → Q),
        sumQ (List.range ((I + 1) + k)) (fun i => if i ≤ I then g i else 0) ≈
        sumQ (List.range (I + 1)) g := by
      intro k g
      induction k with
      | zero =>
        simp only [Nat.add_zero]
        refine sumQ_congr (fun i hi => ?_)
        have hil : i ≤ I := by have := List.mem_range.mp hi; omega
        simp only [hil, ↓reduceIte]; exact Q.eq_refl _
      | succ k ihk =>
        have hsum := sumQ_range_succ ((I + 1) + k) (fun i => if i ≤ I then g i else 0)
        have hnot : ¬((I + 1) + k ≤ I) := by omega
        simp only [hnot, ↓reduceIte] at hsum
        have heq : (I + 1) + (k + 1) = ((I + 1) + k) + 1 := by omega
        rw [heq]
        exact Q.eq_trans hsum (Q.eq_trans (Q.add_zero _) ihk)
    have hdk : (I + 1) + (d - I) = d + 1 := by omega
    have ht := htrunc (d - I) (fun i => Q.ofInt (p.getD i 0 * (choose (d - i) (I - i) : Int)) * (u ^ I * (1 - u) ^ (d - I)))
    rw [hdk] at ht
    have hfac := sumQ_mul_right (List.range (I + 1))
      (fun i => Q.ofInt (p.getD i 0 * (choose (d - i) (I - i) : Int))) (u ^ I * (1 - u) ^ (d - I))
    have hof := Q.eq_symm (ofInt_sumInt (List.range (I + 1)) (fun i => p.getD i 0 * (choose (d - i) (I - i) : Int)))
    exact Q.eq_trans ht (Q.eq_trans hfac (Q.mul_congr hof (Q.eq_refl _)))
  exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans hswap h3))

/-- Exact 1D subbox affine substitution:
    `subbox1 d lo hi den p` represents `den^d * p((lo + (hi - lo) * u) / den)`. -/
def subbox1 (d lo hi den : Nat) (p : Poly1) : Poly1 :=
  let lin : Poly1 := [(lo : Int), ((hi : Int) - (lo : Int))]
  let rec go (i : Nat) : Poly1 → Poly1
    | [] => []
    | c :: cs =>
      let term := p1Scale (c * ((den ^ (d - i) : Nat) : Int)) (p1Pow lin i)
      p1Add term (go (i + 1) cs)
  go 0 p

theorem eval1_subbox1 (d lo hi den : Nat) (hden : 0 < den) (p : Poly1) (hd : p.length ≤ d + 1) (u : Q) :
    let x := Q.divNat (Q.ofNat lo + (Q.ofNat hi - Q.ofNat lo) * u) den hden
    eval1 (subbox1 d lo hi den p) u ≈ (Q.ofNat den) ^ d * eval1 p x := by
  intro x
  -- Show x * den ≈ lo + (hi - lo) * u
  have hx_mul : x * Q.ofNat den ≈ Q.ofNat lo + (Q.ofNat hi - Q.ofNat lo) * u :=
    Q.divNat_mul_cancel _ den hden
  have hlin : eval1 [(lo : Int), ((hi : Int) - (lo : Int))] u ≈ x * Q.ofNat den := by
    simp only [eval1]
    have h1 : eval1 [((hi : Int) - (lo : Int))] u ≈ Q.ofNat hi - Q.ofNat lo := by
      simp only [eval1]
      exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.mul_zero u))
        (Q.eq_trans (Q.add_zero _) (Q.ofInt_sub hi lo))
    have h2 : Q.ofInt (lo : Int) + u * eval1 [((hi : Int) - (lo : Int))] u ≈
              Q.ofNat lo + (Q.ofNat hi - Q.ofNat lo) * u :=
      Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_congr (Q.eq_refl u) h1) (Q.mul_comm u _))
    exact Q.eq_trans h2 (Q.eq_symm hx_mul)
  -- Helper on subbox1.go
  have hgo : ∀ (i : Nat) (q : Poly1), i + q.length ≤ d + 1 →
      eval1 (subbox1.go d den [(lo : Int), ((hi : Int) - (lo : Int))] i q) u ≈
      (Q.ofNat den) ^ d * (x ^ i * eval1 q x) := by
    intro i q
    induction q generalizing i with
    | nil =>
      intro _
      simp only [subbox1.go, eval1]
      exact Q.eq_symm (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_zero _)) (Q.mul_zero _))
    | cons c cs ih =>
      intro hlen
      simp only [List.length_cons] at hlen
      have hid : i ≤ d := by omega
      simp only [subbox1.go, eval1]
      have hadd := eval1_add (p1Scale (c * ((den ^ (d - i) : Nat) : Int)) (p1Pow [(lo : Int), ((hi : Int) - (lo : Int))] i))
        (subbox1.go d den [(lo : Int), ((hi : Int) - (lo : Int))] (i + 1) cs) u
      have hterm : eval1 (p1Scale (c * ((den ^ (d - i) : Nat) : Int)) (p1Pow [(lo : Int), ((hi : Int) - (lo : Int))] i)) u ≈
          (Q.ofNat den) ^ d * (x ^ i * Q.ofInt c) := by
        have s1 := eval1_scale (c * ((den ^ (d - i) : Nat) : Int)) (p1Pow [(lo : Int), ((hi : Int) - (lo : Int))] i) u
        have s2 := eval1_pow [(lo : Int), ((hi : Int) - (lo : Int))] i u
        have s3 := Q.pow_congr hlin i
        have s4 := Q_mul_pow x (Q.ofNat den) i
        have hpow_nat : ∀ k : Nat, Q.ofInt ((den ^ k : Nat) : Int) ≈ (Q.ofNat den) ^ k := by
          intro k; induction k with
          | zero => exact Q.eq_refl 1
          | succ k ihk =>
            rw [Nat.pow_succ]
            exact Q.eq_trans (Q.ofNat_mul (den ^ k) den)
              (Q.eq_trans (Q.mul_comm _ _) (Q.mul_congr (Q.eq_refl _) ihk))
        have hden_split : (Q.ofNat den) ^ (d - i) * (Q.ofNat den) ^ i ≈ (Q.ofNat den) ^ d := by
          have := Q.eq_symm (Q_pow_add (Q.ofNat den) (d - i) i)
          have hsum : d - i + i = d := by omega
          rw [hsum] at this; exact this
        have s5 : Q.ofInt (c * ((den ^ (d - i) : Nat) : Int)) * (x ^ i * (Q.ofNat den) ^ i) ≈
                  (Q.ofNat den) ^ d * (x ^ i * Q.ofInt c) := by
          have t1 := Q.mul_congr (Q.eq_trans (Q.ofInt_mul c _) (Q.mul_congr (Q.eq_refl (Q.ofInt c)) (hpow_nat (d - i))))
            (Q.eq_refl (x ^ i * (Q.ofNat den) ^ i))
          have t2 : (Q.ofInt c * (Q.ofNat den) ^ (d - i)) * (x ^ i * (Q.ofNat den) ^ i) ≈
                    ((Q.ofNat den) ^ (d - i) * (Q.ofNat den) ^ i) * (x ^ i * Q.ofInt c) := by
            -- Rearrange 4-factor product via associativity/commutativity
            have a1 := Q.mul_assoc (Q.ofInt c) ((Q.ofNat den) ^ (d - i)) (x ^ i * (Q.ofNat den) ^ i)
            have a2 := Q.mul_congr (Q.eq_refl (Q.ofInt c)) (Q.eq_symm (Q.mul_assoc ((Q.ofNat den) ^ (d - i)) (x ^ i) ((Q.ofNat den) ^ i)))
            have a3 := Q.mul_congr (Q.eq_refl (Q.ofInt c)) (Q.mul_congr (Q.mul_comm ((Q.ofNat den) ^ (d - i)) (x ^ i)) (Q.eq_refl ((Q.ofNat den) ^ i)))
            have a4 := Q.mul_congr (Q.eq_refl (Q.ofInt c)) (Q.mul_assoc (x ^ i) ((Q.ofNat den) ^ (d - i)) ((Q.ofNat den) ^ i))
            have a5 := Q.mul_congr (Q.eq_refl (Q.ofInt c)) (Q.mul_comm (x ^ i) ((Q.ofNat den) ^ (d - i) * (Q.ofNat den) ^ i))
            have a6 := Q.eq_symm (Q.mul_assoc (Q.ofInt c) ((Q.ofNat den) ^ (d - i) * (Q.ofNat den) ^ i) (x ^ i))
            have a7 := Q.mul_congr (Q.mul_comm (Q.ofInt c) ((Q.ofNat den) ^ (d - i) * (Q.ofNat den) ^ i)) (Q.eq_refl (x ^ i))
            have a8 := Q.mul_assoc ((Q.ofNat den) ^ (d - i) * (Q.ofNat den) ^ i) (Q.ofInt c) (x ^ i)
            have a9 := Q.mul_congr (Q.eq_refl ((Q.ofNat den) ^ (d - i) * (Q.ofNat den) ^ i)) (Q.mul_comm (Q.ofInt c) (x ^ i))
            exact Q.eq_trans a1 (Q.eq_trans a2 (Q.eq_trans a3 (Q.eq_trans a4
              (Q.eq_trans a5 (Q.eq_trans a6 (Q.eq_trans a7 (Q.eq_trans a8 a9)))))))
          exact Q.eq_trans t1 (Q.eq_trans t2 (Q.mul_congr hden_split (Q.eq_refl _)))
        exact Q.eq_trans s1 (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_trans s2 (Q.eq_trans s3 s4))) s5)
      have hrest := ih (i + 1) (by omega)
      have hxi1 : x ^ (i + 1) * eval1 cs x ≈ x ^ i * (x * eval1 cs x) := by
        show (x * x ^ i) * eval1 cs x ≈ x ^ i * (x * eval1 cs x)
        exact Q.eq_trans (Q.mul_congr (Q.mul_comm x (x ^ i)) (Q.eq_refl _)) (Q.mul_assoc (x ^ i) x _)
      have hrest' := Q.eq_trans hrest (Q.mul_congr (Q.eq_refl _) hxi1)
      have hcomb := Q.eq_trans hadd (Q.add_congr hterm hrest')
      have hrhs : (Q.ofNat den) ^ d * (x ^ i * Q.ofInt c) + (Q.ofNat den) ^ d * (x ^ i * (x * eval1 cs x)) ≈
                  (Q.ofNat den) ^ d * (x ^ i * (Q.ofInt c + x * eval1 cs x)) :=
        Q.eq_trans (Q.eq_symm (Q.mul_add ((Q.ofNat den) ^ d) _ _))
          (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_add (x ^ i) _ _)))
      exact Q.eq_trans hcomb hrhs
  have h0 := hgo 0 p (by omega)
  exact Q.eq_trans h0 (Q.mul_congr (Q.eq_refl _) (Q.one_mul _))

/-! ## 3D Integer Polynomials (`Poly3`), Exact Operations & Bernstein Certification -/

/-- Bivariate integer polynomial (in `v`, coefficients in `t`). -/
abbrev Poly2 := List Poly1

/-- Trivariate integer polynomial (in `u`, coefficients in `v, t`). -/
abbrev Poly3 := List Poly2

def eval2 : Poly2 → Q → Q → Q
  | [], _, _ => 0
  | p :: ps, v, t => eval1 p t + v * eval2 ps v t

def eval3 : Poly3 → Q → Q → Q → Q
  | [], _, _, _ => 0
  | p :: ps, u, v, t => eval2 p v t + u * eval3 ps u v t

def p2Add : Poly2 → Poly2 → Poly2
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => p1Add a b :: p2Add p q

def p2Sub : Poly2 → Poly2 → Poly2
  | [], q => q.map (p1Scale (-1))
  | p, [] => p
  | a :: p, b :: q => p1Sub a b :: p2Sub p q

def p2Scale (s : Int) (p : Poly2) : Poly2 :=
  if s = 0 then [] else p.map (p1Scale s)

def p2Mul1 (a : Poly1) (q : Poly2) : Poly2 :=
  q.map (p1Mul a)

def p2Mul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | a :: p, q => p2Add (p2Mul1 a q) ([] :: p2Mul p q)

def p3Add : Poly3 → Poly3 → Poly3
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => p2Add a b :: p3Add p q

def p3Sub : Poly3 → Poly3 → Poly3
  | [], q => q.map (p2Scale (-1))
  | p, [] => p
  | a :: p, b :: q => p2Sub a b :: p3Sub p q

def p3Scale (s : Int) (p : Poly3) : Poly3 :=
  if s = 0 then [] else p.map (p2Scale s)

def p3Mul2 (a : Poly2) (q : Poly3) : Poly3 :=
  q.map (p2Mul a)

def p3Mul : Poly3 → Poly3 → Poly3
  | [], _ => []
  | a :: p, q => p3Add (p3Mul2 a q) ([] :: p3Mul p q)

def p3Const (c : Int) : Poly3 := [[[c]]]
def p3VarU : Poly3 := [[], [[1]]]
def p3VarV : Poly3 := [[[], [1]]]
def p3VarT : Poly3 := [[[0, 1]]]

def p3Pow (p : Poly3) : Nat → Poly3
  | 0 => p3Const 1
  | k + 1 => p3Mul p (p3Pow p k)

theorem eval1_sub (p q : Poly1) (x : Q) : eval1 (p1Sub p q) x ≈ eval1 p x - eval1 q x := by
  induction p generalizing q with
  | nil =>
    simp only [p1Sub, eval1]
    have hmap : ∀ r : Poly1, eval1 (r.map (- ·)) x ≈ 0 - eval1 r x := by
      intro r
      have hsc : r.map (- ·) = p1Scale (-1) r := by
        unfold p1Scale
        have hne : (-1 : Int) ≠ 0 := by decide
        simp only [hne, ↓reduceIte]
        induction r with
        | nil => rfl
        | cons a r ihr => simp only [List.map_cons, ihr]; congr 1; omega
      rw [hsc]
      have h1 := eval1_scale (-1) r x
      have h2 : Q.ofInt (-1) * eval1 r x ≈ 0 - eval1 r x := by
        let z := eval1 r x
        show (-1 * z.num) * ((1 * z.den : Nat) : Int) = (0 * z.den - z.num * 1) * ((1 * z.den : Nat) : Int)
        simp [Int.neg_mul]
      exact Q.eq_trans h1 h2
    exact hmap q
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [p1Sub, eval1]
      exact Q.eq_symm (Q.sub_zero _)
    | cons b q =>
      simp only [p1Sub, eval1]
      have h1 := Q.add_congr (Q.ofInt_sub a b) (Q.eq_trans (Q.mul_congr (Q.eq_refl x) (ih q)) (Q.mul_sub x _ _))
      have hrearr : ∀ p1 p2 q1 q2 : Q, (p1 - p2) + (q1 - q2) ≈ (p1 + q1) - (p2 + q2) := by
        intro p1 p2 q1 q2
        have hadd : ((p1 - p2) + (q1 - q2)) + (p2 + q2) ≈ p1 + q1 := by
          have s1 := Q.add_assoc (p1 - p2) (q1 - q2) (p2 + q2)
          have s2 := Q.add_congr (Q.eq_refl (p1 - p2)) (Q.eq_symm (Q.add_assoc (q1 - q2) p2 q2))
          have s3 := Q.add_congr (Q.eq_refl (p1 - p2)) (Q.add_congr (Q.add_comm (q1 - q2) p2) (Q.eq_refl q2))
          have s4 := Q.add_congr (Q.eq_refl (p1 - p2)) (Q.add_assoc p2 (q1 - q2) q2)
          have s5 := Q.add_congr (Q.eq_refl (p1 - p2)) (Q.add_congr (Q.eq_refl p2) (Q.sub_add_cancel q1 q2))
          have s6 := Q.eq_symm (Q.add_assoc (p1 - p2) p2 q1)
          have s7 := Q.add_congr (Q.sub_add_cancel p1 p2) (Q.eq_refl q1)
          exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (Q.eq_trans s4 (Q.eq_trans s5 (Q.eq_trans s6 s7)))))
        exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (p2 + q2))) (Q.sub_congr hadd (Q.eq_refl _))
      exact Q.eq_trans h1 (hrearr _ _ _ _)

theorem eval2_add (p q : Poly2) (v t : Q) : eval2 (p2Add p q) v t ≈ eval2 p v t + eval2 q v t := by
  induction p generalizing q with
  | nil => simp only [p2Add, eval2]; exact Q.eq_symm (Q.zero_add _)
  | cons a p ih =>
    cases q with
    | nil => simp only [p2Add, eval2]; exact Q.eq_symm (Q.add_zero _)
    | cons b q =>
      simp only [p2Add, eval2]
      have h1 := Q.add_congr (eval1_add a b t) (Q.eq_trans (Q.mul_congr (Q.eq_refl v) (ih q)) (Q.mul_add v _ _))
      have hrearr : ∀ p1 p2 q1 q2 : Q, (p1 + p2) + (q1 + q2) ≈ (p1 + q1) + (p2 + q2) := by
        intro p1 p2 q1 q2
        exact Q.eq_trans (Q.add_assoc p1 p2 (q1 + q2))
          (Q.eq_trans (Q.add_congr (Q.eq_refl p1) (Q.eq_symm (Q.add_assoc p2 q1 q2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl p1) (Q.add_congr (Q.add_comm p2 q1) (Q.eq_refl q2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl p1) (Q.add_assoc q1 p2 q2))
            (Q.eq_symm (Q.add_assoc p1 q1 (p2 + q2))))))
      exact Q.eq_trans h1 (hrearr _ _ _ _)

theorem eval2_scale (s : Int) (p : Poly2) (v t : Q) : eval2 (p2Scale s p) v t ≈ Q.ofInt s * eval2 p v t := by
  unfold p2Scale
  split
  · rename_i hs; subst hs; simp only [eval2]; exact Q.eq_symm (Q.zero_mul _)
  · induction p with
    | nil => simp only [List.map_nil, eval2]; exact Q.eq_symm (Q.mul_zero _)
    | cons a p ih =>
      simp only [List.map_cons, eval2]
      have h1 := eval1_scale s a t
      have h2 : v * (Q.ofInt s * eval2 p v t) ≈ Q.ofInt s * (v * eval2 p v t) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc v (Q.ofInt s) _))
          (Q.eq_trans (Q.mul_congr (Q.mul_comm v (Q.ofInt s)) (Q.eq_refl _))
            (Q.mul_assoc (Q.ofInt s) v _))
      exact Q.eq_trans (Q.add_congr h1 (Q.eq_trans (Q.mul_congr (Q.eq_refl v) ih) h2))
        (Q.eq_symm (Q.mul_add (Q.ofInt s) _ _))

theorem eval2_sub (p q : Poly2) (v t : Q) : eval2 (p2Sub p q) v t ≈ eval2 p v t - eval2 q v t := by
  induction p generalizing q with
  | nil =>
    simp only [p2Sub, eval2]
    have hmap : q.map (p1Scale (-1)) = p2Scale (-1) q := by
      unfold p2Scale; have hne : (-1 : Int) ≠ 0 := by decide
      simp only [hne, ↓reduceIte]
    rw [hmap]
    have h1 := eval2_scale (-1) q v t
    have h2 : Q.ofInt (-1) * eval2 q v t ≈ 0 - eval2 q v t := by
      let z := eval2 q v t
      show (-1 * z.num) * ((1 * z.den : Nat) : Int) = (0 * z.den - z.num * 1) * ((1 * z.den : Nat) : Int)
      simp [Int.neg_mul]
    exact Q.eq_trans h1 h2
  | cons a p ih =>
    cases q with
    | nil => simp only [p2Sub, eval2]; exact Q.eq_symm (Q.sub_zero _)
    | cons b q =>
      simp only [p2Sub, eval2]
      have h1 := Q.add_congr (eval1_sub a b t) (Q.eq_trans (Q.mul_congr (Q.eq_refl v) (ih q)) (Q.mul_sub v _ _))
      have hrearr : ∀ p1 p2 q1 q2 : Q, (p1 - p2) + (q1 - q2) ≈ (p1 + q1) - (p2 + q2) := by
        intro p1 p2 q1 q2
        have hadd : ((p1 - p2) + (q1 - q2)) + (p2 + q2) ≈ p1 + q1 := by
          exact Q.eq_trans (Q.add_assoc (p1 - p2) (q1 - q2) (p2 + q2))
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.add_assoc (q1 - q2) p2 q2)))
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.add_comm (q1 - q2) p2) (Q.eq_refl q2)))
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_assoc p2 (q1 - q2) q2))
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.eq_refl p2) (Q.sub_add_cancel q1 q2)))
            (Q.eq_trans (Q.eq_symm (Q.add_assoc (p1 - p2) p2 q1))
              (Q.add_congr (Q.sub_add_cancel p1 p2) (Q.eq_refl q1)))))))
        exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (p2 + q2))) (Q.sub_congr hadd (Q.eq_refl _))
      exact Q.eq_trans h1 (hrearr _ _ _ _)

theorem eval2_mul1 (a : Poly1) (q : Poly2) (v t : Q) : eval2 (p2Mul1 a q) v t ≈ eval1 a t * eval2 q v t := by
  induction q with
  | nil => simp only [p2Mul1, List.map_nil, eval2]; exact Q.eq_symm (Q.mul_zero _)
  | cons b q ih =>
    simp only [p2Mul1, List.map_cons, eval2]
    have h1 := eval1_mul a b t
    have h2 : v * (eval1 a t * eval2 q v t) ≈ eval1 a t * (v * eval2 q v t) :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc v (eval1 a t) _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm v (eval1 a t)) (Q.eq_refl _))
          (Q.mul_assoc (eval1 a t) v _))
    exact Q.eq_trans (Q.add_congr h1 (Q.eq_trans (Q.mul_congr (Q.eq_refl v) ih) h2))
      (Q.eq_symm (Q.mul_add (eval1 a t) _ _))

theorem eval2_mul (p q : Poly2) (v t : Q) : eval2 (p2Mul p q) v t ≈ eval2 p v t * eval2 q v t := by
  induction p with
  | nil => simp only [p2Mul, eval2]; exact Q.eq_symm (Q.zero_mul _)
  | cons a p ih =>
    simp only [p2Mul, eval2]
    have h1 := eval2_add (p2Mul1 a q) ([] :: p2Mul p q) v t
    have h2 := eval2_mul1 a q v t
    have h3 : eval2 ([] :: p2Mul p q) v t ≈ (v * eval2 p v t) * eval2 q v t := by
      simp only [eval2, eval1]
      exact Q.eq_trans (Q.zero_add _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl v) ih) (Q.eq_symm (Q.mul_assoc v _ _)))
    exact Q.eq_trans h1 (Q.eq_trans (Q.add_congr h2 h3) (Q.eq_symm (Q.add_mul _ _ _)))

theorem eval3_add (p q : Poly3) (u v t : Q) : eval3 (p3Add p q) u v t ≈ eval3 p u v t + eval3 q u v t := by
  induction p generalizing q with
  | nil => simp only [p3Add, eval3]; exact Q.eq_symm (Q.zero_add _)
  | cons a p ih =>
    cases q with
    | nil => simp only [p3Add, eval3]; exact Q.eq_symm (Q.add_zero _)
    | cons b q =>
      simp only [p3Add, eval3]
      have h1 := Q.add_congr (eval2_add a b v t) (Q.eq_trans (Q.mul_congr (Q.eq_refl u) (ih q)) (Q.mul_add u _ _))
      have hrearr : ∀ p1 p2 q1 q2 : Q, (p1 + p2) + (q1 + q2) ≈ (p1 + q1) + (p2 + q2) := by
        intro p1 p2 q1 q2
        exact Q.eq_trans (Q.add_assoc p1 p2 (q1 + q2))
          (Q.eq_trans (Q.add_congr (Q.eq_refl p1) (Q.eq_symm (Q.add_assoc p2 q1 q2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl p1) (Q.add_congr (Q.add_comm p2 q1) (Q.eq_refl q2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl p1) (Q.add_assoc q1 p2 q2))
            (Q.eq_symm (Q.add_assoc p1 q1 (p2 + q2))))))
      exact Q.eq_trans h1 (hrearr _ _ _ _)

theorem eval3_scale (s : Int) (p : Poly3) (u v t : Q) : eval3 (p3Scale s p) u v t ≈ Q.ofInt s * eval3 p u v t := by
  unfold p3Scale
  split
  · rename_i hs; subst hs; simp only [eval3]; exact Q.eq_symm (Q.zero_mul _)
  · induction p with
    | nil => simp only [List.map_nil, eval3]; exact Q.eq_symm (Q.mul_zero _)
    | cons a p ih =>
      simp only [List.map_cons, eval3]
      have h1 := eval2_scale s a v t
      have h2 : u * (Q.ofInt s * eval3 p u v t) ≈ Q.ofInt s * (u * eval3 p u v t) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc u (Q.ofInt s) _))
          (Q.eq_trans (Q.mul_congr (Q.mul_comm u (Q.ofInt s)) (Q.eq_refl _))
            (Q.mul_assoc (Q.ofInt s) u _))
      exact Q.eq_trans (Q.add_congr h1 (Q.eq_trans (Q.mul_congr (Q.eq_refl u) ih) h2))
        (Q.eq_symm (Q.mul_add (Q.ofInt s) _ _))

theorem eval3_sub (p q : Poly3) (u v t : Q) : eval3 (p3Sub p q) u v t ≈ eval3 p u v t - eval3 q u v t := by
  induction p generalizing q with
  | nil =>
    simp only [p3Sub, eval3]
    have hmap : q.map (p2Scale (-1)) = p3Scale (-1) q := by
      unfold p3Scale; have hne : (-1 : Int) ≠ 0 := by decide
      simp only [hne, ↓reduceIte]
    rw [hmap]
    have h1 := eval3_scale (-1) q u v t
    have h2 : Q.ofInt (-1) * eval3 q u v t ≈ 0 - eval3 q u v t := by
      let z := eval3 q u v t
      show (-1 * z.num) * ((1 * z.den : Nat) : Int) = (0 * z.den - z.num * 1) * ((1 * z.den : Nat) : Int)
      simp [Int.neg_mul]
    exact Q.eq_trans h1 h2
  | cons a p ih =>
    cases q with
    | nil => simp only [p3Sub, eval3]; exact Q.eq_symm (Q.sub_zero _)
    | cons b q =>
      simp only [p3Sub, eval3]
      have h1 := Q.add_congr (eval2_sub a b v t) (Q.eq_trans (Q.mul_congr (Q.eq_refl u) (ih q)) (Q.mul_sub u _ _))
      have hrearr : ∀ p1 p2 q1 q2 : Q, (p1 - p2) + (q1 - q2) ≈ (p1 + q1) - (p2 + q2) := by
        intro p1 p2 q1 q2
        have hadd : ((p1 - p2) + (q1 - q2)) + (p2 + q2) ≈ p1 + q1 := by
          exact Q.eq_trans (Q.add_assoc (p1 - p2) (q1 - q2) (p2 + q2))
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.add_assoc (q1 - q2) p2 q2)))
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.add_comm (q1 - q2) p2) (Q.eq_refl q2)))
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_assoc p2 (q1 - q2) q2))
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.eq_refl p2) (Q.sub_add_cancel q1 q2)))
            (Q.eq_trans (Q.eq_symm (Q.add_assoc (p1 - p2) p2 q1))
              (Q.add_congr (Q.sub_add_cancel p1 p2) (Q.eq_refl q1)))))))
        exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (p2 + q2))) (Q.sub_congr hadd (Q.eq_refl _))
      exact Q.eq_trans h1 (hrearr _ _ _ _)

theorem eval3_mul2 (a : Poly2) (q : Poly3) (u v t : Q) : eval3 (p3Mul2 a q) u v t ≈ eval2 a v t * eval3 q u v t := by
  induction q with
  | nil => simp only [p3Mul2, List.map_nil, eval3]; exact Q.eq_symm (Q.mul_zero _)
  | cons b q ih =>
    simp only [p3Mul2, List.map_cons, eval3]
    have h1 := eval2_mul a b v t
    have h2 : u * (eval2 a v t * eval3 q u v t) ≈ eval2 a v t * (u * eval3 q u v t) :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc u (eval2 a v t) _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm u (eval2 a v t)) (Q.eq_refl _))
          (Q.mul_assoc (eval2 a v t) u _))
    exact Q.eq_trans (Q.add_congr h1 (Q.eq_trans (Q.mul_congr (Q.eq_refl u) ih) h2))
      (Q.eq_symm (Q.mul_add (eval2 a v t) _ _))

theorem eval3_mul (p q : Poly3) (u v t : Q) : eval3 (p3Mul p q) u v t ≈ eval3 p u v t * eval3 q u v t := by
  induction p with
  | nil => simp only [p3Mul, eval3]; exact Q.eq_symm (Q.zero_mul _)
  | cons a p ih =>
    simp only [p3Mul, eval3]
    have h1 := eval3_add (p3Mul2 a q) ([] :: p3Mul p q) u v t
    have h2 := eval3_mul2 a q u v t
    have h3 : eval3 ([] :: p3Mul p q) u v t ≈ (u * eval3 p u v t) * eval3 q u v t := by
      simp only [eval3, eval2]
      exact Q.eq_trans (Q.zero_add _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl u) ih) (Q.eq_symm (Q.mul_assoc u _ _)))
    exact Q.eq_trans h1 (Q.eq_trans (Q.add_congr h2 h3) (Q.eq_symm (Q.add_mul _ _ _)))

theorem eval3_const (c : Int) (u v t : Q) : eval3 (p3Const c) u v t ≈ Q.ofInt c := by
  simp only [p3Const, eval3, eval2, eval1]
  have h1 : Q.ofInt c + t * 0 ≈ Q.ofInt c := Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.mul_zero t)) (Q.add_zero _)
  have h2 : (Q.ofInt c + t * 0) + v * 0 ≈ Q.ofInt c :=
    Q.eq_trans (Q.add_congr h1 (Q.mul_zero v)) (Q.add_zero _)
  exact Q.eq_trans (Q.add_congr h2 (Q.mul_zero u)) (Q.add_zero _)

theorem eval3_varU (u v t : Q) : eval3 p3VarU u v t ≈ u := by
  simp only [p3VarU, eval3, eval2, eval1]
  have h1 : (1 : Q) + t * 0 ≈ 1 := Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.mul_zero t)) (Q.add_zero _)
  have h2 : ((1 : Q) + t * 0) + v * 0 ≈ 1 := Q.eq_trans (Q.add_congr h1 (Q.mul_zero v)) (Q.add_zero _)
  have h3 : (((1 : Q) + t * 0) + v * 0) + u * 0 ≈ 1 := Q.eq_trans (Q.add_congr h2 (Q.mul_zero u)) (Q.add_zero _)
  exact Q.eq_trans (Q.zero_add _) (Q.eq_trans (Q.mul_congr (Q.eq_refl u) h3) (Q.mul_one u))

theorem eval3_varV (u v t : Q) : eval3 p3VarV u v t ≈ v := by
  simp only [p3VarV, eval3, eval2, eval1]
  have h1 : (1 : Q) + t * 0 ≈ 1 := Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.mul_zero t)) (Q.add_zero _)
  have h2 : ((1 : Q) + t * 0) + v * 0 ≈ 1 := Q.eq_trans (Q.add_congr h1 (Q.mul_zero v)) (Q.add_zero _)
  have h3 : (0 : Q) + v * (((1 : Q) + t * 0) + v * 0) ≈ v :=
    Q.eq_trans (Q.zero_add _) (Q.eq_trans (Q.mul_congr (Q.eq_refl v) h2) (Q.mul_one v))
  exact Q.eq_trans (Q.add_congr h3 (Q.mul_zero u)) (Q.add_zero _)

theorem eval3_varT (u v t : Q) : eval3 p3VarT u v t ≈ t := by
  simp only [p3VarT, eval3, eval2, eval1]
  have h1 : (1 : Q) + t * 0 ≈ 1 := Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.mul_zero t)) (Q.add_zero _)
  have h2 : (0 : Q) + t * ((1 : Q) + t * 0) ≈ t :=
    Q.eq_trans (Q.zero_add _) (Q.eq_trans (Q.mul_congr (Q.eq_refl t) h1) (Q.mul_one t))
  have h3 : ((0 : Q) + t * ((1 : Q) + t * 0)) + v * 0 ≈ t :=
    Q.eq_trans (Q.add_congr h2 (Q.mul_zero v)) (Q.add_zero _)
  exact Q.eq_trans (Q.add_congr h3 (Q.mul_zero u)) (Q.add_zero _)

theorem eval3_pow (p : Poly3) (k : Nat) (u v t : Q) : eval3 (p3Pow p k) u v t ≈ (eval3 p u v t) ^ k := by
  induction k with
  | zero => exact eval3_const 1 u v t
  | succ k ih => exact Q.eq_trans (eval3_mul p (p3Pow p k) u v t) (Q.mul_congr (Q.eq_refl _) ih)

/-- Check that `P : Poly3` has degrees `≤ (d1, d2, d3)`. -/
def degLe3 (d1 d2 d3 : Nat) (P : Poly3) : Bool :=
  decide (P.length ≤ d1 + 1) &&
  P.all (fun p2 => decide (p2.length ≤ d2 + 1) && p2.all (fun p1 => decide (p1.length ≤ d3 + 1)))

/-- Extract coefficient `P_{i, j, k}` (0 if out of bounds). -/
def coeff3 (P : Poly3) (i j k : Nat) : Int :=
  ((P.getD i []).getD j []).getD k 0

theorem eval2_eq_sumQ (p2 : Poly2) (d2 d3 : Nat)
    (h2 : p2.length ≤ d2 + 1) (h3 : ∀ p1, p1 ∈ p2 → p1.length ≤ d3 + 1) (v t : Q) :
    eval2 p2 v t ≈
    sumQ (List.range (d2 + 1)) (fun j =>
      sumQ (List.range (d3 + 1)) (fun k =>
        Q.ofInt ((p2.getD j []).getD k 0) * (v ^ j * t ^ k))) := by
  induction p2 generalizing d2 with
  | nil =>
    simp only [eval2]
    have h0 : ∀ j, j ∈ List.range (d2 + 1) →
        sumQ (List.range (d3 + 1)) (fun k => Q.ofInt ((([] : Poly2).getD j []).getD k 0) * (v ^ j * t ^ k)) ≈ 0 := by
      intro j _
      refine Q.eq_trans (sumQ_congr (fun k _ => ?_)) (sumQ_zero _)
      simp only [List.getD_nil]; exact Q.zero_mul _
    exact Q.eq_symm (Q.eq_trans (sumQ_congr h0) (sumQ_zero _))
  | cons a ps ih =>
    simp only [eval2]
    have ha3 : a.length ≤ d3 + 1 := h3 a (List.mem_cons_self ..)
    have hps3 : ∀ p1, p1 ∈ ps → p1.length ≤ d3 + 1 := fun p1 hp => h3 p1 (List.mem_cons_of_mem a hp)
    have ha_sum : eval1 a t ≈ sumQ (List.range (d3 + 1)) (fun k => Q.ofInt (((a :: ps).getD 0 []).getD k 0) * (v ^ 0 * t ^ k)) := by
      refine Q.eq_trans (eval1_eq_sumQ a d3 ha3 t) (sumQ_congr (fun k _ => ?_))
      simp only [List.getD_cons_zero]
      exact Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.one_mul _))
    have hsplit := sumQ_range_succ_left d2 (fun j =>
      sumQ (List.range (d3 + 1)) (fun k => Q.ofInt (((a :: ps).getD j []).getD k 0) * (v ^ j * t ^ k)))
    cases d2 with
    | zero =>
      simp only [List.length_cons] at h2
      have hps : ps = [] := by cases ps with | nil => rfl | cons _ _ => simp at h2
      subst hps
      simp only [eval2, List.range_zero, sumQ_nil] at hsplit ⊢
      exact Q.eq_trans (Q.add_congr ha_sum (Q.mul_zero v))
        (Q.eq_trans (Q.add_zero _) (Q.eq_symm (Q.eq_trans hsplit (Q.add_zero _))))
    | succ d2' =>
      simp only [List.length_cons] at h2
      have hih := ih d2' (by omega) hps3
      have htail : v * eval2 ps v t ≈
          sumQ (List.range (d2' + 1)) (fun j =>
            sumQ (List.range (d3 + 1)) (fun k =>
              Q.ofInt (((a :: ps).getD (j + 1) []).getD k 0) * (v ^ (j + 1) * t ^ k))) := by
        refine Q.eq_trans (Q.mul_congr (Q.eq_refl v) hih)
          (Q.eq_trans (Q.eq_symm (sumQ_mul_left _ v _)) (sumQ_congr (fun j _ => ?_)))
        refine Q.eq_trans (Q.eq_symm (sumQ_mul_left _ v _)) (sumQ_congr (fun k _ => ?_))
        simp only [List.getD_cons_succ]
        have s1 := Q.eq_symm (Q.mul_assoc v (Q.ofInt ((ps.getD j []).getD k 0)) (v ^ j * t ^ k))
        have s2 := Q.mul_congr (Q.mul_comm v (Q.ofInt ((ps.getD j []).getD k 0))) (Q.eq_refl (v ^ j * t ^ k))
        have s3 := Q.mul_assoc (Q.ofInt ((ps.getD j []).getD k 0)) v (v ^ j * t ^ k)
        have s4 := Q.mul_congr (Q.eq_refl (Q.ofInt ((ps.getD j []).getD k 0))) (Q.eq_symm (Q.mul_assoc v (v ^ j) (t ^ k)))
        exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 s4))
      exact Q.eq_trans (Q.add_congr ha_sum htail) (Q.eq_symm hsplit)

theorem eval3_eq_sumQ (P : Poly3) (d1 d2 d3 : Nat) (hdeg : degLe3 d1 d2 d3 P = true) (u v t : Q) :
    eval3 P u v t ≈
    sumQ (List.range (d1 + 1)) (fun i =>
      sumQ (List.range (d2 + 1)) (fun j =>
        sumQ (List.range (d3 + 1)) (fun k =>
          Q.ofInt (coeff3 P i j k) * (u ^ i * (v ^ j * t ^ k))))) := by
  have hd1 : P.length ≤ d1 + 1 := by
    unfold degLe3 at hdeg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdeg; exact hdeg.1
  have hd23 : ∀ p2, p2 ∈ P → p2.length ≤ d2 + 1 ∧ ∀ p1, p1 ∈ p2 → p1.length ≤ d3 + 1 := by
    unfold degLe3 at hdeg; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdeg
    exact hdeg.2
  clear hdeg
  induction P generalizing d1 with
  | nil =>
    simp only [eval3]
    have h0 : ∀ i, i ∈ List.range (d1 + 1) →
        sumQ (List.range (d2 + 1)) (fun j =>
          sumQ (List.range (d3 + 1)) (fun k => Q.ofInt (coeff3 [] i j k) * (u ^ i * (v ^ j * t ^ k)))) ≈ 0 := by
      intro i _
      refine Q.eq_trans (sumQ_congr (fun j _ => ?_)) (sumQ_zero _)
      refine Q.eq_trans (sumQ_congr (fun k _ => ?_)) (sumQ_zero _)
      simp only [coeff3, List.getD_nil]; exact Q.zero_mul _
    exact Q.eq_symm (Q.eq_trans (sumQ_congr h0) (sumQ_zero _))
  | cons a ps ih =>
    simp only [eval3]
    have ha := hd23 a (List.mem_cons_self ..)
    have hps := fun p2 hp => hd23 p2 (List.mem_cons_of_mem a hp)
    have ha_sum : eval2 a v t ≈
        sumQ (List.range (d2 + 1)) (fun j =>
          sumQ (List.range (d3 + 1)) (fun k => Q.ofInt (coeff3 (a :: ps) 0 j k) * (u ^ 0 * (v ^ j * t ^ k)))) := by
      refine Q.eq_trans (eval2_eq_sumQ a d2 d3 ha.1 ha.2 v t) (sumQ_congr (fun j _ => sumQ_congr (fun k _ => ?_)))
      simp only [coeff3, List.getD_cons_zero]
      exact Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.one_mul _))
    have hsplit := sumQ_range_succ_left d1 (fun i =>
      sumQ (List.range (d2 + 1)) (fun j =>
        sumQ (List.range (d3 + 1)) (fun k => Q.ofInt (coeff3 (a :: ps) i j k) * (u ^ i * (v ^ j * t ^ k)))))
    cases d1 with
    | zero =>
      simp only [List.length_cons] at hd1
      have hps_nil : ps = [] := by cases ps with | nil => rfl | cons _ _ => simp at hd1
      subst hps_nil
      simp only [eval3, List.range_zero, sumQ_nil] at hsplit ⊢
      exact Q.eq_trans (Q.add_congr ha_sum (Q.mul_zero u))
        (Q.eq_trans (Q.add_zero _) (Q.eq_symm (Q.eq_trans hsplit (Q.add_zero _))))
    | succ d1' =>
      simp only [List.length_cons] at hd1
      have hih := ih d1' (by omega) hps
      have htail : u * eval3 ps u v t ≈
          sumQ (List.range (d1' + 1)) (fun i =>
            sumQ (List.range (d2 + 1)) (fun j =>
              sumQ (List.range (d3 + 1)) (fun k =>
                Q.ofInt (coeff3 (a :: ps) (i + 1) j k) * (u ^ (i + 1) * (v ^ j * t ^ k))))) := by
        refine Q.eq_trans (Q.mul_congr (Q.eq_refl u) hih)
          (Q.eq_trans (Q.eq_symm (sumQ_mul_left _ u _)) (sumQ_congr (fun i _ => ?_)))
        refine Q.eq_trans (Q.eq_symm (sumQ_mul_left _ u _)) (sumQ_congr (fun j _ => ?_))
        refine Q.eq_trans (Q.eq_symm (sumQ_mul_left _ u _)) (sumQ_congr (fun k _ => ?_))
        simp only [coeff3, List.getD_cons_succ]
        have s1 := Q.eq_symm (Q.mul_assoc u (Q.ofInt (coeff3 ps i j k)) (u ^ i * (v ^ j * t ^ k)))
        have s2 := Q.mul_congr (Q.mul_comm u (Q.ofInt (coeff3 ps i j k))) (Q.eq_refl (u ^ i * (v ^ j * t ^ k)))
        have s3 := Q.mul_assoc (Q.ofInt (coeff3 ps i j k)) u (u ^ i * (v ^ j * t ^ k))
        have s4 := Q.mul_congr (Q.eq_refl (Q.ofInt (coeff3 ps i j k))) (Q.eq_symm (Q.mul_assoc u (u ^ i) (v ^ j * t ^ k)))
        exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 s4))
      exact Q.eq_trans (Q.add_congr ha_sum htail) (Q.eq_symm hsplit)

/-- Fast 3-sweep unnormalized 3D Bernstein transform (exact `Int`, zero divisions). -/
def toBern3 (d1 d2 d3 : Nat) (P : Poly3) : List (List (List Int)) :=
  -- Sweep 1: axis t (innermost)
  let s1 := (List.range (d1 + 1)).map (fun i =>
    (List.range (d2 + 1)).map (fun j =>
      toBern1 d3 ((P.getD i []).getD j [])))
  -- Sweep 2: axis v
  let s2 := s1.map (fun mat =>
    (List.range (d2 + 1)).map (fun J =>
      (List.range (d3 + 1)).map (fun K =>
        sumInt (List.range (J + 1)) (fun j =>
          ((mat.getD j []).getD K 0) * (choose (d2 - j) (J - j) : Int)))))
  -- Sweep 3: axis u
  (List.range (d1 + 1)).map (fun I =>
    (List.range (d2 + 1)).map (fun J =>
      (List.range (d3 + 1)).map (fun K =>
        sumInt (List.range (I + 1)) (fun i =>
          (((s2.getD i []).getD J []).getD K 0) * (choose (d1 - i) (I - i) : Int)))))

/-- Check that every unnormalized 3D Bernstein coefficient is `≥ 0`. -/
def allNonneg3 (B : List (List (List Int))) : Bool :=
  B.all (fun m => m.all (fun row => row.all (fun c => decide (0 ≤ c))))

/-- Fundamental 3D Bernstein Positivity Theorem:
    If `degLe3 d1 d2 d3 P = true` and `allNonneg3 (toBern3 d1 d2 d3 P) = true`,
    then `0 ≤ eval3 P u v t` for EVERY `(u, v, t) ∈ [0, 1]³ ∩ ℚ³`. -/
theorem bern3_nonneg_of_allNonneg (P : Poly3) (d1 d2 d3 : Nat)
    (hdeg : degLe3 d1 d2 d3 P = true)
    (hnn : allNonneg3 (toBern3 d1 d2 d3 P) = true)
    (u v t : Q)
    (hu0 : (0 : Q) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : Q) ≤ v) (hv1 : v ≤ 1)
    (ht0 : (0 : Q) ≤ t) (ht1 : t ≤ 1) :
    (0 : Q) ≤ eval3 P u v t := by
  -- Extract degree bounds from degLe3
  have hdeg_parts := hdeg
  unfold degLe3 at hdeg_parts
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdeg_parts
  -- Define the intermediate sweep tables explicitly
  let s1 := (List.range (d1 + 1)).map (fun i =>
    (List.range (d2 + 1)).map (fun j =>
      toBern1 d3 ((P.getD i []).getD j [])))
  let s2 := s1.map (fun mat =>
    (List.range (d2 + 1)).map (fun J =>
      (List.range (d3 + 1)).map (fun K =>
        sumInt (List.range (J + 1)) (fun j =>
          ((mat.getD j []).getD K 0) * (choose (d2 - j) (J - j) : Int)))))
  let s3 := toBern3 d1 d2 d3 P
  -- Step 1: Rewrite eval3 P u v t using eval3_eq_sumQ and apply 1D Bernstein along t
  have hstep1 : eval3 P u v t ≈
      sumQ (List.range (d1 + 1)) (fun i =>
        sumQ (List.range (d2 + 1)) (fun j =>
          sumQ (List.range (d3 + 1)) (fun K =>
            Q.ofInt (((s1.getD i []).getD j []).getD K 0) *
              ((u ^ i * v ^ j) * (t ^ K * (1 - t) ^ (d3 - K)))))) := by
    refine Q.eq_trans (eval3_eq_sumQ P d1 d2 d3 hdeg u v t)
      (sumQ_congr (fun i hi => sumQ_congr (fun j hj => ?_)))
    have hi_lt : i < d1 + 1 := List.mem_range.mp hi
    have hj_lt : j < d2 + 1 := List.mem_range.mp hj
    let p1 := (P.getD i []).getD j []
    have hp1_len : p1.length ≤ d3 + 1 := by
      by_cases hiP : i < P.length
      · have hpi_mem : P[i] ∈ P := List.getElem_mem hiP
        have hpi := hdeg_parts.2 P[i] hpi_mem
        have hget1 : P.getD i [] = P[i] := by simp [List.getD_eq_getElem?_getD, hiP]
        by_cases hjP : j < P[i].length
        · have hpj_mem : P[i][j] ∈ P[i] := List.getElem_mem hjP
          have hget2 : (P[i]).getD j [] = P[i][j] := by simp [List.getD_eq_getElem?_getD, hjP]
          show ((P.getD i []).getD j []).length ≤ d3 + 1
          rw [hget1, hget2]; exact hpi.2 P[i][j] hpj_mem
        · have hget2 : (P[i]).getD j [] = [] := by simp [List.getD_eq_getElem?_getD, hjP]
          show ((P.getD i []).getD j []).length ≤ d3 + 1
          rw [hget1, hget2]; exact Nat.zero_le _
      · have hget1 : P.getD i [] = [] := by simp [List.getD_eq_getElem?_getD, hiP]
        show ((P.getD i []).getD j []).length ≤ d3 + 1
        rw [hget1]; simp
    have hfactor : sumQ (List.range (d3 + 1)) (fun k => Q.ofInt (coeff3 P i j k) * (u ^ i * (v ^ j * t ^ k))) ≈
        (u ^ i * v ^ j) * eval1 p1 t := by
      have e1 := eval1_eq_sumQ p1 d3 hp1_len t
      refine Q.eq_trans (sumQ_congr (fun k _ => ?_)) (Q.eq_trans (sumQ_mul_left _ (u ^ i * v ^ j) _)
        (Q.mul_congr (Q.eq_refl _) (Q.eq_symm e1)))
      show Q.ofInt (p1.getD k 0) * (u ^ i * (v ^ j * t ^ k)) ≈ (u ^ i * v ^ j) * (Q.ofInt (p1.getD k 0) * t ^ k)
      have a1 := Q.mul_congr (Q.eq_refl (Q.ofInt (p1.getD k 0))) (Q.eq_symm (Q.mul_assoc (u ^ i) (v ^ j) (t ^ k)))
      have a2 := Q.eq_symm (Q.mul_assoc (Q.ofInt (p1.getD k 0)) (u ^ i * v ^ j) (t ^ k))
      have a3 := Q.mul_congr (Q.mul_comm (Q.ofInt (p1.getD k 0)) (u ^ i * v ^ j)) (Q.eq_refl (t ^ k))
      have a4 := Q.mul_assoc (u ^ i * v ^ j) (Q.ofInt (p1.getD k 0)) (t ^ k)
      exact Q.eq_trans a1 (Q.eq_trans a2 (Q.eq_trans a3 a4))
    have hbern := eval1_eq_bern1 p1 d3 hp1_len t
    have hback := Q.eq_trans (Q.mul_congr (Q.eq_refl (u ^ i * v ^ j)) hbern)
      (Q.eq_symm (sumQ_mul_left _ (u ^ i * v ^ j) _))
    refine Q.eq_trans hfactor (Q.eq_trans hback (sumQ_congr (fun K _ => ?_)))
    have hs1_eq : (s1.getD i []).getD j [] = toBern1 d3 p1 := by
      simp [s1, p1, List.getD_eq_getElem?_getD, hi_lt, hj_lt]
    rw [hs1_eq]
    have a1 := Q.eq_symm (Q.mul_assoc (u ^ i * v ^ j) (Q.ofInt ((toBern1 d3 p1).getD K 0)) (t ^ K * (1 - t) ^ (d3 - K)))
    have a2 := Q.mul_congr (Q.mul_comm (u ^ i * v ^ j) (Q.ofInt ((toBern1 d3 p1).getD K 0))) (Q.eq_refl (t ^ K * (1 - t) ^ (d3 - K)))
    have a3 := Q.mul_assoc (Q.ofInt ((toBern1 d3 p1).getD K 0)) (u ^ i * v ^ j) (t ^ K * (1 - t) ^ (d3 - K))
    exact Q.eq_trans a1 (Q.eq_trans a2 a3)
  -- Step 2: Swap j and K, then apply 1D Bernstein along v (j → J)
  have hstep2 : sumQ (List.range (d1 + 1)) (fun i =>
        sumQ (List.range (d2 + 1)) (fun j =>
          sumQ (List.range (d3 + 1)) (fun K =>
            Q.ofInt (((s1.getD i []).getD j []).getD K 0) *
              ((u ^ i * v ^ j) * (t ^ K * (1 - t) ^ (d3 - K)))))) ≈
      sumQ (List.range (d1 + 1)) (fun i =>
        sumQ (List.range (d3 + 1)) (fun K =>
          sumQ (List.range (d2 + 1)) (fun J =>
            Q.ofInt (((s2.getD i []).getD J []).getD K 0) *
              ((u ^ i * (t ^ K * (1 - t) ^ (d3 - K))) * (v ^ J * (1 - v) ^ (d2 - J)))))) := by
    refine sumQ_congr (fun i hi => ?_)
    have hi_lt : i < d1 + 1 := List.mem_range.mp hi
    refine Q.eq_trans (sumQ_swap _ _ _) (sumQ_congr (fun K hK => ?_))
    have hK_lt : K < d3 + 1 := List.mem_range.mp hK
    let col : Poly1 := (List.range (d2 + 1)).map (fun j => ((s1.getD i []).getD j []).getD K 0)
    have hcol_len : col.length ≤ d2 + 1 := by simp [col]
    have hfac : sumQ (List.range (d2 + 1)) (fun j =>
        Q.ofInt (((s1.getD i []).getD j []).getD K 0) * ((u ^ i * v ^ j) * (t ^ K * (1 - t) ^ (d3 - K)))) ≈
        (u ^ i * (t ^ K * (1 - t) ^ (d3 - K))) * eval1 col v := by
      have e1 := eval1_eq_sumQ col d2 hcol_len v
      refine Q.eq_trans (sumQ_congr (fun j hj => ?_))
        (Q.eq_trans (sumQ_mul_left _ (u ^ i * (t ^ K * (1 - t) ^ (d3 - K))) _)
          (Q.mul_congr (Q.eq_refl _) (Q.eq_symm e1)))
      have hj_lt : j < d2 + 1 := List.mem_range.mp hj
      have hcol_j : col.getD j 0 = ((s1.getD i []).getD j []).getD K 0 := by
        simp [col, List.getD_eq_getElem?_getD, hj_lt]
      rw [hcol_j]
      let c := Q.ofInt (((s1.getD i []).getD j []).getD K 0)
      let T := t ^ K * (1 - t) ^ (d3 - K)
      -- c * ((u^i * v^j) * T) ≈ (u^i * T) * (c * v^j)
      have a1 := Q.mul_congr (Q.eq_refl c) (Q.mul_assoc (u ^ i) (v ^ j) T)
      have a2 := Q.mul_congr (Q.eq_refl c) (Q.mul_congr (Q.eq_refl (u ^ i)) (Q.mul_comm (v ^ j) T))
      have a3 := Q.mul_congr (Q.eq_refl c) (Q.eq_symm (Q.mul_assoc (u ^ i) T (v ^ j)))
      have a4 := Q.eq_symm (Q.mul_assoc c (u ^ i * T) (v ^ j))
      have a5 := Q.mul_congr (Q.mul_comm c (u ^ i * T)) (Q.eq_refl (v ^ j))
      have a6 := Q.mul_assoc (u ^ i * T) c (v ^ j)
      exact Q.eq_trans a1 (Q.eq_trans a2 (Q.eq_trans a3 (Q.eq_trans a4 (Q.eq_trans a5 a6))))
    have hbern := eval1_eq_bern1 col d2 hcol_len v
    have hback : (u ^ i * (t ^ K * (1 - t) ^ (d3 - K))) * eval1 col v ≈
        sumQ (List.range (d2 + 1)) (fun J =>
          (u ^ i * (t ^ K * (1 - t) ^ (d3 - K))) *
          (Q.ofInt ((toBern1 d2 col).getD J 0) * (v ^ J * (1 - v) ^ (d2 - J)))) :=
      Q.eq_trans (Q.mul_congr (Q.eq_refl _) hbern) (Q.eq_symm (sumQ_mul_left _ _ _))
    refine Q.eq_trans hfac (Q.eq_trans hback (sumQ_congr (fun J hJ => ?_)))
    have hJ_lt : J < d2 + 1 := List.mem_range.mp hJ
    have hs2_eq : ((s2.getD i []).getD J []).getD K 0 = (toBern1 d2 col).getD J 0 := by
      have hs1_len : s1.length = d1 + 1 := by simp [s1]
      have hs2_i : s2.getD i [] = (List.range (d2 + 1)).map (fun J' =>
          (List.range (d3 + 1)).map (fun K' =>
            sumInt (List.range (J' + 1)) (fun j =>
              (((s1.getD i []).getD j []).getD K' 0) * (choose (d2 - j) (J' - j) : Int)))) := by
        simp [s2, List.getD_eq_getElem?_getD, hs1_len, hi_lt]
      rw [hs2_i]
      have hgetJ : (((List.range (d2 + 1)).map (fun J' =>
          (List.range (d3 + 1)).map (fun K' =>
            sumInt (List.range (J' + 1)) (fun j =>
              (((s1.getD i []).getD j []).getD K' 0) * (choose (d2 - j) (J' - j) : Int))))).getD J []).getD K 0 =
          sumInt (List.range (J + 1)) (fun j =>
            (((s1.getD i []).getD j []).getD K 0) * (choose (d2 - j) (J - j) : Int)) := by
        simp [List.getD_eq_getElem?_getD, hJ_lt, hK_lt]
      rw [hgetJ]
      unfold toBern1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hJ_lt, Option.map_some, Option.getD_some]
      -- Match sumInt over range (J + 1)
      have hcongr : ∀ xs : List Nat, (∀ j, j ∈ xs → j < d2 + 1) →
          sumInt xs (fun j => (((s1.getD i []).getD j []).getD K 0) * (choose (d2 - j) (J - j) : Int)) =
          sumInt xs (fun j => col.getD j 0 * (choose (d2 - j) (J - j) : Int)) := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons x xs ihxs =>
          simp only [sumInt_cons]
          have hx : x < d2 + 1 := hxs x (List.mem_cons_self ..)
          have hcx : col.getD x 0 = ((s1.getD i []).getD x []).getD K 0 := by
            simp [col, List.getD_eq_getElem?_getD, hx]
          rw [hcx, ihxs (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
      exact hcongr (List.range (J + 1)) (fun j hj => by have := List.mem_range.mp hj; omega)
    rw [hs2_eq]
    have a1 := Q.eq_symm (Q.mul_assoc (u ^ i * (t ^ K * (1 - t) ^ (d3 - K)))
      (Q.ofInt ((toBern1 d2 col).getD J 0)) (v ^ J * (1 - v) ^ (d2 - J)))
    have a2 := Q.mul_congr (Q.mul_comm (u ^ i * (t ^ K * (1 - t) ^ (d3 - K))) (Q.ofInt ((toBern1 d2 col).getD J 0)))
      (Q.eq_refl (v ^ J * (1 - v) ^ (d2 - J)))
    have a3 := Q.mul_assoc (Q.ofInt ((toBern1 d2 col).getD J 0)) (u ^ i * (t ^ K * (1 - t) ^ (d3 - K))) (v ^ J * (1 - v) ^ (d2 - J))
    exact Q.eq_trans a1 (Q.eq_trans a2 a3)
  -- Step 3: Swap i inside (K, J), then apply 1D Bernstein along u (i → I)
  have hstep3 : sumQ (List.range (d1 + 1)) (fun i =>
        sumQ (List.range (d3 + 1)) (fun K =>
          sumQ (List.range (d2 + 1)) (fun J =>
            Q.ofInt (((s2.getD i []).getD J []).getD K 0) *
              ((u ^ i * (t ^ K * (1 - t) ^ (d3 - K))) * (v ^ J * (1 - v) ^ (d2 - J)))))) ≈
      sumQ (List.range (d3 + 1)) (fun K =>
        sumQ (List.range (d2 + 1)) (fun J =>
          sumQ (List.range (d1 + 1)) (fun I =>
            Q.ofInt (((s3.getD I []).getD J []).getD K 0) *
              (((t ^ K * (1 - t) ^ (d3 - K)) * (v ^ J * (1 - v) ^ (d2 - J))) *
               (u ^ I * (1 - u) ^ (d1 - I)))))) := by
    refine Q.eq_trans (sumQ_swap _ _ _) (sumQ_congr (fun K hK => ?_))
    have hK_lt : K < d3 + 1 := List.mem_range.mp hK
    refine Q.eq_trans (sumQ_swap _ _ _) (sumQ_congr (fun J hJ => ?_))
    have hJ_lt : J < d2 + 1 := List.mem_range.mp hJ
    let col : Poly1 := (List.range (d1 + 1)).map (fun i => ((s2.getD i []).getD J []).getD K 0)
    have hcol_len : col.length ≤ d1 + 1 := by simp [col]
    let VT := (t ^ K * (1 - t) ^ (d3 - K)) * (v ^ J * (1 - v) ^ (d2 - J))
    have hfac : sumQ (List.range (d1 + 1)) (fun i =>
        Q.ofInt (((s2.getD i []).getD J []).getD K 0) *
          ((u ^ i * (t ^ K * (1 - t) ^ (d3 - K))) * (v ^ J * (1 - v) ^ (d2 - J)))) ≈
        VT * eval1 col u := by
      have e1 := eval1_eq_sumQ col d1 hcol_len u
      refine Q.eq_trans (sumQ_congr (fun i hi => ?_))
        (Q.eq_trans (sumQ_mul_left _ VT _) (Q.mul_congr (Q.eq_refl _) (Q.eq_symm e1)))
      have hi_lt : i < d1 + 1 := List.mem_range.mp hi
      have hcol_i : col.getD i 0 = ((s2.getD i []).getD J []).getD K 0 := by
        simp [col, List.getD_eq_getElem?_getD, hi_lt]
      rw [hcol_i]
      let c := Q.ofInt (((s2.getD i []).getD J []).getD K 0)
      have a1 := Q.mul_congr (Q.eq_refl c) (Q.mul_assoc (u ^ i) (t ^ K * (1 - t) ^ (d3 - K)) (v ^ J * (1 - v) ^ (d2 - J)))
      have a2 := Q.mul_congr (Q.eq_refl c) (Q.mul_comm (u ^ i) VT)
      have a3 := Q.eq_symm (Q.mul_assoc c VT (u ^ i))
      have a4 := Q.mul_congr (Q.mul_comm c VT) (Q.eq_refl (u ^ i))
      have a5 := Q.mul_assoc VT c (u ^ i)
      exact Q.eq_trans a1 (Q.eq_trans a2 (Q.eq_trans a3 (Q.eq_trans a4 a5)))
    have hbern := eval1_eq_bern1 col d1 hcol_len u
    have hback := Q.eq_trans (Q.mul_congr (Q.eq_refl VT) hbern) (Q.eq_symm (sumQ_mul_left _ VT _))
    refine Q.eq_trans hfac (Q.eq_trans hback (sumQ_congr (fun I hI => ?_)))
    have hI_lt : I < d1 + 1 := List.mem_range.mp hI
    have hs3_eq : ((s3.getD I []).getD J []).getD K 0 = (toBern1 d1 col).getD I 0 := by
      have hget3 : ((s3.getD I []).getD J []).getD K 0 =
          sumInt (List.range (I + 1)) (fun i =>
            (((s2.getD i []).getD J []).getD K 0) * (choose (d1 - i) (I - i) : Int)) := by
        simp [s3, toBern3, s2, s1, List.getD_eq_getElem?_getD, hI_lt, hJ_lt, hK_lt]
      rw [hget3]
      unfold toBern1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hI_lt, Option.map_some, Option.getD_some]
      have hcongr : ∀ xs : List Nat, (∀ i, i ∈ xs → i < d1 + 1) →
          sumInt xs (fun i => (((s2.getD i []).getD J []).getD K 0) * (choose (d1 - i) (I - i) : Int)) =
          sumInt xs (fun i => col.getD i 0 * (choose (d1 - i) (I - i) : Int)) := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons x xs ihxs =>
          simp only [sumInt_cons]
          have hx : x < d1 + 1 := hxs x (List.mem_cons_self ..)
          have hcx : col.getD x 0 = ((s2.getD x []).getD J []).getD K 0 := by
            simp [col, List.getD_eq_getElem?_getD, hx]
          rw [hcx, ihxs (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
      exact hcongr (List.range (I + 1)) (fun i hi => by have := List.mem_range.mp hi; omega)
    rw [hs3_eq]
    have a1 := Q.eq_symm (Q.mul_assoc VT (Q.ofInt ((toBern1 d1 col).getD I 0)) (u ^ I * (1 - u) ^ (d1 - I)))
    have a2 := Q.mul_congr (Q.mul_comm VT (Q.ofInt ((toBern1 d1 col).getD I 0))) (Q.eq_refl (u ^ I * (1 - u) ^ (d1 - I)))
    have a3 := Q.mul_assoc (Q.ofInt ((toBern1 d1 col).getD I 0)) VT (u ^ I * (1 - u) ^ (d1 - I))
    exact Q.eq_trans a1 (Q.eq_trans a2 a3)
  -- Step 4: Every term in the final triple sum is ≥ 0.
  have h1u : (0 : Q) ≤ 1 - u := (Q.sub_nonneg_iff 1 u).mpr hu1
  have h1v : (0 : Q) ≤ 1 - v := (Q.sub_nonneg_iff 1 v).mpr hv1
  have h1t : (0 : Q) ≤ 1 - t := (Q.sub_nonneg_iff 1 t).mpr ht1
  have hnn_all : ∀ I J K, I < d1 + 1 → J < d2 + 1 → K < d3 + 1 →
      0 ≤ ((s3.getD I []).getD J []).getD K 0 := by
    intro I J K hI hJ hK
    unfold allNonneg3 at hnn
    simp only [List.all_eq_true, decide_eq_true_eq] at hnn
    have hs3_len : s3.length = d1 + 1 := by simp [s3, toBern3]
    have hI_mem : s3[I]'(by omega) ∈ s3 := List.getElem_mem (by omega)
    have hJ_len : (s3[I]'(by omega)).length = d2 + 1 := by simp [s3, toBern3]
    have hJ_mem : (s3[I]'(by omega))[J]'(by omega) ∈ s3[I]'(by omega) := List.getElem_mem (by omega)
    have hK_len : ((s3[I]'(by omega))[J]'(by omega)).length = d3 + 1 := by simp [s3, toBern3]
    have hK_mem : ((s3[I]'(by omega))[J]'(by omega))[K]'(by omega) ∈ (s3[I]'(by omega))[J]'(by omega) :=
      List.getElem_mem (by omega)
    have hget : ((s3.getD I []).getD J []).getD K 0 =
        ((s3[I]'(by omega))[J]'(by omega))[K]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, hs3_len, hJ_len, hK_len, hI, hJ, hK]
    rw [hget]
    exact hnn _ hI_mem _ hJ_mem _ hK_mem
  have htriple_nn : (0 : Q) ≤
      sumQ (List.range (d3 + 1)) (fun K =>
        sumQ (List.range (d2 + 1)) (fun J =>
          sumQ (List.range (d1 + 1)) (fun I =>
            Q.ofInt (((s3.getD I []).getD J []).getD K 0) *
              (((t ^ K * (1 - t) ^ (d3 - K)) * (v ^ J * (1 - v) ^ (d2 - J))) *
               (u ^ I * (1 - u) ^ (d1 - I)))))) := by
    refine sumQ_nonneg (fun K hK => sumQ_nonneg (fun J hJ => sumQ_nonneg (fun I hI => ?_)))
    have hc : (0 : Q) ≤ Q.ofInt (((s3.getD I []).getD J []).getD K 0) :=
      Q.ofInt_le_ofInt (hnn_all I J K (List.mem_range.mp hI) (List.mem_range.mp hJ) (List.mem_range.mp hK))
    exact Q.mul_nonneg hc
      (Q.mul_nonneg
        (Q.mul_nonneg (Q.mul_nonneg (Q.pow_nonneg ht0 K) (Q.pow_nonneg h1t (d3 - K)))
                      (Q.mul_nonneg (Q.pow_nonneg hv0 J) (Q.pow_nonneg h1v (d2 - J))))
        (Q.mul_nonneg (Q.pow_nonneg hu0 I) (Q.pow_nonneg h1u (d1 - I))))
  exact Q.le_congr (Q.eq_refl 0) (Q.eq_symm (Q.eq_trans hstep1 (Q.eq_trans hstep2 hstep3))) htriple_nn

/-! ## 3D Subbox Affine Substitution & Dyadic `BoxTree` Cover Engine -/

/-- Exact rational interval `[lo / den, hi / den]`. -/
structure Ival where
  lo : Nat
  hi : Nat
  den : Nat

/-- Exact 3D rational box. -/
structure Box3 where
  u : Ival
  v : Ival
  t : Ival

def unitBox : Box3 := ⟨⟨0, 1, 1⟩, ⟨0, 1, 1⟩, ⟨0, 1, 1⟩⟩

/-- Point membership in a 1D interval (cleared denominators). -/
def Ival.mem (iv : Ival) (x : Q) : Prop :=
  0 < iv.den ∧ Q.frac (iv.lo : Int) iv.den ≤ x ∧ x ≤ Q.frac (iv.hi : Int) iv.den

/-- Point membership in a 3D box. -/
def Box3.mem (b : Box3) (u v t : Q) : Prop :=
  b.u.mem u ∧ b.v.mem v ∧ b.t.mem t

/-- Apply 3D subbox affine substitution `subboxPoly3 d1 d2 d3 b P`:
    evaluates to `su^d1 * sv^d2 * st^d3 * P(u_lin, v_lin, t_lin)`. -/
def subboxPoly3 (d1 d2 d3 : Nat) (b : Box3) (P : Poly3) : Poly3 :=
  let uLin : Poly3 := p3Add (p3Const (b.u.lo : Int)) (p3Scale ((b.u.hi : Int) - (b.u.lo : Int)) p3VarU)
  let vLin : Poly3 := p3Add (p3Const (b.v.lo : Int)) (p3Scale ((b.v.hi : Int) - (b.v.lo : Int)) p3VarV)
  let tLin : Poly3 := p3Add (p3Const (b.t.lo : Int)) (p3Scale ((b.t.hi : Int) - (b.t.lo : Int)) p3VarT)
  -- Precompute powers along each axis
  let uPows := (List.range (d1 + 1)).map (fun i =>
    p3Scale ((b.u.den ^ (d1 - i) : Nat) : Int) (p3Pow uLin i))
  let vPows := (List.range (d2 + 1)).map (fun j =>
    p3Scale ((b.v.den ^ (d2 - j) : Nat) : Int) (p3Pow vLin j))
  let tPows := (List.range (d3 + 1)).map (fun k =>
    p3Scale ((b.t.den ^ (d3 - k) : Nat) : Int) (p3Pow tLin k))
  -- Accumulate ∑_{i,j,k} coeff3 P i j k * uPows[i] * vPows[j] * tPows[k]
  (List.range (d1 + 1)).foldr (fun i acc1 =>
    let ui := uPows.getD i []
    let sliceI := (List.range (d2 + 1)).foldr (fun j acc2 =>
      let vj := vPows.getD j []
      let sliceIJ := (List.range (d3 + 1)).foldr (fun k acc3 =>
        let c := coeff3 P i j k
        if c = 0 then acc3
        else p3Add (p3Scale c (tPows.getD k [])) acc3) []
      if sliceIJ.isEmpty then acc2
      else p3Add (p3Mul vj sliceIJ) acc2) []
    if sliceI.isEmpty then acc1
    else p3Add (p3Mul ui sliceI) acc1) []

theorem eval3_subboxPoly3 (d1 d2 d3 : Nat) (b : Box3)
    (hu_den : 0 < b.u.den) (hv_den : 0 < b.v.den) (ht_den : 0 < b.t.den)
    (P : Poly3) (hdeg : degLe3 d1 d2 d3 P = true) (uh vh th : Q) :
    let u := Q.divNat (Q.ofNat b.u.lo + (Q.ofNat b.u.hi - Q.ofNat b.u.lo) * uh) b.u.den hu_den
    let v := Q.divNat (Q.ofNat b.v.lo + (Q.ofNat b.v.hi - Q.ofNat b.v.lo) * vh) b.v.den hv_den
    let t := Q.divNat (Q.ofNat b.t.lo + (Q.ofNat b.t.hi - Q.ofNat b.t.lo) * th) b.t.den ht_den
    eval3 (subboxPoly3 d1 d2 d3 b P) uh vh th ≈
    ((Q.ofNat b.u.den) ^ d1 * ((Q.ofNat b.v.den) ^ d2 * (Q.ofNat b.t.den) ^ d3)) * eval3 P u v t := by
  intro u v t
  let uLin : Poly3 := p3Add (p3Const (b.u.lo : Int)) (p3Scale ((b.u.hi : Int) - (b.u.lo : Int)) p3VarU)
  let vLin : Poly3 := p3Add (p3Const (b.v.lo : Int)) (p3Scale ((b.v.hi : Int) - (b.v.lo : Int)) p3VarV)
  let tLin : Poly3 := p3Add (p3Const (b.t.lo : Int)) (p3Scale ((b.t.hi : Int) - (b.t.lo : Int)) p3VarT)
  have hpow_nat : ∀ (den k : Nat), Q.ofInt ((den ^ k : Nat) : Int) ≈ (Q.ofNat den) ^ k := by
    intro den k; induction k with
    | zero => exact Q.eq_refl 1
    | succ k ih =>
      rw [Nat.pow_succ]
      exact Q.eq_trans (Q.ofNat_mul (den ^ k) den)
        (Q.eq_trans (Q.mul_comm _ _) (Q.mul_congr (Q.eq_refl _) ih))
  have hlin_gen : ∀ (lo hi den : Nat) (hden : 0 < den) (varP : Poly3) (xh : Q),
      eval3 varP uh vh th ≈ xh →
      eval3 (p3Add (p3Const (lo : Int)) (p3Scale ((hi : Int) - (lo : Int)) varP)) uh vh th ≈
      Q.divNat (Q.ofNat lo + (Q.ofNat hi - Q.ofNat lo) * xh) den hden * Q.ofNat den := by
    intro lo hi den hden varP xh hvar
    have h1 := eval3_add (p3Const (lo : Int)) (p3Scale ((hi : Int) - (lo : Int)) varP) uh vh th
    have h2 := eval3_const (lo : Int) uh vh th
    have h3 := Q.eq_trans (eval3_scale ((hi : Int) - (lo : Int)) varP uh vh th)
      (Q.mul_congr (Q.ofInt_sub hi lo) hvar)
    exact Q.eq_trans h1 (Q.eq_trans (Q.add_congr h2 h3) (Q.eq_symm (Q.divNat_mul_cancel _ den hden)))
  have hpow_scaled : ∀ (d den i : Nat) (hden : 0 < den) (lin : Poly3) (x : Q),
      i ≤ d → eval3 lin uh vh th ≈ x * Q.ofNat den →
      eval3 (p3Scale ((den ^ (d - i) : Nat) : Int) (p3Pow lin i)) uh vh th ≈
      (Q.ofNat den) ^ d * x ^ i := by
    intro d den i hden lin x hid hlin
    have s1 := eval3_scale ((den ^ (d - i) : Nat) : Int) (p3Pow lin i) uh vh th
    have s2 := Q.eq_trans (eval3_pow lin i uh vh th) (Q.eq_trans (Q.pow_congr hlin i) (Q_mul_pow x (Q.ofNat den) i))
    have hden_split : (Q.ofNat den) ^ (d - i) * (Q.ofNat den) ^ i ≈ (Q.ofNat den) ^ d := by
      have := Q.eq_symm (Q_pow_add (Q.ofNat den) (d - i) i)
      have hsum : d - i + i = d := by omega
      rw [hsum] at this; exact this
    have s3 : (Q.ofNat den) ^ (d - i) * (x ^ i * (Q.ofNat den) ^ i) ≈ (Q.ofNat den) ^ d * x ^ i := by
      have a1 := Q.mul_congr (Q.eq_refl ((Q.ofNat den) ^ (d - i))) (Q.mul_comm (x ^ i) ((Q.ofNat den) ^ i))
      have a2 := Q.eq_symm (Q.mul_assoc ((Q.ofNat den) ^ (d - i)) ((Q.ofNat den) ^ i) (x ^ i))
      exact Q.eq_trans a1 (Q.eq_trans a2 (Q.mul_congr hden_split (Q.eq_refl _)))
    exact Q.eq_trans s1 (Q.eq_trans (Q.mul_congr (hpow_nat den (d - i)) s2) s3)
  have huL := hlin_gen b.u.lo b.u.hi b.u.den hu_den p3VarU uh (eval3_varU uh vh th)
  have hvL := hlin_gen b.v.lo b.v.hi b.v.den hv_den p3VarV vh (eval3_varV uh vh th)
  have htL := hlin_gen b.t.lo b.t.hi b.t.den ht_den p3VarT th (eval3_varT uh vh th)
  let uPows := (List.range (d1 + 1)).map (fun i => p3Scale ((b.u.den ^ (d1 - i) : Nat) : Int) (p3Pow uLin i))
  let vPows := (List.range (d2 + 1)).map (fun j => p3Scale ((b.v.den ^ (d2 - j) : Nat) : Int) (p3Pow vLin j))
  let tPows := (List.range (d3 + 1)).map (fun k => p3Scale ((b.t.den ^ (d3 - k) : Nat) : Int) (p3Pow tLin k))
  -- Fold helper: eval3 of foldr adding (if cond then acc else p3Add term acc)
  have hfold_sum : ∀ (xs : List Nat) (f : Nat → Poly3),
      eval3 (xs.foldr (fun idx acc => let p := f idx; if p.isEmpty then acc else p3Add p acc) []) uh vh th ≈
      sumQ xs (fun idx => eval3 (f idx) uh vh th) := by
    intro xs f
    induction xs with
    | nil => exact Q.eq_refl 0
    | cons x xs ih =>
      simp only [List.foldr_cons, sumQ_cons]
      cases hfx : f x with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, eval3]
        exact Q.eq_trans ih (Q.eq_symm (Q.zero_add _))
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rw [← hfx]
        exact Q.eq_trans (eval3_add (f x) _ uh vh th) (Q.add_congr (Q.eq_refl _) ih)
  have hfold_k : ∀ (i j : Nat) (xs : List Nat),
      eval3 (xs.foldr (fun k acc3 => let c := coeff3 P i j k; if c = 0 then acc3 else p3Add (p3Scale c (tPows.getD k [])) acc3) []) uh vh th ≈
      sumQ xs (fun k => Q.ofInt (coeff3 P i j k) * eval3 (tPows.getD k []) uh vh th) := by
    intro i j xs
    induction xs with
    | nil => exact Q.eq_refl 0
    | cons k ks ih =>
      simp only [List.foldr_cons, sumQ_cons]
      by_cases hc : coeff3 P i j k = 0
      · simp only [hc, ↓reduceIte]
        exact Q.eq_trans ih (Q.eq_symm (Q.eq_trans (Q.add_congr (Q.zero_mul _) (Q.eq_refl _)) (Q.zero_add _)))
      · simp only [hc, ↓reduceIte]
        exact Q.eq_trans (eval3_add _ _ uh vh th) (Q.add_congr (eval3_scale _ _ uh vh th) ih)
  -- Relate the outer foldr to sumQ over i, j, k
  have houter : eval3 (subboxPoly3 d1 d2 d3 b P) uh vh th ≈
      sumQ (List.range (d1 + 1)) (fun i =>
        sumQ (List.range (d2 + 1)) (fun j =>
          sumQ (List.range (d3 + 1)) (fun k =>
            ((Q.ofNat b.u.den) ^ d1 * ((Q.ofNat b.v.den) ^ d2 * (Q.ofNat b.t.den) ^ d3)) *
            (Q.ofInt (coeff3 P i j k) * (u ^ i * (v ^ j * t ^ k)))))) := by
    have hf1 : ∀ (xs : List Nat) (g : Nat → Poly3) (mulP : Nat → Poly3),
        eval3 (xs.foldr (fun idx acc => let s := g idx; if s.isEmpty then acc else p3Add (p3Mul (mulP idx) s) acc) []) uh vh th ≈
        sumQ xs (fun idx => eval3 (mulP idx) uh vh th * eval3 (g idx) uh vh th) := by
      intro xs g mulP
      induction xs with
      | nil => exact Q.eq_refl 0
      | cons idx idxs ih =>
        simp only [List.foldr_cons, sumQ_cons]
        cases hgx : g idx with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, eval3]
          exact Q.eq_trans ih (Q.eq_symm (Q.eq_trans (Q.add_congr (Q.mul_zero _) (Q.eq_refl _)) (Q.zero_add _)))
        | cons hd tl =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          rw [← hgx]
          exact Q.eq_trans (eval3_add _ _ uh vh th) (Q.add_congr (eval3_mul _ _ uh vh th) ih)
    have stepA := hf1 (List.range (d1 + 1))
      (fun i => (List.range (d2 + 1)).foldr (fun j acc2 =>
        let vj := vPows.getD j []
        let sliceIJ := (List.range (d3 + 1)).foldr (fun k acc3 =>
          let c := coeff3 P i j k
          if c = 0 then acc3 else p3Add (p3Scale c (tPows.getD k [])) acc3) []
        if sliceIJ.isEmpty then acc2 else p3Add (p3Mul vj sliceIJ) acc2) [])
      (fun i => uPows.getD i [])
    refine Q.eq_trans stepA (sumQ_congr (fun i hi => ?_))
    have hi_lt : i < d1 + 1 := List.mem_range.mp hi
    have hu_i : eval3 (uPows.getD i []) uh vh th ≈ (Q.ofNat b.u.den) ^ d1 * u ^ i := by
      have hget : uPows.getD i [] = p3Scale ((b.u.den ^ (d1 - i) : Nat) : Int) (p3Pow uLin i) := by
        simp [uPows, List.getD_eq_getElem?_getD, hi_lt]
      rw [hget]; exact hpow_scaled d1 b.u.den i hu_den uLin u (by omega) huL
    have stepB := hf1 (List.range (d2 + 1))
      (fun j => (List.range (d3 + 1)).foldr (fun k acc3 =>
        let c := coeff3 P i j k
        if c = 0 then acc3 else p3Add (p3Scale c (tPows.getD k [])) acc3) [])
      (fun j => vPows.getD j [])
    refine Q.eq_trans (Q.mul_congr hu_i stepB)
      (Q.eq_trans (Q.eq_symm (sumQ_mul_left _ _ _)) (sumQ_congr (fun j hj => ?_)))
    have hj_lt : j < d2 + 1 := List.mem_range.mp hj
    have hv_j : eval3 (vPows.getD j []) uh vh th ≈ (Q.ofNat b.v.den) ^ d2 * v ^ j := by
      have hget : vPows.getD j [] = p3Scale ((b.v.den ^ (d2 - j) : Nat) : Int) (p3Pow vLin j) := by
        simp [vPows, List.getD_eq_getElem?_getD, hj_lt]
      rw [hget]; exact hpow_scaled d2 b.v.den j hv_den vLin v (by omega) hvL
    have stepC := hfold_k i j (List.range (d3 + 1))
    refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_congr hv_j stepC))
      (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (sumQ_mul_left _ _ _)))
        (Q.eq_trans (Q.eq_symm (sumQ_mul_left _ _ _)) (sumQ_congr (fun k hk => ?_))))
    have hk_lt : k < d3 + 1 := List.mem_range.mp hk
    have ht_k : eval3 (tPows.getD k []) uh vh th ≈ (Q.ofNat b.t.den) ^ d3 * t ^ k := by
      have hget : tPows.getD k [] = p3Scale ((b.t.den ^ (d3 - k) : Nat) : Int) (p3Pow tLin k) := by
        simp [tPows, List.getD_eq_getElem?_getD, hk_lt]
      rw [hget]; exact hpow_scaled d3 b.t.den k ht_den tLin t (by omega) htL
    refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) ht_k))) ?_
    -- Rearrange (Du * ui) * ((Dv * vj) * (c * (Dt * tk))) ≈ (Du * (Dv * Dt)) * (c * (ui * (vj * tk)))
    let Du := (Q.ofNat b.u.den) ^ d1
    let Dv := (Q.ofNat b.v.den) ^ d2
    let Dt := (Q.ofNat b.t.den) ^ d3
    let c := Q.ofInt (coeff3 P i j k)
    let ui := u ^ i
    let vj := v ^ j
    let tk := t ^ k
    show (Du * ui) * ((Dv * vj) * (c * (Dt * tk))) ≈ (Du * (Dv * Dt)) * (c * (ui * (vj * tk)))
    -- Push all denominators via cleared-denominator ac_rfl.
    show (Du.num * ui.num * (Dv.num * vj.num * (c.num * (Dt.num * tk.num)))) *
         (((Du.den * (Dv.den * Dt.den)) * (c.den * (ui.den * (vj.den * tk.den))) : Nat) : Int) =
         (Du.num * (Dv.num * Dt.num) * (c.num * (ui.num * (vj.num * tk.num)))) *
         (((Du.den * ui.den) * ((Dv.den * vj.den) * (c.den * (Dt.den * tk.den))) : Nat) : Int)
    simp only [Int.natCast_mul]; ac_rfl
  -- Factor out the scale constant from the triple sum and match eval3_eq_sumQ
  have hfac_out : sumQ (List.range (d1 + 1)) (fun i =>
      sumQ (List.range (d2 + 1)) (fun j =>
        sumQ (List.range (d3 + 1)) (fun k =>
          ((Q.ofNat b.u.den) ^ d1 * ((Q.ofNat b.v.den) ^ d2 * (Q.ofNat b.t.den) ^ d3)) *
          (Q.ofInt (coeff3 P i j k) * (u ^ i * (v ^ j * t ^ k)))))) ≈
      ((Q.ofNat b.u.den) ^ d1 * ((Q.ofNat b.v.den) ^ d2 * (Q.ofNat b.t.den) ^ d3)) * eval3 P u v t := by
    let S := (Q.ofNat b.u.den) ^ d1 * ((Q.ofNat b.v.den) ^ d2 * (Q.ofNat b.t.den) ^ d3)
    have s1 : sumQ (List.range (d1 + 1)) (fun i =>
        sumQ (List.range (d2 + 1)) (fun j =>
          sumQ (List.range (d3 + 1)) (fun k => S * (Q.ofInt (coeff3 P i j k) * (u ^ i * (v ^ j * t ^ k)))))) ≈
        S * sumQ (List.range (d1 + 1)) (fun i =>
          sumQ (List.range (d2 + 1)) (fun j =>
            sumQ (List.range (d3 + 1)) (fun k => Q.ofInt (coeff3 P i j k) * (u ^ i * (v ^ j * t ^ k))))) := by
      refine Q.eq_trans (sumQ_congr (fun i _ => ?_)) (sumQ_mul_left _ S _)
      refine Q.eq_trans (sumQ_congr (fun j _ => sumQ_mul_left _ S _)) (sumQ_mul_left _ S _)
    exact Q.eq_trans s1 (Q.mul_congr (Q.eq_refl S) (Q.eq_symm (eval3_eq_sumQ P d1 d2 d3 hdeg u v t)))
  exact Q.eq_trans houter hfac_out

/-- Coordinate axis for binary dyadic splitting. -/
inductive Axis where | u | v | t

/-- Binary dyadic split tree certifying a 3D polynomial on `[0, 1]³`. -/
inductive BoxTree where
  | leaf (d1 d2 d3 : Nat)
  | split (ax : Axis) (midNum midDen : Nat) (left right : BoxTree)

/-- Split an interval `iv` at `midNum / midDen`, returning `some (left, right)` if valid. -/
def splitIval (iv : Ival) (midNum midDen : Nat) : Option (Ival × Ival) :=
  let d' := Nat.max iv.den midDen
  if d' > 0 && iv.den > 0 && midDen > 0 && d' % iv.den == 0 && d' % midDen == 0 then
    let lo' := iv.lo * (d' / iv.den)
    let hi' := iv.hi * (d' / iv.den)
    let mid' := midNum * (d' / midDen)
    if lo' < mid' && mid' < hi' then
      some (⟨lo', mid', d'⟩, ⟨mid', hi', d'⟩)
    else none
  else none

/-- Check a single leaf box with unnormalized 3D Bernstein positivity. -/
def checkLeaf (P : Poly3) (b : Box3) (d1 d2 d3 : Nat) : Bool :=
  decide (0 < b.u.den ∧ b.u.lo < b.u.hi) &&
  decide (0 < b.v.den ∧ b.v.lo < b.v.hi) &&
  decide (0 < b.t.den ∧ b.t.lo < b.t.hi) &&
  degLe3 d1 d2 d3 P &&
  let sub := subboxPoly3 d1 d2 d3 b P
  degLe3 d1 d2 d3 sub &&
  allNonneg3 (toBern3 d1 d2 d3 sub)

/-- Recursively verify an entire `BoxTree` partition on `b`. -/
def checkTree (P : Poly3) (b : Box3) : BoxTree → Bool
  | .leaf d1 d2 d3 => checkLeaf P b d1 d2 d3
  | .split ax m dm l r =>
    match ax with
    | .u => match splitIval b.u m dm with
            | some (uL, uR) => checkTree P ⟨uL, b.v, b.t⟩ l && checkTree P ⟨uR, b.v, b.t⟩ r
            | none => false
    | .v => match splitIval b.v m dm with
            | some (vL, vR) => checkTree P ⟨b.u, vL, b.t⟩ l && checkTree P ⟨b.u, vR, b.t⟩ r
            | none => false
    | .t => match splitIval b.t m dm with
            | some (tL, tR) => checkTree P ⟨b.u, b.v, tL⟩ l && checkTree P ⟨b.u, b.v, tR⟩ r
            | none => false

/-- Count leaf boxes in a `BoxTree`. -/
def BoxTree.leafCount : BoxTree → Nat
  | .leaf _ _ _ => 1
  | .split _ _ _ l r => l.leafCount + r.leafCount

theorem ival_rescale_eq {a den d' : Nat} (hd : 0 < den) (hd' : 0 < d') (hdiv : d' % den = 0) :
    Q.frac ((a * (d' / den) : Nat) : Int) d' ≈ Q.frac (a : Int) den := by
  unfold Q.frac
  simp only [hd, hd', ↓reduceDIte]
  show ((a * (d' / den) : Nat) : Int) * (den : Int) = (a : Int) * (d' : Int)
  have hmul : d' / den * den = d' := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
  have hnat : a * (d' / den) * den = a * d' := by rw [Nat.mul_assoc, hmul]
  have := congrArg (fun n : Nat => (n : Int)) hnat
  simpa only [Int.natCast_mul] using this

theorem splitIval_covers {iv ivL ivR : Ival} {m dm : Nat} {x : Q}
    (hsp : splitIval iv m dm = some (ivL, ivR)) (hmem : iv.mem x) :
    ivL.mem x ∨ ivR.mem x := by
  unfold splitIval at hsp
  dsimp only at hsp
  split at hsp
  · rename_i hcond
    split at hsp
    · rename_i hord
      simp only [Option.some.injEq, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond hord
      rcases hcond with ⟨⟨⟨⟨hd', hden⟩, hdm⟩, hdiv1⟩, hdiv2⟩
      have hlo_eq := ival_rescale_eq (a := iv.lo) hden hd' hdiv1
      have hhi_eq := ival_rescale_eq (a := iv.hi) hden hd' hdiv1
      rcases Q.le_total x (Q.frac ((m * (Nat.max iv.den dm / dm) : Nat) : Int) (Nat.max iv.den dm)) with hl | hr
      · exact Or.inl ⟨hd', Q.le_congr (Q.eq_symm hlo_eq) (Q.eq_refl x) hmem.2.1, hl⟩
      · exact Or.inr ⟨hd', hr, Q.le_congr (Q.eq_refl x) (Q.eq_symm hhi_eq) hmem.2.2⟩
    · cases hsp
  · cases hsp

theorem checkLeaf_sound {P : Poly3} {b : Box3} {d1 d2 d3 : Nat}
    (hok : checkLeaf P b d1 d2 d3 = true)
    {u v t : Q} (hmem : b.mem u v t) :
    (0 : Q) ≤ eval3 P u v t := by
  unfold checkLeaf at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hu_den : 0 < b.u.den := hok.1.1.1.1.1
  have hu_lt : b.u.lo < b.u.hi := hok.1.1.1.1.2
  have hv_den : 0 < b.v.den := hok.1.1.1.2.1
  have hv_lt : b.v.lo < b.v.hi := hok.1.1.1.2.2
  have ht_den : 0 < b.t.den := hok.1.1.2.1
  have ht_lt : b.t.lo < b.t.hi := hok.1.1.2.2
  have hdegP : degLe3 d1 d2 d3 P = true := hok.1.2
  have hdegSub : degLe3 d1 d2 d3 (subboxPoly3 d1 d2 d3 b P) = true := hok.2.1
  have hnn : allNonneg3 (toBern3 d1 d2 d3 (subboxPoly3 d1 d2 d3 b P)) = true := hok.2.2
  -- Construct local coordinates uh, vh, th ∈ [0, 1]
  have coord : ∀ (iv : Ival) (x : Q) (hden : 0 < iv.den), iv.lo < iv.hi → iv.mem x →
      ∃ xh : Q, (0 : Q) ≤ xh ∧ xh ≤ 1 ∧
        Q.divNat (Q.ofNat iv.lo + (Q.ofNat iv.hi - Q.ofNat iv.lo) * xh) iv.den hden ≈ x := by
    intro iv x hden hlt hm
    have hdiff_pos : 0 < (Q.ofNat iv.hi - Q.ofNat iv.lo).num := by
      change 0 < (iv.hi : Int) * 1 - (iv.lo : Int) * 1; omega
    let num := x * Q.ofNat iv.den - Q.ofNat iv.lo
    let denQ := Q.ofNat iv.hi - Q.ofNat iv.lo
    let xh := Q.divPos num denQ hdiff_pos
    have hmul_eq : denQ * xh ≈ num := Q.mul_divPos_cancel num denQ hdiff_pos
    have hlo_le : Q.ofNat iv.lo ≤ x * Q.ofNat iv.den := by
      have h1 := hm.2.1
      unfold Q.frac at h1; simp only [hden, ↓reduceDIte] at h1
      have hm1 := Q.mul_le_mul_of_nonneg_right (Q.ofNat_nonneg iv.den) h1
      have hcan : Q.mk' (iv.lo : Int) iv.den hden * Q.ofNat iv.den ≈ Q.ofNat iv.lo := by
        show ((iv.lo : Int) * (iv.den : Int)) * 1 = (iv.lo : Int) * ((iv.den * 1 : Nat) : Int)
        simp
      exact Q.le_congr hcan (Q.eq_refl _) hm1
    have hle_hi : x * Q.ofNat iv.den ≤ Q.ofNat iv.hi := by
      have h2 := hm.2.2
      unfold Q.frac at h2; simp only [hden, ↓reduceDIte] at h2
      have hm2 := Q.mul_le_mul_of_nonneg_right (Q.ofNat_nonneg iv.den) h2
      have hcan : Q.mk' (iv.hi : Int) iv.den hden * Q.ofNat iv.den ≈ Q.ofNat iv.hi := by
        show ((iv.hi : Int) * (iv.den : Int)) * 1 = (iv.hi : Int) * ((iv.den * 1 : Nat) : Int)
        simp
      exact Q.le_congr (Q.eq_refl _) hcan hm2
    have hdenQ_pos : (0 : Q) < denQ := (Q.pos_iff denQ).mpr hdiff_pos
    have hxh0 : (0 : Q) ≤ xh := by
      apply Q.le_of_mul_pos_left hdenQ_pos
      exact Q.le_congr (Q.eq_symm (Q.mul_zero denQ)) (Q.eq_symm hmul_eq) ((Q.sub_nonneg_iff _ _).mpr hlo_le)
    have hxh1 : xh ≤ 1 := by
      apply Q.le_of_mul_pos_left hdenQ_pos
      exact Q.le_congr (Q.eq_symm hmul_eq) (Q.eq_symm (Q.mul_one denQ)) (Q.sub_le_sub hle_hi (Q.le_refl _))
    have hrec : Q.divNat (Q.ofNat iv.lo + denQ * xh) iv.den hden ≈ x := by
      have htop : Q.ofNat iv.lo + denQ * xh ≈ x * Q.ofNat iv.den := by
        have s1 := Q.add_congr (Q.eq_refl (Q.ofNat iv.lo)) hmul_eq
        have s2 := Q.eq_trans (Q.add_comm (Q.ofNat iv.lo) num) (Q.sub_add_cancel (x * Q.ofNat iv.den) (Q.ofNat iv.lo))
        exact Q.eq_trans s1 s2
      have hd_pos : (0 : Q) < Q.ofNat iv.den := Q.ofNat_pos hden
      have hmul_both : Q.divNat (Q.ofNat iv.lo + denQ * xh) iv.den hden * Q.ofNat iv.den ≈ x * Q.ofNat iv.den :=
        Q.eq_trans (Q.divNat_mul_cancel _ iv.den hden) htop
      exact Q.eq_of_le_of_le
        (Q.le_of_mul_pos_left hd_pos (Q.le_congr (Q.mul_comm _ _) (Q.mul_comm _ _) (Q.le_of_eq hmul_both)))
        (Q.le_of_mul_pos_left hd_pos (Q.le_congr (Q.mul_comm _ _) (Q.mul_comm _ _) (Q.le_of_eq (Q.eq_symm hmul_both))))
    exact ⟨xh, hxh0, hxh1, hrec⟩
  rcases coord b.u u hu_den hu_lt hmem.1 with ⟨uh, huh0, huh1, hu_eq⟩
  rcases coord b.v v hv_den hv_lt hmem.2.1 with ⟨vh, hvh0, hvh1, hv_eq⟩
  rcases coord b.t t ht_den ht_lt hmem.2.2 with ⟨th, hth0, hth1, ht_eq⟩
  have hbern := bern3_nonneg_of_allNonneg (subboxPoly3 d1 d2 d3 b P) d1 d2 d3 hdegSub hnn
    uh vh th huh0 huh1 hvh0 hvh1 hth0 hth1
  have hsub := eval3_subboxPoly3 d1 d2 d3 b hu_den hv_den ht_den P hdegP uh vh th
  -- Congruence of eval3 under Q.eq
  have heval1_congr : ∀ (p : Poly1) {x x' : Q}, x ≈ x' → eval1 p x ≈ eval1 p x' := by
    intro p x x' hx; induction p with
    | nil => exact Q.eq_refl 0
    | cons c cs ih => exact Q.add_congr (Q.eq_refl _) (Q.mul_congr hx ih)
  have heval2_congr : ∀ (p : Poly2) {y y' z z' : Q}, y ≈ y' → z ≈ z' → eval2 p y z ≈ eval2 p y' z' := by
    intro p y y' z z' hy hz; induction p with
    | nil => exact Q.eq_refl 0
    | cons a ps ih => exact Q.add_congr (heval1_congr a hz) (Q.mul_congr hy ih)
  have heval3_congr : ∀ (p : Poly3) {x x' y y' z z' : Q},
      x ≈ x' → y ≈ y' → z ≈ z' → eval3 p x y z ≈ eval3 p x' y' z' := by
    intro p x x' y y' z z' hx hy hz; induction p with
    | nil => exact Q.eq_refl 0
    | cons a ps ih => exact Q.add_congr (heval2_congr a hy hz) (Q.mul_congr hx ih)
  have hsc_pos : (0 : Q) < (Q.ofNat b.u.den) ^ d1 * ((Q.ofNat b.v.den) ^ d2 * (Q.ofNat b.t.den) ^ d3) := by
    have hpow_pos : ∀ (n k : Nat), 0 < n → (0 : Q) < (Q.ofNat n) ^ k := by
      intro n k hn; induction k with
      | zero => exact (Q.pos_iff 1).mpr (by decide)
      | succ k ih => exact Q.mul_pos (Q.ofNat_pos hn) ih
    exact Q.mul_pos (hpow_pos b.u.den d1 hu_den)
      (Q.mul_pos (hpow_pos b.v.den d2 hv_den) (hpow_pos b.t.den d3 ht_den))
  have hscaled_nn : (0 : Q) ≤
      ((Q.ofNat b.u.den) ^ d1 * ((Q.ofNat b.v.den) ^ d2 * (Q.ofNat b.t.den) ^ d3)) * eval3 P u v t :=
    Q.le_congr (Q.eq_refl 0)
      (Q.eq_trans hsub (Q.mul_congr (Q.eq_refl _) (heval3_congr P hu_eq hv_eq ht_eq))) hbern
  exact Q.le_of_mul_pos_left hsc_pos
    (Q.le_congr (Q.eq_symm (Q.mul_zero _)) (Q.eq_refl _) hscaled_nn)

/-- Soundness of recursive dyadic `BoxTree` certification on ANY box `b`. -/
theorem checkTree_sound {P : Poly3} {b : Box3} {tree : BoxTree}
    (hok : checkTree P b tree = true)
    {u v t : Q} (hmem : b.mem u v t) :
    (0 : Q) ≤ eval3 P u v t := by
  induction tree generalizing b with
  | leaf d1 d2 d3 => exact checkLeaf_sound hok hmem
  | split ax m dm l r ihl ihr =>
    unfold checkTree at hok
    cases ax with
    | u =>
      cases hsp : splitIval b.u m dm with
      | none => simp [hsp] at hok
      | some lr =>
        rcases lr with ⟨uL, uR⟩
        simp only [hsp, Bool.and_eq_true] at hok
        rcases splitIval_covers hsp hmem.1 with hl | hr
        · exact ihl hok.1 ⟨hl, hmem.2.1, hmem.2.2⟩
        · exact ihr hok.2 ⟨hr, hmem.2.1, hmem.2.2⟩
    | v =>
      cases hsp : splitIval b.v m dm with
      | none => simp [hsp] at hok
      | some lr =>
        rcases lr with ⟨vL, vR⟩
        simp only [hsp, Bool.and_eq_true] at hok
        rcases splitIval_covers hsp hmem.2.1 with hl | hr
        · exact ihl hok.1 ⟨hmem.1, hl, hmem.2.2⟩
        · exact ihr hok.2 ⟨hmem.1, hr, hmem.2.2⟩
    | t =>
      cases hsp : splitIval b.t m dm with
      | none => simp [hsp] at hok
      | some lr =>
        rcases lr with ⟨tL, tR⟩
        simp only [hsp, Bool.and_eq_true] at hok
        rcases splitIval_covers hsp hmem.2.2 with hl | hr
        · exact ihl hok.1 ⟨hmem.1, hmem.2.1, hl⟩
        · exact ihr hok.2 ⟨hmem.1, hmem.2.1, hr⟩

/-- Unit cube corollary: `checkTree P unitBox tree = true` certifies `0 ≤ eval3 P u v t`
    for ALL `(u, v, t) ∈ [0, 1]³ ∩ ℚ³`. -/
theorem checkTree_unitBox_sound {P : Poly3} {tree : BoxTree}
    (hok : checkTree P unitBox tree = true)
    {u v t : Q}
    (hu0 : (0 : Q) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : Q) ≤ v) (hv1 : v ≤ 1)
    (ht0 : (0 : Q) ≤ t) (ht1 : t ≤ 1) :
    (0 : Q) ≤ eval3 P u v t :=
  checkTree_sound hok ⟨⟨Nat.zero_lt_one, hu0, hu1⟩, ⟨Nat.zero_lt_one, hv0, hv1⟩, ⟨Nat.zero_lt_one, ht0, ht1⟩⟩

/-! ## Explicit Cubic Function `A(x)` and Properties `(P0)`, `(P1)` -/

/-- Exact piecewise-cubic function `A(x)` on `[0, 1]`:
    - `1 - x + c1 (1/4 - x) + c2 (1/4 - x)² + c3 (1/4 - x)³` for `x ≤ 1/4`,
    - `1 - x` for `x > 1/4`. -/
def evalALeft (x : Q) : Q :=
  let d := x0Q - x
  (1 - x) + c1Q * d + c2Q * (d * d) + c3Q * (d * (d * d))

def evalA (x : Q) : Q :=
  if x ≤ x0Q then evalALeft x else 1 - x

theorem evalA_zero : evalA 0 ≈ A0Q := by decide

theorem evalA_at_x0 : evalALeft x0Q ≈ 1 - x0Q := by decide

/-- `(P0)`: `1 - x ≤ A(x)` for all `x : Q` (when `x ≤ 1`). -/
theorem evalA_ge_one_sub (x : Q) : 1 - x ≤ evalA x := by
  unfold evalA
  split
  · rename_i hx
    unfold evalALeft
    have hd : (0 : Q) ≤ x0Q - x := (Q.sub_nonneg_iff x0Q x).mpr hx
    have hc1 : (0 : Q) ≤ c1Q := by decide
    have hc2 : (0 : Q) ≤ c2Q := by decide
    have hc3 : (0 : Q) ≤ c3Q := by decide
    have t1 : (0 : Q) ≤ c1Q * (x0Q - x) := Q.mul_nonneg hc1 hd
    have t2 : (0 : Q) ≤ c2Q * ((x0Q - x) * (x0Q - x)) := Q.mul_nonneg hc2 (Q.mul_nonneg hd hd)
    have t3 : (0 : Q) ≤ c3Q * ((x0Q - x) * ((x0Q - x) * (x0Q - x))) :=
      Q.mul_nonneg hc3 (Q.mul_nonneg hd (Q.mul_nonneg hd hd))
    have h1 : 1 - x ≤ (1 - x) + c1Q * (x0Q - x) :=
      Q.le_congr (Q.add_zero _) (Q.eq_refl _) (Q.add_le_add_left (1 - x) t1)
    have h2 : (1 - x) + c1Q * (x0Q - x) ≤ (1 - x) + c1Q * (x0Q - x) + c2Q * ((x0Q - x) * (x0Q - x)) :=
      Q.le_congr (Q.add_zero _) (Q.eq_refl _) (Q.add_le_add_left _ t2)
    have h3 : (1 - x) + c1Q * (x0Q - x) + c2Q * ((x0Q - x) * (x0Q - x)) ≤
              (1 - x) + c1Q * (x0Q - x) + c2Q * ((x0Q - x) * (x0Q - x)) + c3Q * ((x0Q - x) * ((x0Q - x) * (x0Q - x))) :=
      Q.le_congr (Q.add_zero _) (Q.eq_refl _) (Q.add_le_add_left _ t3)
    exact Q.le_trans h1 (Q.le_trans h2 h3)
  · exact Q.le_refl _

/-- `(P1)`: `A(x)` is antitone (`x ≤ y → A(y) ≤ A(x)`). -/
theorem evalA_antitone {x y : Q} (hxy : x ≤ y) : evalA y ≤ evalA x := by
  have hlin : 1 - y ≤ 1 - x := Q.sub_le_sub (Q.le_refl 1) hxy
  unfold evalA
  split
  · rename_i hy
    have hx : x ≤ x0Q := Q.le_trans hxy hy
    simp only [hx, ↓reduceIte]
    unfold evalALeft
    have hd_le : x0Q - y ≤ x0Q - x := Q.sub_le_sub (Q.le_refl x0Q) hxy
    have hdy : (0 : Q) ≤ x0Q - y := (Q.sub_nonneg_iff x0Q y).mpr hy
    have hdx : (0 : Q) ≤ x0Q - x := (Q.sub_nonneg_iff x0Q x).mpr hx
    have hsq : (x0Q - y) * (x0Q - y) ≤ (x0Q - x) * (x0Q - x) :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_left hdy hd_le) (Q.mul_le_mul_of_nonneg_right hdx hd_le)
    have hcu : (x0Q - y) * ((x0Q - y) * (x0Q - y)) ≤ (x0Q - x) * ((x0Q - x) * (x0Q - x)) :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_left hdy hsq)
        (Q.mul_le_mul_of_nonneg_right (Q.mul_nonneg hdx hdx) hd_le)
    have hc1 : (0 : Q) ≤ c1Q := by decide
    have hc2 : (0 : Q) ≤ c2Q := by decide
    have hc3 : (0 : Q) ≤ c3Q := by decide
    exact Q.add_le_add (Q.add_le_add (Q.add_le_add hlin
      (Q.mul_le_mul_of_nonneg_left hc1 hd_le))
      (Q.mul_le_mul_of_nonneg_left hc2 hsq))
      (Q.mul_le_mul_of_nonneg_left hc3 hcu)
  · rename_i hny
    exact Q.le_trans hlin (evalA_ge_one_sub x)

/-! ## Exact Symbolic Construction of `polyF1`, `polyF2`, `polyF3`, `polyG3`, `polyDiag` -/

/-- Exact integer polynomial for `80000 * evalALeft (X / 4)` where `X` represents `4 * x`.
    With `X = 4 * x`, `d = (1 - X) / 4`, hence:
    `80000 * evalALeft (X / 4) = 80000 - 20000*X + 7836*(1-X) + 800*(1-X)^2 + 2725*(1-X)^3`. -/
def polyALeft80k (X4 : Poly3) : Poly3 :=
  let d4 := p3Sub (p3Const 1) X4
  let base := p3Sub (p3Const 80000) (p3Scale 20000 X4)
  let t1 := p3Scale 7836 d4
  let t2 := p3Scale 800 (p3Mul d4 d4)
  let t3 := p3Scale 2725 (p3Mul d4 (p3Mul d4 d4))
  p3Add (p3Add (p3Add base t1) t2) t3

theorem eval3_polyALeft80k (X4 : Poly3) (u v t x : Q) (hx : eval3 X4 u v t ≈ (4 : Q) * x) :
    eval3 (polyALeft80k X4) u v t ≈ Q.ofNat 80000 * evalALeft x := by
  let d := x0Q - x
  have hd4 : eval3 (p3Sub (p3Const 1) X4) u v t ≈ (4 : Q) * d := by
    have h1 := Q.eq_trans (eval3_sub (p3Const 1) X4 u v t) (Q.sub_congr (eval3_const 1 u v t) hx)
    have h2 : (1 : Q) - (4 : Q) * x ≈ (4 : Q) * (x0Q - x) := by
      have h4x0 : (4 : Q) * x0Q ≈ 1 := by decide
      exact Q.eq_trans (Q.sub_congr (Q.eq_symm h4x0) (Q.eq_refl _)) (Q.eq_symm (Q.mul_sub 4 x0Q x))
    exact Q.eq_trans h1 h2
  have hbase : eval3 (p3Sub (p3Const 80000) (p3Scale 20000 X4)) u v t ≈ Q.ofNat 80000 * (1 - x) := by
    have h1 := Q.eq_trans (eval3_sub _ _ u v t) (Q.sub_congr (eval3_const 80000 u v t)
      (Q.eq_trans (eval3_scale 20000 X4 u v t) (Q.mul_congr (Q.eq_refl _) hx)))
    have h20k : Q.ofInt 20000 * ((4 : Q) * x) ≈ Q.ofNat 80000 * x :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc _ 4 x)) (Q.mul_congr (by decide) (Q.eq_refl x))
    have h80k : Q.ofInt 80000 ≈ Q.ofNat 80000 * 1 := by decide
    exact Q.eq_trans h1 (Q.eq_trans (Q.sub_congr h80k h20k) (Q.eq_symm (Q.mul_sub _ 1 x)))
  have ht1 : eval3 (p3Scale 7836 (p3Sub (p3Const 1) X4)) u v t ≈ Q.ofNat 80000 * (c1Q * d) := by
    have h1 := Q.eq_trans (eval3_scale 7836 _ u v t) (Q.mul_congr (Q.eq_refl _) hd4)
    have hc : Q.ofInt 7836 * (4 : Q) ≈ Q.ofNat 80000 * c1Q := by decide
    exact Q.eq_trans h1 (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ 4 d))
      (Q.eq_trans (Q.mul_congr hc (Q.eq_refl d)) (Q.mul_assoc _ c1Q d)))
  have ht2 : eval3 (p3Scale 800 (p3Mul (p3Sub (p3Const 1) X4) (p3Sub (p3Const 1) X4))) u v t ≈
      Q.ofNat 80000 * (c2Q * (d * d)) := by
    have h1 := Q.eq_trans (eval3_scale 800 _ u v t)
      (Q.mul_congr (Q.eq_refl _) (Q.eq_trans (eval3_mul _ _ u v t) (Q.mul_congr hd4 hd4)))
    have h44 : ((4 : Q) * d) * ((4 : Q) * d) ≈ Q.ofNat 16 * (d * d) := by
      have s1 := Q.mul_assoc 4 d (4 * d)
      have s2 := Q.mul_congr (Q.eq_refl 4) (Q.eq_symm (Q.mul_assoc d 4 d))
      have s3 := Q.mul_congr (Q.eq_refl 4) (Q.mul_congr (Q.mul_comm d 4) (Q.eq_refl d))
      have s4 := Q.mul_congr (Q.eq_refl 4) (Q.mul_assoc 4 d d)
      have s5 := Q.eq_symm (Q.mul_assoc 4 4 (d * d))
      exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (Q.eq_trans s4 (Q.eq_trans s5 (Q.mul_congr (by decide) (Q.eq_refl _))))))
    have hc : Q.ofInt 800 * Q.ofNat 16 ≈ Q.ofNat 80000 * c2Q := by decide
    exact Q.eq_trans h1 (Q.eq_trans (Q.mul_congr (Q.eq_refl _) h44)
      (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ (Q.ofNat 16) (d * d)))
        (Q.eq_trans (Q.mul_congr hc (Q.eq_refl _)) (Q.mul_assoc _ c2Q (d * d)))))
  have ht3 : eval3 (p3Scale 2725 (p3Mul (p3Sub (p3Const 1) X4) (p3Mul (p3Sub (p3Const 1) X4) (p3Sub (p3Const 1) X4)))) u v t ≈
      Q.ofNat 80000 * (c3Q * (d * (d * d))) := by
    have h1 := Q.eq_trans (eval3_scale 2725 _ u v t)
      (Q.mul_congr (Q.eq_refl _) (Q.eq_trans (eval3_mul _ _ u v t)
        (Q.mul_congr hd4 (Q.eq_trans (eval3_mul _ _ u v t) (Q.mul_congr hd4 hd4)))))
    have h444 : ((4 : Q) * d) * (((4 : Q) * d) * ((4 : Q) * d)) ≈ Q.ofNat 64 * (d * (d * d)) := by
      have h44 : ((4 : Q) * d) * ((4 : Q) * d) ≈ Q.ofNat 16 * (d * d) := by
        have s1 := Q.mul_assoc 4 d (4 * d)
        have s2 := Q.mul_congr (Q.eq_refl 4) (Q.eq_symm (Q.mul_assoc d 4 d))
        have s3 := Q.mul_congr (Q.eq_refl 4) (Q.mul_congr (Q.mul_comm d 4) (Q.eq_refl d))
        have s4 := Q.mul_congr (Q.eq_refl 4) (Q.mul_assoc 4 d d)
        have s5 := Q.eq_symm (Q.mul_assoc 4 4 (d * d))
        exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (Q.eq_trans s4 (Q.eq_trans s5 (Q.mul_congr (by decide) (Q.eq_refl _))))))
      have s0 := Q.mul_congr (Q.eq_refl ((4 : Q) * d)) h44
      have s1 := Q.mul_assoc 4 d (Q.ofNat 16 * (d * d))
      have s2 := Q.mul_congr (Q.eq_refl 4) (Q.eq_symm (Q.mul_assoc d (Q.ofNat 16) (d * d)))
      have s3 := Q.mul_congr (Q.eq_refl 4) (Q.mul_congr (Q.mul_comm d (Q.ofNat 16)) (Q.eq_refl (d * d)))
      have s4 := Q.mul_congr (Q.eq_refl 4) (Q.mul_assoc (Q.ofNat 16) d (d * d))
      have s5 := Q.eq_symm (Q.mul_assoc 4 (Q.ofNat 16) (d * (d * d)))
      exact Q.eq_trans s0 (Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (Q.eq_trans s4
        (Q.eq_trans s5 (Q.mul_congr (by decide) (Q.eq_refl _)))))))
    have hc : Q.ofInt 2725 * Q.ofNat 64 ≈ Q.ofNat 80000 * c3Q := by decide
    exact Q.eq_trans h1 (Q.eq_trans (Q.mul_congr (Q.eq_refl _) h444)
      (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ (Q.ofNat 64) _))
        (Q.eq_trans (Q.mul_congr hc (Q.eq_refl _)) (Q.mul_assoc _ c3Q _))))
  unfold polyALeft80k evalALeft
  have ha1 := eval3_add
    (p3Add (p3Add (p3Sub (p3Const 80000) (p3Scale 20000 X4)) (p3Scale 7836 (p3Sub (p3Const 1) X4)))
      (p3Scale 800 (p3Mul (p3Sub (p3Const 1) X4) (p3Sub (p3Const 1) X4))))
    (p3Scale 2725 (p3Mul (p3Sub (p3Const 1) X4) (p3Mul (p3Sub (p3Const 1) X4) (p3Sub (p3Const 1) X4)))) u v t
  have ha2 := eval3_add
    (p3Add (p3Sub (p3Const 80000) (p3Scale 20000 X4)) (p3Scale 7836 (p3Sub (p3Const 1) X4)))
    (p3Scale 800 (p3Mul (p3Sub (p3Const 1) X4) (p3Sub (p3Const 1) X4))) u v t
  have ha3 := eval3_add (p3Sub (p3Const 80000) (p3Scale 20000 X4)) (p3Scale 7836 (p3Sub (p3Const 1) X4)) u v t
  have hsum := Q.eq_trans ha1 (Q.add_congr (Q.eq_trans ha2 (Q.add_congr (Q.eq_trans ha3 (Q.add_congr hbase ht1)) ht2)) ht3)
  have f1 := Q.eq_symm (Q.mul_add (Q.ofNat 80000) (1 - x) (c1Q * d))
  have f2 := Q.eq_symm (Q.mul_add (Q.ofNat 80000) ((1 - x) + c1Q * d) (c2Q * (d * d)))
  have f3 := Q.eq_symm (Q.mul_add (Q.ofNat 80000) ((1 - x) + c1Q * d + c2Q * (d * d)) (c3Q * (d * (d * d))))
  exact Q.eq_trans hsum (Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr f1 (Q.eq_refl _)) f2) (Q.eq_refl _)) f3)

/-- General cleared-denominator inductive slack polynomial `320000 * F(x, x', h)` where
    `X4 = 4*x`, `XP4 = 4*x'`, `R4 = 4*(1-x')`, `H4 = 4*h`.
    Notice:
    - `320000 * A(x) = 4 * A80k(X4)`
    - `320000 * a = 80000 * A4` where `A4 = XP4 - X4`
    - `320000 * (2 - (6/5)*x') * a * (1 - x') = 1000 * (40 - 6*XP4) * A4 * R4`
      Check: `(2 - 6*x'/5)*a*(1-x') = (1/20)*(40 - 6*(4x')) * (A4/4) * (R4/4) = (1/320)*(40-6*XP4)*A4*R4`,
      times `320000` is `1000 * (40 - 6*XP4) * A4 * R4`.
    - `320000 * (x*h) * (1 - (6/5)*(a + x*h))`:
      Let `XH16 = X4 * H4 = 16*x*h`.
      `1 - (6/5)*(A4/4 + XH16/16) = (80 - 24*A4 - 6*XH16) / 80`.
      So `320000 * (XH16/16) * (80 - 24*A4 - 6*XH16)/80 = 250 * XH16 * (80 - 24*A4 - 6*XH16)`.
    - `320000 * (1 - x') * A(x') = R4 * A80k(XP4)`.
    EXACT INTEGER POLYNOMIAL FOR ALL THREE REGIONS. -/
def buildPolyF320k (X4 XP4 : Poly3) (leftX leftXP : Bool) : Poly3 :=
  let R4 := p3Sub (p3Const 4) XP4
  let A4 := p3Sub XP4 X4
  let H4 := p3Mul R4 p3VarT
  let XH16 := p3Mul X4 H4
  let Ax80k := if leftX then polyALeft80k X4 else p3Sub (p3Const 80000) (p3Scale 20000 X4)
  let Axp80k := if leftXP then polyALeft80k XP4 else p3Sub (p3Const 80000) (p3Scale 20000 XP4)
  let lhs := p3Scale 4 Ax80k
  let tA := p3Scale 80000 A4
  let tG := p3Scale 1000 (p3Mul (p3Mul (p3Sub (p3Const 40) (p3Scale 6 XP4)) A4) R4)
  let tH := p3Scale 250 (p3Mul XH16 (p3Sub (p3Sub (p3Const 80) (p3Scale 24 A4)) (p3Scale 6 XH16)))
  let tR := p3Mul R4 Axp80k
  p3Sub lhs (p3Add (p3Add (p3Add tA tG) tH) tR)

/-- Exact master slack function on rationals. -/
def masterSlack (x xp h : Q) : Q :=
  let a := xp - x
  let r := 1 - xp
  let g := ((2 : Q) - betaQ * xp) * a * r
  let xh := x * h
  let hp := xh * (1 - betaQ * (a + xh))
  evalA x - (a + g + hp + r * evalA xp)

theorem eval3_buildPolyF320k (X4 XP4 : Poly3) (leftX leftXP : Bool) (u v t x xp : Q)
    (hx : eval3 X4 u v t ≈ (4 : Q) * x)
    (hxp : eval3 XP4 u v t ≈ (4 : Q) * xp)
    (hlx : (leftX = true → x ≤ x0Q) ∧ (leftX = false → ¬(x ≤ x0Q) ∨ x ≈ x0Q))
    (hlxp : (leftXP = true → xp ≤ x0Q) ∧ (leftXP = false → ¬(xp ≤ x0Q) ∨ xp ≈ x0Q)) :
    eval3 (buildPolyF320k X4 XP4 leftX leftXP) u v t ≈
    Q.ofNat 320000 * masterSlack x xp ((1 - xp) * t) := by
  let a := xp - x
  let r := 1 - xp
  let h := r * t
  let xh := x * h
  have hA80 : ∀ (P4 : Poly3) (z : Q) (flag : Bool),
      eval3 P4 u v t ≈ (4 : Q) * z →
      (flag = true → z ≤ x0Q) ∧ (flag = false → ¬(z ≤ x0Q) ∨ z ≈ x0Q) →
      eval3 (if flag then polyALeft80k P4 else p3Sub (p3Const 80000) (p3Scale 20000 P4)) u v t ≈
      Q.ofNat 80000 * evalA z := by
    intro P4 z flag hz hfl
    cases flag with
    | true =>
      simp only [↓reduceIte]
      have hzle := hfl.1 rfl
      unfold evalA; simp only [hzle, ↓reduceIte]
      exact eval3_polyALeft80k P4 u v t z hz
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlin : eval3 (p3Sub (p3Const 80000) (p3Scale 20000 P4)) u v t ≈ Q.ofNat 80000 * (1 - z) := by
        have h1 := Q.eq_trans (eval3_sub _ _ u v t) (Q.sub_congr (eval3_const 80000 u v t)
          (Q.eq_trans (eval3_scale 20000 P4 u v t) (Q.mul_congr (Q.eq_refl _) hz)))
        have h20k : Q.ofInt 20000 * ((4 : Q) * z) ≈ Q.ofNat 80000 * z :=
          Q.eq_trans (Q.eq_symm (Q.mul_assoc _ 4 z)) (Q.mul_congr (by decide) (Q.eq_refl z))
        have h80k : Q.ofInt 80000 ≈ Q.ofNat 80000 * 1 := by decide
        exact Q.eq_trans h1 (Q.eq_trans (Q.sub_congr h80k h20k) (Q.eq_symm (Q.mul_sub _ 1 z)))
      rcases hfl.2 rfl with hnot | heq
      · unfold evalA; simp only [hnot, ↓reduceIte]; exact hlin
      · -- At z ≈ x0Q, evalA z ≈ 1 - z too.
        have heval_eq : evalA z ≈ 1 - z := by
          unfold evalA
          split
          · -- evalALeft z ≈ evalALeft x0Q ≈ 1 - x0Q ≈ 1 - z
            have hd0 : x0Q - z ≈ 0 := Q.eq_trans (Q.sub_congr (Q.eq_refl x0Q) heq) (Q.sub_self x0Q)
            unfold evalALeft
            have z1 : c1Q * (x0Q - z) ≈ 0 := Q.eq_trans (Q.mul_congr (Q.eq_refl _) hd0) (Q.mul_zero _)
            have z2 : c2Q * ((x0Q - z) * (x0Q - z)) ≈ 0 :=
              Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_congr hd0 hd0) (Q.mul_zero _))) (Q.mul_zero _)
            have z3 : c3Q * ((x0Q - z) * ((x0Q - z) * (x0Q - z))) ≈ 0 :=
              Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_congr hd0 (Q.eq_trans (Q.mul_congr hd0 hd0) (Q.mul_zero _))) (Q.mul_zero _))) (Q.mul_zero _)
            exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_refl _) z1) (Q.add_zero _)) z2) (Q.add_zero _)) z3) (Q.add_zero _)
          · exact Q.eq_refl _
        exact Q.eq_trans hlin (Q.mul_congr (Q.eq_refl _) (Q.eq_symm heval_eq))
  have hR4 : eval3 (p3Sub (p3Const 4) XP4) u v t ≈ (4 : Q) * r :=
    Q.eq_trans (eval3_sub _ _ u v t) (Q.eq_trans (Q.sub_congr (eval3_const 4 u v t) hxp)
      (Q.eq_trans (Q.sub_congr (Q.eq_symm (Q.mul_one 4)) (Q.eq_refl _)) (Q.eq_symm (Q.mul_sub 4 1 xp))))
  have hA4 : eval3 (p3Sub XP4 X4) u v t ≈ (4 : Q) * a :=
    Q.eq_trans (eval3_sub _ _ u v t) (Q.eq_trans (Q.sub_congr hxp hx) (Q.eq_symm (Q.mul_sub 4 xp x)))
  have hH4 : eval3 (p3Mul (p3Sub (p3Const 4) XP4) p3VarT) u v t ≈ (4 : Q) * h :=
    Q.eq_trans (eval3_mul _ _ u v t) (Q.eq_trans (Q.mul_congr hR4 (eval3_varT u v t)) (Q.mul_assoc 4 r t))
  have hXH16 : eval3 (p3Mul X4 (p3Mul (p3Sub (p3Const 4) XP4) p3VarT)) u v t ≈ Q.ofNat 16 * xh := by
    have s1 := Q.eq_trans (eval3_mul _ _ u v t) (Q.mul_congr hx hH4)
    have s2 : ((4 : Q) * x) * ((4 : Q) * h) ≈ Q.ofNat 16 * (x * h) := by
      have a1 := Q.mul_assoc 4 x (4 * h)
      have a2 := Q.mul_congr (Q.eq_refl 4) (Q.eq_symm (Q.mul_assoc x 4 h))
      have a3 := Q.mul_congr (Q.eq_refl 4) (Q.mul_congr (Q.mul_comm x 4) (Q.eq_refl h))
      have a4 := Q.mul_congr (Q.eq_refl 4) (Q.mul_assoc 4 x h)
      have a5 := Q.eq_symm (Q.mul_assoc 4 4 (x * h))
      exact Q.eq_trans a1 (Q.eq_trans a2 (Q.eq_trans a3 (Q.eq_trans a4 (Q.eq_trans a5 (Q.mul_congr (by decide) (Q.eq_refl _))))))
    exact Q.eq_trans s1 s2
  -- Evaluate each of the 5 pieces and match Q.ofNat 320000 * ...
  have hAx := hA80 X4 x leftX hx hlx
  have hAxp := hA80 XP4 xp leftXP hxp hlxp
  have hL : eval3 (p3Scale 4 (if leftX then polyALeft80k X4 else p3Sub (p3Const 80000) (p3Scale 20000 X4))) u v t ≈
      Q.ofNat 320000 * evalA x := by
    have s1 := Q.eq_trans (eval3_scale 4 _ u v t) (Q.mul_congr (Q.eq_refl _) hAx)
    exact Q.eq_trans s1 (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.mul_congr (by decide) (Q.eq_refl _)))
  have hT_A : eval3 (p3Scale 80000 (p3Sub XP4 X4)) u v t ≈ Q.ofNat 320000 * a := by
    have s1 := Q.eq_trans (eval3_scale 80000 _ u v t) (Q.mul_congr (Q.eq_refl _) hA4)
    exact Q.eq_trans s1 (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.mul_congr (by decide) (Q.eq_refl _)))
  have hT_G : eval3 (p3Scale 1000 (p3Mul (p3Mul (p3Sub (p3Const 40) (p3Scale 6 XP4)) (p3Sub XP4 X4)) (p3Sub (p3Const 4) XP4))) u v t ≈
      Q.ofNat 320000 * (((2 : Q) - betaQ * xp) * a * r) := by
    have h40 : eval3 (p3Sub (p3Const 40) (p3Scale 6 XP4)) u v t ≈ Q.ofNat 20 * ((2 : Q) - betaQ * xp) := by
      have s1 := Q.eq_trans (eval3_sub _ _ u v t) (Q.sub_congr (eval3_const 40 u v t)
        (Q.eq_trans (eval3_scale 6 XP4 u v t) (Q.mul_congr (Q.eq_refl _) hxp)))
      have c1 : Q.ofInt 40 ≈ Q.ofNat 20 * 2 := by decide
      have c2 : Q.ofInt 6 * ((4 : Q) * xp) ≈ Q.ofNat 20 * (betaQ * xp) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc _ 4 xp))
          (Q.eq_trans (Q.mul_congr (by decide) (Q.eq_refl xp)) (Q.mul_assoc _ betaQ xp))
      exact Q.eq_trans s1 (Q.eq_trans (Q.sub_congr c1 c2) (Q.eq_symm (Q.mul_sub _ 2 (betaQ * xp))))
    have s1 := Q.eq_trans (eval3_scale 1000 _ u v t) (Q.mul_congr (Q.eq_refl _)
      (Q.eq_trans (eval3_mul _ _ u v t) (Q.mul_congr (Q.eq_trans (eval3_mul _ _ u v t) (Q.mul_congr h40 hA4)) hR4)))
    -- 1000 * (((20 * B) * (4 * a)) * (4 * r)) ≈ 320000 * (B * a * r)
    let B := (2 : Q) - betaQ * xp
    have hcomb : Q.ofInt 1000 * (((Q.ofNat 20 * B) * ((4 : Q) * a)) * ((4 : Q) * r)) ≈
        Q.ofNat 320000 * (B * a * r) := by
      show (1000 * ((20 * B.num * (4 * a.num)) * (4 * r.num))) * ((1 * (B.den * a.den * r.den) : Nat) : Int) =
           (320000 * (B.num * a.num * r.num)) * ((1 * ((1 * B.den * (1 * a.den)) * (1 * r.den)) : Nat) : Int)
      simp only [Nat.one_mul, Int.natCast_mul]
      have hnum : (1000 : Int) * (20 * 4 * 4) = 320000 := by decide
      calc 1000 * (20 * B.num * (4 * a.num) * (4 * r.num)) * (↑B.den * ↑a.den * ↑r.den)
          = (1000 * (20 * 4 * 4)) * (B.num * a.num * r.num) * (↑B.den * ↑a.den * ↑r.den) := by ac_rfl
        _ = 320000 * (B.num * a.num * r.num) * (↑B.den * ↑a.den * ↑r.den) := by rw [hnum]
    exact Q.eq_trans s1 hcomb
  have hT_H : eval3 (p3Scale 250 (p3Mul (p3Mul X4 (p3Mul (p3Sub (p3Const 4) XP4) p3VarT))
        (p3Sub (p3Sub (p3Const 80) (p3Scale 24 (p3Sub XP4 X4))) (p3Scale 6 (p3Mul X4 (p3Mul (p3Sub (p3Const 4) XP4) p3VarT)))))) u v t ≈
      Q.ofNat 320000 * (xh * (1 - betaQ * (a + xh))) := by
    have h80 : eval3 (p3Sub (p3Sub (p3Const 80) (p3Scale 24 (p3Sub XP4 X4)))
        (p3Scale 6 (p3Mul X4 (p3Mul (p3Sub (p3Const 4) XP4) p3VarT)))) u v t ≈
        Q.ofNat 80 * (1 - betaQ * (a + xh)) := by
      have s1 := Q.eq_trans (eval3_sub _ _ u v t) (Q.sub_congr
        (Q.eq_trans (eval3_sub _ _ u v t) (Q.sub_congr (eval3_const 80 u v t)
          (Q.eq_trans (eval3_scale 24 _ u v t) (Q.mul_congr (Q.eq_refl _) hA4))))
        (Q.eq_trans (eval3_scale 6 _ u v t) (Q.mul_congr (Q.eq_refl _) hXH16)))
      have c1 : Q.ofInt 80 ≈ Q.ofNat 80 * 1 := by decide
      have c2 : Q.ofInt 24 * ((4 : Q) * a) ≈ Q.ofNat 80 * (betaQ * a) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc _ 4 a))
          (Q.eq_trans (Q.mul_congr (by decide) (Q.eq_refl a)) (Q.mul_assoc _ betaQ a))
      have c3 : Q.ofInt 6 * (Q.ofNat 16 * xh) ≈ Q.ofNat 80 * (betaQ * xh) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc _ (Q.ofNat 16) xh))
          (Q.eq_trans (Q.mul_congr (by decide) (Q.eq_refl xh)) (Q.mul_assoc _ betaQ xh))
      have hsub_sub : ∀ p q r : Q, (p - q) - r ≈ p - (q + r) := by
        intro p q r
        have hadd : ((p - q) - r) + (q + r) ≈ p := by
          exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm q r))
            (Q.eq_trans (Q.eq_symm (Q.add_assoc ((p - q) - r) r q))
            (Q.eq_trans (Q.add_congr (Q.sub_add_cancel (p - q) r) (Q.eq_refl q))
              (Q.sub_add_cancel p q)))
        exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (q + r))) (Q.sub_congr hadd (Q.eq_refl _))
      exact Q.eq_trans s1 (Q.eq_trans (Q.sub_congr (Q.sub_congr c1 c2) c3)
        (Q.eq_trans (hsub_sub _ _ _)
          (Q.eq_trans (Q.sub_congr (Q.eq_refl _) (Q.eq_trans (Q.eq_symm (Q.mul_add (Q.ofNat 80) _ _))
            (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_add betaQ a xh)))))
            (Q.eq_symm (Q.mul_sub (Q.ofNat 80) 1 (betaQ * (a + xh)))))))
    have s1 := Q.eq_trans (eval3_scale 250 _ u v t) (Q.mul_congr (Q.eq_refl _)
      (Q.eq_trans (eval3_mul _ _ u v t) (Q.mul_congr hXH16 h80)))
    let C := 1 - betaQ * (a + xh)
    have hcomb : Q.ofInt 250 * ((Q.ofNat 16 * xh) * (Q.ofNat 80 * C)) ≈ Q.ofNat 320000 * (xh * C) := by
      show (250 * ((16 * xh.num) * (80 * C.num))) * ((1 * (xh.den * C.den) : Nat) : Int) =
           (320000 * (xh.num * C.num)) * ((1 * ((1 * xh.den) * (1 * C.den)) : Nat) : Int)
      simp only [Nat.one_mul, Int.natCast_mul]
      have hnum : (250 : Int) * (16 * 80) = 320000 := by decide
      calc 250 * (16 * xh.num * (80 * C.num)) * (↑xh.den * ↑C.den)
          = (250 * (16 * 80)) * (xh.num * C.num) * (↑xh.den * ↑C.den) := by ac_rfl
        _ = 320000 * (xh.num * C.num) * (↑xh.den * ↑C.den) := by rw [hnum]
    exact Q.eq_trans s1 hcomb
  have hT_R : eval3 (p3Mul (p3Sub (p3Const 4) XP4)
      (if leftXP then polyALeft80k XP4 else p3Sub (p3Const 80000) (p3Scale 20000 XP4))) u v t ≈
      Q.ofNat 320000 * (r * evalA xp) := by
    have s1 := Q.eq_trans (eval3_mul _ _ u v t) (Q.mul_congr hR4 hAxp)
    let E := evalA xp
    have hcomb : ((4 : Q) * r) * (Q.ofNat 80000 * E) ≈ Q.ofNat 320000 * (r * E) := by
      show ((4 * r.num) * (80000 * E.num)) * ((1 * (r.den * E.den) : Nat) : Int) =
           (320000 * (r.num * E.num)) * (((1 * r.den) * (1 * E.den) : Nat) : Int)
      simp only [Nat.one_mul, Int.natCast_mul]
      have hnum : (4 : Int) * 80000 = 320000 := by decide
      calc 4 * r.num * (80000 * E.num) * (↑r.den * ↑E.den)
          = (4 * 80000) * (r.num * E.num) * (↑r.den * ↑E.den) := by ac_rfl
        _ = 320000 * (r.num * E.num) * (↑r.den * ↑E.den) := by rw [hnum]
    exact Q.eq_trans s1 hcomb
  unfold buildPolyF320k masterSlack
  have hRHS := Q.eq_trans (eval3_add _ _ u v t) (Q.add_congr
    (Q.eq_trans (eval3_add _ _ u v t) (Q.add_congr
      (Q.eq_trans (eval3_add _ _ u v t) (Q.add_congr hT_A hT_G)) hT_H)) hT_R)
  have hfacR : Q.ofNat 320000 * a + Q.ofNat 320000 * (((2 : Q) - betaQ * xp) * a * r) +
      Q.ofNat 320000 * (xh * (1 - betaQ * (a + xh))) + Q.ofNat 320000 * (r * evalA xp) ≈
      Q.ofNat 320000 * (a + ((2 : Q) - betaQ * xp) * a * r + xh * (1 - betaQ * (a + xh)) + r * evalA xp) := by
    have f1 := Q.eq_symm (Q.mul_add (Q.ofNat 320000) a (((2 : Q) - betaQ * xp) * a * r))
    have f2 := Q.eq_symm (Q.mul_add (Q.ofNat 320000) (a + ((2 : Q) - betaQ * xp) * a * r) (xh * (1 - betaQ * (a + xh))))
    have f3 := Q.eq_symm (Q.mul_add (Q.ofNat 320000) (a + ((2 : Q) - betaQ * xp) * a * r + xh * (1 - betaQ * (a + xh))) (r * evalA xp))
    exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr f1 (Q.eq_refl _)) f2) (Q.eq_refl _)) f3
  exact Q.eq_trans (eval3_sub _ _ u v t)
    (Q.eq_trans (Q.sub_congr hL (Q.eq_trans hRHS hfacR)) (Q.eq_symm (Q.mul_sub (Q.ofNat 320000) _ _)))

/-! ### Exact Polynomials & Certified Dyadic Trees for Regions I, II, III -/

-- Region I: 0 ≤ x ≤ x' ≤ 1/4, with X4 = u, XP4 = u + (1 - u) * v
def polyF1 : Poly3 :=
  let X4 := p3VarU
  let XP4 := p3Add X4 (p3Mul (p3Sub (p3Const 1) X4) p3VarV)
  buildPolyF320k X4 XP4 true true

-- Region II: 0 ≤ x ≤ 1/4 ≤ x' ≤ 1, with X4 = u, XP4 = 1 + 3 * v
def polyF2 : Poly3 :=
  let X4 := p3VarU
  let XP4 := p3Add (p3Const 1) (p3Scale 3 p3VarV)
  buildPolyF320k X4 XP4 true false

-- Region III: 1/4 ≤ x ≤ x' ≤ 1, with X4 = 1 + 3 * u, XP4 = X4 + (4 - X4) * v
-- Exact factorization: polyF3 = 2000 * R4 * polyG3 (where R4 = 4 - XP4).
def polyF3 : Poly3 :=
  let X4 := p3Add (p3Const 1) (p3Scale 3 p3VarU)
  let XP4 := p3Add X4 (p3Mul (p3Sub (p3Const 4) X4) p3VarV)
  buildPolyF320k X4 XP4 false false

/-- Exact integer polynomial `160 * G_III(u, v, t)` (so `polyF3 = 500 * R4 * polyG3_160`,
    since `320000 * (1 - x') * G_III = 320000 * (R4/4) * (polyG3_160 / 160) = 500 * R4 * polyG3_160`). -/
def polyG3 : Poly3 :=
  let X4 := p3Add (p3Const 1) (p3Scale 3 p3VarU)
  let XP4 := p3Add X4 (p3Mul (p3Sub (p3Const 4) X4) p3VarV)
  let R4 := p3Sub (p3Const 4) XP4
  let A4 := p3Sub XP4 X4
  let X4t := p3Mul X4 p3VarT
  -- 160 * XP = 40 * XP4
  -- 160 * (2 - 6/5 * XP) * A = 2 * (40 - 6*XP4) * A4
  -- 160 * X * t * (1 - 6/5 * A - 6/5 * X * t * R) = X4t * (40 - 12*A4 - 3 * X4t * R4)
  -- Check: 160 * (X4/4 * t) * (1 - 6/5 * A4/4 - 6/5 * X4*t/4 * R4/4)
  --      = 40 * X4t * (1 - 3/10 * A4 - 3/40 * X4t * R4)
  --      = X4t * (40 - 12*A4 - 3 * X4t * R4).
  let t1 := p3Scale 40 XP4
  let t2 := p3Scale 2 (p3Mul (p3Sub (p3Const 40) (p3Scale 6 XP4)) A4)
  let t3 := p3Mul X4t (p3Sub (p3Sub (p3Const 40) (p3Scale 12 A4)) (p3Scale 3 (p3Mul X4t R4)))
  p3Sub (p3Sub t1 t2) t3

/-- Helper: if every coefficient of `P : Poly3` is zero, then `eval3 P u v t ≈ 0`. -/
theorem eval3_eq_zero_of_all_zero (P : Poly3) (u v t : Q)
    (hP : P.all (fun p2 => p2.all (fun p1 => p1.all (fun c => decide (c = 0)))) = true) :
    eval3 P u v t ≈ 0 := by
  have heval1 : ∀ (p1 : Poly1), p1.all (fun c => decide (c = 0)) = true → eval1 p1 t ≈ 0 := by
    intro p1; induction p1 with
    | nil => intro _; exact Q.eq_refl 0
    | cons c cs ih1 =>
      intro h1; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h1
      simp only [eval1, h1.1]
      exact Q.eq_trans (Q.zero_add _) (Q.eq_trans (Q.mul_congr (Q.eq_refl t) (ih1 h1.2)) (Q.mul_zero t))
  have heval2 : ∀ (p2 : Poly2), p2.all (fun p1 => p1.all (fun c => decide (c = 0))) = true → eval2 p2 v t ≈ 0 := by
    intro p2; induction p2 with
    | nil => intro _; exact Q.eq_refl 0
    | cons p1 qs ih2 =>
      intro h2; simp only [List.all_cons, Bool.and_eq_true] at h2
      simp only [eval2]
      exact Q.eq_trans (Q.add_congr (heval1 p1 h2.1)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl v) (ih2 h2.2)) (Q.mul_zero v))) (Q.add_zero 0)
  induction P with
  | nil => exact Q.eq_refl 0
  | cons p2 ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hP
    simp only [eval3]
    exact Q.eq_trans (Q.add_congr (heval2 p2 hP.1)
      (Q.eq_trans (Q.mul_congr (Q.eq_refl u) (ih hP.2)) (Q.mul_zero u))) (Q.add_zero 0)

/-- Exact symbolic divisibility `polyF3 ≡ 500 * (4 - XP4) * polyG3` verified by kernel equality. -/
theorem polyF3_factor_eq :
    let X4 := p3Add (p3Const 1) (p3Scale 3 p3VarU)
    let XP4 := p3Add X4 (p3Mul (p3Sub (p3Const 4) X4) p3VarV)
    let R4 := p3Sub (p3Const 4) XP4
    ∀ (u v t : Q), eval3 polyF3 u v t ≈ eval3 (p3Scale 500 (p3Mul R4 polyG3)) u v t := by
  intro X4 XP4 R4 u v t
  have hall0 : (p3Sub polyF3 (p3Scale 500 (p3Mul R4 polyG3))).all
      (fun p2 => p2.all (fun p1 => p1.all (fun c => decide (c = 0)))) = true := by decide
  have hdiff0 := Q.eq_trans (Q.eq_symm (eval3_sub polyF3 (p3Scale 500 (p3Mul R4 polyG3)) u v t))
    (eval3_eq_zero_of_all_zero _ u v t hall0)
  exact Q.eq_trans (Q.eq_symm (Q.sub_add_cancel _ _))
    (Q.eq_trans (Q.add_congr hdiff0 (Q.eq_refl _)) (Q.zero_add _))

/-- Exact 4-box dyadic tree for Region I (`cert_alllayer_diamond_exact.json`). -/
def treeRegion1 : BoxTree :=
  .split Axis.v 1 2
    (.split Axis.u 1 2
      (.split Axis.v 1 4
        (.leaf 4 4 2)
        (.leaf 7 7 5))
      (.leaf 4 4 2))
    (.leaf 7 7 5)

/-- Exact 27-box dyadic tree for Region II (`cert_alllayer_diamond_exact.json`). -/
def treeRegion2 : BoxTree :=
  .split Axis.v 1 4
    (.split Axis.u 1 4
      (.split Axis.t 1 2
        (.leaf 3 3 2)
        (.split Axis.v 1 8
          (.leaf 3 3 2)
          (.leaf 3 3 2)))
      (.split Axis.u 1 2
        (.split Axis.t 1 2
          (.leaf 3 3 2)
          (.split Axis.u 3 8
            (.split Axis.v 1 8
              (.leaf 6 6 5)
              (.split Axis.t 3 4
                (.leaf 3 3 2)
                (.split Axis.v 3 16
                  (.split Axis.t 7 8
                    (.leaf 3 3 2)
                    (.split Axis.v 5 32
                      (.leaf 6 6 5)
                      (.leaf 3 3 2)))
                  (.leaf 3 3 2))))
            (.split Axis.v 1 8
              (.leaf 3 3 2)
              (.split Axis.t 3 4
                (.leaf 3 3 2)
                (.split Axis.u 7 16
                  (.split Axis.v 3 16
                    (.split Axis.t 7 8
                      (.leaf 3 3 2)
                      (.split Axis.u 13 32
                        (.split Axis.v 5 32
                          (.leaf 6 6 5)
                          (.leaf 3 3 2))
                        (.split Axis.v 5 32
                          (.leaf 6 6 5)
                          (.leaf 3 3 2))))
                    (.leaf 3 3 2))
                  (.split Axis.v 3 16
                    (.leaf 6 6 5)
                    (.leaf 3 3 2)))))))
        (.split Axis.t 1 2
          (.leaf 3 3 2)
          (.split Axis.v 1 8
            (.leaf 3 3 2)
            (.leaf 6 6 5)))))
    (.split Axis.v 1 2
      (.split Axis.u 1 4
        (.leaf 3 3 2)
        (.split Axis.u 1 2
          (.leaf 3 3 2)
          (.leaf 3 3 2)))
      (.leaf 3 3 2))

/-- Exact 2-box dyadic tree for Region III (`cert_alllayer_diamond_exact.json`). -/
def treeRegion3 : BoxTree :=
  .split Axis.v 1 2
    (.leaf 6 5 5)
    (.leaf 3 2 2)

theorem tree_leaf_counts :
    treeRegion1.leafCount = 4 ∧ treeRegion2.leafCount = 27 ∧ treeRegion3.leafCount = 2 := by
  decide

/-- Kernel-verified Bernstein certification of Region I (all 4 boxes). -/
theorem cert_region1 : checkTree polyF1 unitBox treeRegion1 = true := by decide

/-- Kernel-verified Bernstein certification of Region II (all 27 boxes). -/
theorem cert_region2 : checkTree polyF2 unitBox treeRegion2 = true := by decide

/-- Kernel-verified Bernstein certification of Region III (all 2 boxes). -/
theorem cert_region3 : checkTree polyG3 unitBox treeRegion3 = true := by decide

/-- Unified Master Inductive Inequality:
    For ALL `x, x', h ∈ ℚ` with `0 ≤ x ≤ x' ≤ 1` and `0 ≤ h ≤ 1 - x'`,
    `masterSlack x x' h ≥ 0`, i.e.,
    `(x' - x) + (2 - β x')(x' - x)(1 - x') + x h (1 - β((x' - x) + x h)) + (1 - x') A(x') ≤ A(x)`. -/
theorem master_inductive_ineq {x xp h : Q}
    (hx0 : (0 : Q) ≤ x) (hxxp : x ≤ xp) (hxp1 : xp ≤ 1)
    (hh0 : (0 : Q) ≤ h) (hh1 : h ≤ 1 - xp) :
    (0 : Q) ≤ masterSlack x xp h := by
  have h320k_pos : (0 : Q) < Q.ofNat 320000 := Q.ofNat_pos (by decide)
  -- Express h = (1 - xp) * t for t ∈ [0, 1] (handle xp = 1 separately)
  by_cases hxp_eq1 : 1 - xp ≤ (0 : Q)
  · -- Edge case xp ≈ 1: then r ≈ 0 and h ≈ 0.
    have hr0 : 1 - xp ≈ 0 := Q.eq_of_le_of_le hxp_eq1 ((Q.sub_nonneg_iff 1 xp).mpr hxp1)
    have hh_eq0 : h ≈ 0 := Q.eq_of_le_of_le (Q.le_trans hh1 (Q.le_of_eq hr0)) hh0
    have hxp_eq : xp ≈ 1 := by
      have s1 := Q.add_congr hr0 (Q.eq_refl xp)
      exact Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.sub_add_cancel 1 xp)) (Q.eq_trans s1 (Q.zero_add xp)))
    unfold masterSlack
    have hg0 : ((2 : Q) - betaQ * xp) * (xp - x) * (1 - xp) ≈ 0 :=
      Q.eq_trans (Q.mul_congr (Q.eq_refl _) hr0) (Q.mul_zero _)
    have hxh0 : x * h ≈ 0 := Q.eq_trans (Q.mul_congr (Q.eq_refl x) hh_eq0) (Q.mul_zero x)
    have hhp0 : x * h * (1 - betaQ * (xp - x + x * h)) ≈ 0 :=
      Q.eq_trans (Q.mul_congr hxh0 (Q.eq_refl _)) (Q.zero_mul _)
    have hrA0 : (1 - xp) * evalA xp ≈ 0 := Q.eq_trans (Q.mul_congr hr0 (Q.eq_refl _)) (Q.zero_mul _)
    have hrhs_eq : (xp - x) + ((2 : Q) - betaQ * xp) * (xp - x) * (1 - xp) +
        x * h * (1 - betaQ * (xp - x + x * h)) + (1 - xp) * evalA xp ≈ 1 - x := by
      have ha : xp - x ≈ 1 - x := Q.sub_congr hxp_eq (Q.eq_refl x)
      exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr ha hg0) (Q.add_zero _)) hhp0) (Q.add_zero _)) hrA0) (Q.add_zero _)
    exact (Q.sub_nonneg_iff _ _).mpr (Q.le_congr (Q.eq_symm hrhs_eq) (Q.eq_refl _) (evalA_ge_one_sub x))
  · -- General case: 0 < 1 - xp, so t = h / (1 - xp) ∈ [0, 1]
    have hr_pos : (0 : Q) < 1 - xp := Q.not_le_iff_lt.mp hxp_eq1
    have hr_num_pos : 0 < (1 - xp).num := (Q.pos_iff _).mp hr_pos
    let t := Q.divPos h (1 - xp) hr_num_pos
    have ht_mul : (1 - xp) * t ≈ h := Q.mul_divPos_cancel h (1 - xp) hr_num_pos
    have ht0 : (0 : Q) ≤ t := Q.le_of_mul_pos_left hr_pos
      (Q.le_congr (Q.eq_symm (Q.mul_zero _)) (Q.eq_symm ht_mul) hh0)
    have ht1 : t ≤ 1 := Q.le_of_mul_pos_left hr_pos
      (Q.le_congr (Q.eq_symm ht_mul) (Q.eq_symm (Q.mul_one _)) hh1)
    -- Helper: masterSlack congruence in h
    have hms_congr : masterSlack x xp ((1 - xp) * t) ≈ masterSlack x xp h := by
      unfold masterSlack
      have hxh := Q.mul_congr (Q.eq_refl x) ht_mul
      have hhp := Q.mul_congr hxh (Q.sub_congr (Q.eq_refl 1) (Q.mul_congr (Q.eq_refl betaQ) (Q.add_congr (Q.eq_refl (xp - x)) hxh)))
      exact Q.sub_congr (Q.eq_refl _) (Q.add_congr (Q.add_congr (Q.eq_refl _) hhp) (Q.eq_refl _))
    -- Now split into the 3 regions.
    by_cases hxp_le : xp ≤ x0Q
    · -- REGION I: 0 ≤ x ≤ x' ≤ 1/4
      have hx_le : x ≤ x0Q := Q.le_trans hxxp hxp_le
      let u := (4 : Q) * x
      have hu0 : (0 : Q) ≤ u := Q.mul_nonneg (by decide) hx0
      have hu1 : u ≤ 1 := Q.le_congr (Q.eq_refl _) (by decide : (4 : Q) * x0Q ≈ 1) (Q.mul_le_mul_of_nonneg_left (by decide) hx_le)
      -- Handle 1 - u = 0 (i.e. x = x' = 1/4) vs 1 - u > 0
      have hv_ex : ∃ v : Q, (0 : Q) ≤ v ∧ v ≤ 1 ∧ u + (1 - u) * v ≈ (4 : Q) * xp := by
        by_cases h1u : 1 - u ≤ (0 : Q)
        · have hu_eq1 : u ≈ 1 := Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.sub_add_cancel 1 u))
            (Q.eq_trans (Q.add_congr (Q.eq_of_le_of_le h1u ((Q.sub_nonneg_iff 1 u).mpr hu1)) (Q.eq_refl u)) (Q.zero_add u)))
          have hxp4_le1 : (4 : Q) * xp ≤ 1 := Q.le_congr (Q.eq_refl _) (by decide : (4 : Q) * x0Q ≈ 1)
            (Q.mul_le_mul_of_nonneg_left (by decide) hxp_le)
          have hxp4_ge1 : (1 : Q) ≤ (4 : Q) * xp := Q.le_congr hu_eq1 (Q.eq_refl _) (Q.mul_le_mul_of_nonneg_left (by decide) hxxp)
          refine ⟨0, Q.le_refl 0, by decide, ?_⟩
          exact Q.eq_trans (Q.add_congr hu_eq1 (Q.mul_zero _))
            (Q.eq_trans (Q.add_zero 1) (Q.eq_of_le_of_le hxp4_ge1 hxp4_le1))
        · have h1u_pos : (0 : Q) < 1 - u := Q.not_le_iff_lt.mp h1u
          let v := Q.divPos ((4 : Q) * xp - u) (1 - u) ((Q.pos_iff _).mp h1u_pos)
          have hvmul : (1 - u) * v ≈ (4 : Q) * xp - u := Q.mul_divPos_cancel _ _ _
          have hv0 : (0 : Q) ≤ v := Q.le_of_mul_pos_left h1u_pos
            (Q.le_congr (Q.eq_symm (Q.mul_zero _)) (Q.eq_symm hvmul)
              ((Q.sub_nonneg_iff _ _).mpr (Q.mul_le_mul_of_nonneg_left (by decide) hxxp)))
          have hv1 : v ≤ 1 := Q.le_of_mul_pos_left h1u_pos
            (Q.le_congr (Q.eq_symm hvmul) (Q.eq_symm (Q.mul_one _))
              (Q.sub_le_sub (Q.le_congr (Q.eq_refl _) (by decide : (4 : Q) * x0Q ≈ 1)
                (Q.mul_le_mul_of_nonneg_left (by decide) hxp_le)) (Q.le_refl u)))
          refine ⟨v, hv0, hv1, Q.eq_trans (Q.add_congr (Q.eq_refl u) hvmul)
            (Q.eq_trans (Q.add_comm u _) (Q.sub_add_cancel _ u))⟩
      rcases hv_ex with ⟨v, hv0, hv1, hxp_eq⟩
      have hF1_nn := checkTree_unitBox_sound cert_region1 hu0 hu1 hv0 hv1 ht0 ht1
      have hXP1 : eval3 (p3Add p3VarU (p3Mul (p3Sub (p3Const 1) p3VarU) p3VarV)) u v t ≈ (4 : Q) * xp :=
        Q.eq_trans (eval3_add _ _ u v t) (Q.eq_trans (Q.add_congr (eval3_varU u v t)
          (Q.eq_trans (eval3_mul _ _ u v t) (Q.mul_congr
            (Q.eq_trans (eval3_sub _ _ u v t) (Q.sub_congr (eval3_const 1 u v t) (eval3_varU u v t)))
            (eval3_varV u v t)))) hxp_eq)
      have hbridge := eval3_buildPolyF320k p3VarU (p3Add p3VarU (p3Mul (p3Sub (p3Const 1) p3VarU) p3VarV))
        true true u v t x xp (eval3_varU u v t) hXP1
        ⟨fun _ => hx_le, fun hc => Bool.noConfusion hc⟩ ⟨fun _ => hxp_le, fun hc => Bool.noConfusion hc⟩
      have hsc_nn := Q.le_congr (Q.eq_refl 0) hbridge hF1_nn
      exact Q.le_congr (Q.eq_refl 0) hms_congr
        (Q.le_of_mul_pos_left h320k_pos (Q.le_congr (Q.eq_symm (Q.mul_zero _)) (Q.eq_refl _) hsc_nn))
    · -- x' > 1/4: split on whether x ≤ 1/4 (Region II) or x > 1/4 (Region III)
      have hxp_gt : x0Q < xp := Q.not_le_iff_lt.mp hxp_le
      by_cases hx_le : x ≤ x0Q
      · -- REGION II: 0 ≤ x ≤ 1/4 < x' ≤ 1
        let u := (4 : Q) * x
        have hu0 : (0 : Q) ≤ u := Q.mul_nonneg (by decide) hx0
        have hu1 : u ≤ 1 := Q.le_congr (Q.eq_refl _) (by decide : (4 : Q) * x0Q ≈ 1)
          (Q.mul_le_mul_of_nonneg_left (by decide) hx_le)
        let v := Q.divNat ((4 : Q) * xp - 1) 3 (by decide)
        have hv_mul : (3 : Q) * v ≈ (4 : Q) * xp - 1 := Q.ofNat_mul_divNat_cancel _ 3 (by decide)
        have h4xp_ge1 : (1 : Q) ≤ (4 : Q) * xp := Q.le_congr (by decide : (4 : Q) * x0Q ≈ 1) (Q.eq_refl _)
          (Q.mul_le_mul_of_nonneg_left (by decide) (Q.le_of_lt hxp_gt))
        have h4xp_le4 : (4 : Q) * xp ≤ 4 := Q.le_congr (Q.eq_refl _) (by decide : (4 : Q) * 1 ≈ 4)
          (Q.mul_le_mul_of_nonneg_left (by decide) hxp1)
        have h3pos : (0 : Q) < 3 := by decide
        have hv0 : (0 : Q) ≤ v := Q.le_of_mul_pos_left h3pos
          (Q.le_congr (Q.eq_symm (Q.mul_zero 3)) (Q.eq_symm hv_mul) ((Q.sub_nonneg_iff _ _).mpr h4xp_ge1))
        have hv1 : v ≤ 1 := Q.le_of_mul_pos_left h3pos
          (Q.le_congr (Q.eq_symm hv_mul) (Q.eq_symm (Q.mul_one 3))
            (Q.le_congr (Q.eq_refl _) (by decide : (4 : Q) - 1 ≈ 3) (Q.sub_le_sub h4xp_le4 (Q.le_refl 1))))
        have hF2_nn := checkTree_unitBox_sound cert_region2 hu0 hu1 hv0 hv1 ht0 ht1
        have hXP2 : eval3 (p3Add (p3Const 1) (p3Scale 3 p3VarV)) u v t ≈ (4 : Q) * xp :=
          Q.eq_trans (eval3_add _ _ u v t) (Q.eq_trans (Q.add_congr (eval3_const 1 u v t)
            (Q.eq_trans (eval3_scale 3 p3VarV u v t) (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (eval3_varV u v t)) hv_mul)))
            (Q.eq_trans (Q.add_comm 1 _) (Q.sub_add_cancel _ 1)))
        have hbridge := eval3_buildPolyF320k p3VarU (p3Add (p3Const 1) (p3Scale 3 p3VarV))
          true false u v t x xp (eval3_varU u v t) hXP2
          ⟨fun _ => hx_le, fun hc => Bool.noConfusion hc⟩ ⟨fun hc => Bool.noConfusion hc, fun _ => Or.inl hxp_le⟩
        have hsc_nn := Q.le_congr (Q.eq_refl 0) hbridge hF2_nn
        exact Q.le_congr (Q.eq_refl 0) hms_congr
          (Q.le_of_mul_pos_left h320k_pos (Q.le_congr (Q.eq_symm (Q.mul_zero _)) (Q.eq_refl _) hsc_nn))
      · -- REGION III: 1/4 < x ≤ x' < 1
        have hx_gt : x0Q < x := Q.not_le_iff_lt.mp hx_le
        let u := Q.divNat ((4 : Q) * x - 1) 3 (by decide)
        have hu_mul : (3 : Q) * u ≈ (4 : Q) * x - 1 := Q.ofNat_mul_divNat_cancel _ 3 (by decide)
        have h4x_ge1 : (1 : Q) ≤ (4 : Q) * x := Q.le_congr (by decide : (4 : Q) * x0Q ≈ 1) (Q.eq_refl _)
          (Q.mul_le_mul_of_nonneg_left (by decide) (Q.le_of_lt hx_gt))
        have hx_lt1 : x < 1 := Q.lt_of_le_of_lt hxxp ((Q.sub_pos_iff 1 xp).mp hr_pos)
        have h4x_lt4 : (4 : Q) * x < 4 := by
          have h1 := Q.sub_pos_iff 1 x |>.mpr hx_lt1
          have h2 := Q.mul_pos (by decide : (0 : Q) < 4) h1
          have h3 : (4 : Q) * (1 - x) ≈ 4 - (4 : Q) * x :=
            Q.eq_trans (Q.mul_sub 4 1 x) (Q.sub_congr (by decide) (Q.eq_refl _))
          exact (Q.sub_pos_iff 4 ((4 : Q) * x)).mp (Q.lt_of_lt_of_le h2 (Q.le_of_eq h3))
        have h3pos : (0 : Q) < 3 := by decide
        have hu0 : (0 : Q) ≤ u := Q.le_of_mul_pos_left h3pos
          (Q.le_congr (Q.eq_symm (Q.mul_zero 3)) (Q.eq_symm hu_mul) ((Q.sub_nonneg_iff _ _).mpr h4x_ge1))
        have hu1 : u ≤ 1 := Q.le_of_mul_pos_left h3pos
          (Q.le_congr (Q.eq_symm hu_mul) (Q.eq_symm (Q.mul_one 3))
            (Q.le_congr (Q.eq_refl _) (by decide : (4 : Q) - 1 ≈ 3) (Q.sub_le_sub (Q.le_of_lt h4x_lt4) (Q.le_refl 1))))
        have h4sub_pos : (0 : Q) < 4 - (4 : Q) * x := (Q.sub_pos_iff 4 ((4 : Q) * x)).mpr h4x_lt4
        let v := Q.divPos ((4 : Q) * xp - (4 : Q) * x) (4 - (4 : Q) * x) ((Q.pos_iff _).mp h4sub_pos)
        have hv_mul : (4 - (4 : Q) * x) * v ≈ (4 : Q) * xp - (4 : Q) * x := Q.mul_divPos_cancel _ _ _
        have hv0 : (0 : Q) ≤ v := Q.le_of_mul_pos_left h4sub_pos
          (Q.le_congr (Q.eq_symm (Q.mul_zero _)) (Q.eq_symm hv_mul)
            ((Q.sub_nonneg_iff _ _).mpr (Q.mul_le_mul_of_nonneg_left (by decide) hxxp)))
        have hv1 : v ≤ 1 := Q.le_of_mul_pos_left h4sub_pos
          (Q.le_congr (Q.eq_symm hv_mul) (Q.eq_symm (Q.mul_one _))
            (Q.sub_le_sub (Q.le_congr (Q.eq_refl _) (by decide : (4 : Q) * 1 ≈ 4)
              (Q.mul_le_mul_of_nonneg_left (by decide) hxp1)) (Q.le_refl _)))
        have hG3_nn := checkTree_unitBox_sound cert_region3 hu0 hu1 hv0 hv1 ht0 ht1
        have hX3 : eval3 (p3Add (p3Const 1) (p3Scale 3 p3VarU)) u v t ≈ (4 : Q) * x :=
          Q.eq_trans (eval3_add _ _ u v t) (Q.eq_trans (Q.add_congr (eval3_const 1 u v t)
            (Q.eq_trans (eval3_scale 3 p3VarU u v t) (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (eval3_varU u v t)) hu_mul)))
            (Q.eq_trans (Q.add_comm 1 _) (Q.sub_add_cancel _ 1)))
        let X4p := p3Add (p3Const 1) (p3Scale 3 p3VarU)
        let XP4p := p3Add X4p (p3Mul (p3Sub (p3Const 4) X4p) p3VarV)
        have hXP3 : eval3 XP4p u v t ≈ (4 : Q) * xp :=
          Q.eq_trans (eval3_add _ _ u v t) (Q.eq_trans (Q.add_congr hX3
            (Q.eq_trans (eval3_mul _ _ u v t) (Q.eq_trans (Q.mul_congr
              (Q.eq_trans (eval3_sub _ _ u v t) (Q.sub_congr (eval3_const 4 u v t) hX3))
              (eval3_varV u v t)) hv_mul)))
            (Q.eq_trans (Q.add_comm ((4 : Q) * x) _) (Q.sub_add_cancel _ ((4 : Q) * x))))
        have hR4_pos : (0 : Q) ≤ eval3 (p3Sub (p3Const 4) XP4p) u v t := by
          have hR4_eq : eval3 (p3Sub (p3Const 4) XP4p) u v t ≈ (4 : Q) * (1 - xp) :=
            Q.eq_trans (eval3_sub _ _ u v t) (Q.eq_trans (Q.sub_congr (eval3_const 4 u v t) hXP3)
              (Q.eq_trans (Q.sub_congr (Q.eq_symm (Q.mul_one 4)) (Q.eq_refl _)) (Q.eq_symm (Q.mul_sub 4 1 xp))))
          exact Q.le_congr (Q.eq_refl 0) (Q.eq_symm hR4_eq) (Q.mul_nonneg (by decide) (Q.le_of_lt hr_pos))
        have hF3_nn : (0 : Q) ≤ eval3 polyF3 u v t := by
          have hfac := polyF3_factor_eq u v t
          have hprod_nn : (0 : Q) ≤ eval3 (p3Scale 500 (p3Mul (p3Sub (p3Const 4) XP4p) polyG3)) u v t := by
            have e1 : eval3 (p3Scale 500 (p3Mul (p3Sub (p3Const 4) XP4p) polyG3)) u v t ≈
                Q.ofInt 500 * (eval3 (p3Sub (p3Const 4) XP4p) u v t * eval3 polyG3 u v t) :=
              Q.eq_trans (eval3_scale 500 _ u v t) (Q.mul_congr (Q.eq_refl _) (eval3_mul _ _ u v t))
            exact Q.le_congr (Q.eq_refl 0) (Q.eq_symm e1)
              (Q.mul_nonneg (by decide) (Q.mul_nonneg hR4_pos hG3_nn))
          exact Q.le_congr (Q.eq_refl 0) (Q.eq_symm hfac) hprod_nn
        have hbridge := eval3_buildPolyF320k X4p XP4p false false u v t x xp hX3 hXP3
          ⟨fun hc => Bool.noConfusion hc, fun _ => Or.inl hx_le⟩ ⟨fun hc => Bool.noConfusion hc, fun _ => Or.inl hxp_le⟩
        have hsc_nn := Q.le_congr (Q.eq_refl 0) hbridge hF3_nn
        exact Q.le_congr (Q.eq_refl 0) hms_congr
          (Q.le_of_mul_pos_left h320k_pos (Q.le_congr (Q.eq_symm (Q.mul_zero _)) (Q.eq_refl _) hsc_nn))

/-! ## Exact Outer Dual Certification (`P(α, γ) ≥ 0` on ALL of `[0, 1]² ∩ ℚ²` + 2 Diagonal Boxes) -/

/-- Exact outer dual symmetric cubic `P(α, γ)` from Theorem 1. -/
def outerPoly (a g : Q) : Q :=
  let up := a * ((A0Q - 1 - g) + betaQ * (g * (1 - g)))
  let dn := g * ((A0Q - 1 - a) + betaQ * (a * (1 - a)))
  cStarQ - (1 + a + g) - lam1Q * (up + dn)

def c00Q : Q := cStarQ - 1
def c10Q : Q := -(1 : Q) - lam1Q * (A0Q - 1)
def c11Q : Q := -(lam1Q * ((2 : Q) * betaQ - 2))
def c21Q : Q := lam1Q * betaQ

/-- Symmetric form `(c00 + c11 * p) + (c10 + c21 * p) * s` where `p = a * g`, `s = a + g`. -/
def outerPolySym (a g : Q) : Q :=
  let p := a * g
  let s := a + g
  (c00Q + c11Q * p) + (c10Q + c21Q * p) * s

/-- Exact boundary quadratic `P(t, 1) = q0 + q1 * t + q2 * t²`. -/
def q0Q : Q := c00Q + c10Q
def q1Q : Q := c10Q + c11Q + c21Q
def q2Q : Q := c21Q

/-- Exact integer polynomial `4,000,000,000 * P(u, u)` for the 2 diagonal Bernstein boxes. -/
def polyOuterDiag : Poly3 :=
  -- c00 = 4765765483 / 4000000000
  -- 2 * c10 = -8765765483 / 4000000000
  -- c11 = -1078448000 / 4000000000
  -- 2 * c21 = 6470688000 / 4000000000
  p3Add (p3Add (p3Const 4765765483) (p3Scale (-8765765483) p3VarU))
    (p3Add (p3Scale (-1078448000) (p3Mul p3VarU p3VarU))
           (p3Scale 6470688000 (p3Mul p3VarU (p3Mul p3VarU p3VarU))))

/-- Exact 2-box dyadic tree for `outer_diag_P_tt` (`cert_alllayer_diamond_exact.json`). -/
def treeOuterDiag : BoxTree :=
  .split Axis.u 1 2
    (.leaf 3 0 0)
    (.leaf 6 3 3)

theorem treeOuterDiag_leafCount : treeOuterDiag.leafCount = 2 := rfl

/-- Kernel-verified Bernstein certification of `P(t, t) ≥ 0` on `[0, 1]` (2 boxes). -/
theorem cert_outer_diag : checkTree polyOuterDiag unitBox treeOuterDiag = true := by decide

theorem outer_diag_nonneg {t : Q} (ht0 : (0 : Q) ≤ t) (ht1 : t ≤ 1) :
    (0 : Q) ≤ outerPolySym t t := by
  have hnn := checkTree_unitBox_sound cert_outer_diag ht0 ht1 (Q.le_refl 0) (by decide) (Q.le_refl 0) (by decide)
  have h4g_pos : (0 : Q) < Q.ofNat 4000000000 := Q.ofNat_pos (by decide)
  have hbridge : eval3 polyOuterDiag t 0 0 ≈ Q.ofNat 4000000000 * outerPolySym t t := by
    unfold polyOuterDiag outerPolySym
    have hu := eval3_varU t 0 0
    have hu2 : eval3 (p3Mul p3VarU p3VarU) t 0 0 ≈ t * t :=
      Q.eq_trans (eval3_mul _ _ t 0 0) (Q.mul_congr hu hu)
    have hu3 : eval3 (p3Mul p3VarU (p3Mul p3VarU p3VarU)) t 0 0 ≈ t * (t * t) :=
      Q.eq_trans (eval3_mul _ _ t 0 0) (Q.mul_congr hu hu2)
    have hL : eval3 (p3Add (p3Add (p3Const 4765765483) (p3Scale (-8765765483) p3VarU))
        (p3Add (p3Scale (-1078448000) (p3Mul p3VarU p3VarU))
               (p3Scale 6470688000 (p3Mul p3VarU (p3Mul p3VarU p3VarU))))) t 0 0 ≈
        (Q.ofInt 4765765483 + Q.ofInt (-8765765483) * t) +
        (Q.ofInt (-1078448000) * (t * t) + Q.ofInt 6470688000 * (t * (t * t))) :=
      Q.eq_trans (eval3_add _ _ t 0 0) (Q.add_congr
        (Q.eq_trans (eval3_add _ _ t 0 0) (Q.add_congr (eval3_const 4765765483 t 0 0)
          (Q.eq_trans (eval3_scale (-8765765483) p3VarU t 0 0) (Q.mul_congr (Q.eq_refl _) hu))))
        (Q.eq_trans (eval3_add _ _ t 0 0) (Q.add_congr
          (Q.eq_trans (eval3_scale (-1078448000) _ t 0 0) (Q.mul_congr (Q.eq_refl _) hu2))
          (Q.eq_trans (eval3_scale 6470688000 _ t 0 0) (Q.mul_congr (Q.eq_refl _) hu3)))))
    -- Match coefficients against 4e9 * ((c00 + c11 * t^2) + (c10 + c21 * t^2) * (t + t))
    have hc00 : Q.ofInt 4765765483 ≈ Q.ofNat 4000000000 * c00Q := by decide
    have hc10 : Q.ofInt (-8765765483) ≈ Q.ofNat 4000000000 * ((2 : Q) * c10Q) := by decide
    have hc11 : Q.ofInt (-1078448000) ≈ Q.ofNat 4000000000 * c11Q := by decide
    have hc21 : Q.ofInt 6470688000 ≈ Q.ofNat 4000000000 * ((2 : Q) * c21Q) := by decide
    have h2t : t + t ≈ (2 : Q) * t := by
      show (t.num * t.den + t.num * t.den) * ((1 * t.den : Nat) : Int) =
           (2 * t.num) * ((t.den * t.den : Nat) : Int)
      simp only [Nat.one_mul, Int.natCast_mul, Int.add_mul]
      have e : t.num * ↑t.den * ↑t.den = t.num * (↑t.den * ↑t.den) := by ac_rfl
      have e2 : 2 * t.num * (↑t.den * ↑t.den) = 2 * (t.num * (↑t.den * ↑t.den)) := by ac_rfl
      rw [e, e2]; omega
    have hrhs_exp : (c00Q + c11Q * (t * t)) + (c10Q + c21Q * (t * t)) * (t + t) ≈
        (c00Q + ((2 : Q) * c10Q) * t) + (c11Q * (t * t) + ((2 : Q) * c21Q) * (t * (t * t))) := by
      have s1 : (c10Q + c21Q * (t * t)) * (t + t) ≈
                ((2 : Q) * c10Q) * t + ((2 : Q) * c21Q) * (t * (t * t)) := by
        have a1 := Q.eq_trans (Q.mul_congr (Q.eq_refl _) h2t) (Q.add_mul c10Q (c21Q * (t * t)) ((2 : Q) * t))
        have b1 : c10Q * ((2 : Q) * t) ≈ ((2 : Q) * c10Q) * t :=
          Q.eq_trans (Q.eq_symm (Q.mul_assoc c10Q 2 t)) (Q.mul_congr (Q.mul_comm c10Q 2) (Q.eq_refl t))
        have b2 : (c21Q * (t * t)) * ((2 : Q) * t) ≈ ((2 : Q) * c21Q) * (t * (t * t)) := by
          show (c21Q.num * (t.num * t.num) * (2 * t.num)) * (((1 * c21Q.den) * (t.den * (t.den * t.den)) : Nat) : Int) =
               (2 * c21Q.num * (t.num * (t.num * t.num))) * (((c21Q.den * (t.den * t.den)) * (1 * t.den) : Nat) : Int)
          simp only [Nat.one_mul, Int.natCast_mul]; ac_rfl
        exact Q.eq_trans a1 (Q.add_congr b1 b2)
      have hrearr : ∀ p1 p2 q1 q2 : Q, (p1 + p2) + (q1 + q2) ≈ (p1 + q1) + (p2 + q2) := by
        intro p1 p2 q1 q2
        exact Q.eq_trans (Q.add_assoc p1 p2 (q1 + q2))
          (Q.eq_trans (Q.add_congr (Q.eq_refl p1) (Q.eq_symm (Q.add_assoc p2 q1 q2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl p1) (Q.add_congr (Q.add_comm p2 q1) (Q.eq_refl q2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl p1) (Q.add_assoc q1 p2 q2))
            (Q.eq_symm (Q.add_assoc p1 q1 (p2 + q2))))))
      exact Q.eq_trans (Q.add_congr (Q.eq_refl _) s1) (hrearr _ _ _ _)
    have hL2 : (Q.ofInt 4765765483 + Q.ofInt (-8765765483) * t) +
               (Q.ofInt (-1078448000) * (t * t) + Q.ofInt 6470688000 * (t * (t * t))) ≈
               Q.ofNat 4000000000 * ((c00Q + ((2 : Q) * c10Q) * t) + (c11Q * (t * t) + ((2 : Q) * c21Q) * (t * (t * t)))) := by
      have p1 := Q.add_congr hc00 (Q.eq_trans (Q.mul_congr hc10 (Q.eq_refl t)) (Q.mul_assoc _ _ t))
      have p2 := Q.add_congr (Q.eq_trans (Q.mul_congr hc11 (Q.eq_refl (t * t))) (Q.mul_assoc _ _ (t * t)))
        (Q.eq_trans (Q.mul_congr hc21 (Q.eq_refl (t * (t * t)))) (Q.mul_assoc _ _ (t * (t * t))))
      exact Q.eq_trans (Q.add_congr (Q.eq_trans p1 (Q.eq_symm (Q.mul_add _ _ _)))
        (Q.eq_trans p2 (Q.eq_symm (Q.mul_add _ _ _)))) (Q.eq_symm (Q.mul_add _ _ _))
    exact Q.eq_trans hL (Q.eq_trans hL2 (Q.mul_congr (Q.eq_refl _) (Q.eq_symm hrhs_exp)))
  exact Q.le_of_mul_pos_left h4g_pos
    (Q.le_congr (Q.eq_symm (Q.mul_zero _)) (Q.eq_refl _) (Q.le_congr (Q.eq_refl 0) hbridge hnn))

/-- Exact polynomial identity `outerPoly a g ≈ outerPolySym a g` for all `a, g ∈ ℚ`. -/
theorem outerPoly_eq_sym (a g : Q) : outerPoly a g ≈ outerPolySym a g := by
  -- Use our symbolic Poly3 engine (with u = a, v = g, t = 0) scaled by 4,000,000,000.
  -- Notice:
  --   cStar = 8765765483 / 4000000000
  --   lam1 = 67403 / 100000
  --   A0 - 1 = 11361 / 80000
  --   beta = 6 / 5
  -- Clear denominator 40,000,000,000 (4e10):
  --   4e10 * cStar = 87657654830
  --   4e10 * lam1 * (A0 - 1) = 4e10 * 67403/1e5 * 11361/8e4 = 5 * 67403 * 11361 = 3828827415
  --   4e10 * lam1 = 400000 * 67403 = 26961200000
  --   4e10 * lam1 * beta = 480000 * 67403 = 32353440000
  let D := Q.ofNat 40000000000
  have hD_pos : (0 : Q) < D := Q.ofNat_pos (by decide)
  -- Express both D * outerPoly a g and D * outerPolySym a g as Poly3 in (a, g, 0):
  let p_a := p3VarU
  let p_g := p3VarV
  let p_one := p3Const 1
  -- D * lam1 * up = a * (3828827415 - 26961200000 * g + 32353440000 * g * (1 - g))
  let p_up := p3Mul p_a (p3Add (p3Sub (p3Const 3828827415) (p3Scale 26961200000 p_g))
    (p3Scale 32353440000 (p3Mul p_g (p3Sub p_one p_g))))
  let p_dn := p3Mul p_g (p3Add (p3Sub (p3Const 3828827415) (p3Scale 26961200000 p_a))
    (p3Scale 32353440000 (p3Mul p_a (p3Sub p_one p_a))))
  let p_lhs := p3Sub (p3Sub (p3Const 87657654830) (p3Scale 40000000000 (p3Add (p3Add p_one p_a) p_g)))
    (p3Add p_up p_dn)
  -- D * c00 = 47657654830, D * c10 = -43828827415, D * c11 = -10784480000, D * c21 = 32353440000
  let p_prod := p3Mul p_a p_g
  let p_sum := p3Add p_a p_g
  let p_rhs := p3Add (p3Add (p3Const 47657654830) (p3Scale (-10784480000) p_prod))
    (p3Mul (p3Add (p3Const (-43828827415)) (p3Scale 32353440000 p_prod)) p_sum)
  have hall0 : (p3Sub p_lhs p_rhs).all (fun p2 => p2.all (fun p1 => p1.all (fun c => decide (c = 0)))) = true := by
    decide
  have hpoly_eq : eval3 p_lhs a g 0 ≈ eval3 p_rhs a g 0 := by
    have hd := Q.eq_trans (Q.eq_symm (eval3_sub p_lhs p_rhs a g 0)) (eval3_eq_zero_of_all_zero _ a g 0 hall0)
    exact Q.eq_trans (Q.eq_symm (Q.sub_add_cancel _ _))
      (Q.eq_trans (Q.add_congr hd (Q.eq_refl _)) (Q.zero_add _))
  -- Bridge eval3 p_lhs a g 0 ≈ D * outerPoly a g
  have hL : eval3 p_lhs a g 0 ≈ D * outerPoly a g := by
    have ha := eval3_varU a g 0
    have hg := eval3_varV a g 0
    have h1 := eval3_const 1 a g 0
    have hup : eval3 p_up a g 0 ≈ D * (lam1Q * (a * ((A0Q - 1 - g) + betaQ * (g * (1 - g))))) := by
      have s0 : eval3 p_up a g 0 ≈
          a * ((Q.ofInt 3828827415 - Q.ofInt 26961200000 * g) + Q.ofInt 32353440000 * (g * (1 - g))) :=
        Q.eq_trans (eval3_mul _ _ a g 0) (Q.mul_congr ha
          (Q.eq_trans (eval3_add _ _ a g 0) (Q.add_congr
            (Q.eq_trans (eval3_sub _ _ a g 0) (Q.sub_congr (eval3_const 3828827415 a g 0)
              (Q.eq_trans (eval3_scale _ _ a g 0) (Q.mul_congr (Q.eq_refl _) hg))))
            (Q.eq_trans (eval3_scale _ _ a g 0) (Q.mul_congr (Q.eq_refl _)
              (Q.eq_trans (eval3_mul _ _ a g 0) (Q.mul_congr hg
                (Q.eq_trans (eval3_sub _ _ a g 0) (Q.sub_congr h1 hg)))))))))
      have c1 : Q.ofInt 3828827415 ≈ (D * lam1Q) * (A0Q - 1) := by decide
      have c2 : Q.ofInt 26961200000 ≈ D * lam1Q := by decide
      have c3 : Q.ofInt 32353440000 ≈ (D * lam1Q) * betaQ := by decide
      have hinner : (Q.ofInt 3828827415 - Q.ofInt 26961200000 * g) + Q.ofInt 32353440000 * (g * (1 - g)) ≈
          (D * lam1Q) * ((A0Q - 1 - g) + betaQ * (g * (1 - g))) :=
        Q.eq_trans (Q.add_congr (Q.eq_trans (Q.sub_congr c1 (Q.mul_congr c2 (Q.eq_refl g))) (Q.eq_symm (Q.mul_sub (D * lam1Q) _ g)))
          (Q.eq_trans (Q.mul_congr c3 (Q.eq_refl _)) (Q.mul_assoc (D * lam1Q) betaQ _)))
          (Q.eq_symm (Q.mul_add (D * lam1Q) _ _))
      have hsw : a * ((D * lam1Q) * ((A0Q - 1 - g) + betaQ * (g * (1 - g)))) ≈
                 D * (lam1Q * (a * ((A0Q - 1 - g) + betaQ * (g * (1 - g))))) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc a (D * lam1Q) _))
          (Q.eq_trans (Q.mul_congr (Q.mul_comm a (D * lam1Q)) (Q.eq_refl _))
            (Q.eq_trans (Q.mul_assoc (D * lam1Q) a _) (Q.mul_assoc D lam1Q _)))
      exact Q.eq_trans s0 (Q.eq_trans (Q.mul_congr (Q.eq_refl a) hinner) hsw)
    have hdn : eval3 p_dn a g 0 ≈ D * (lam1Q * (g * ((A0Q - 1 - a) + betaQ * (a * (1 - a))))) := by
      have s0 : eval3 p_dn a g 0 ≈
          g * ((Q.ofInt 3828827415 - Q.ofInt 26961200000 * a) + Q.ofInt 32353440000 * (a * (1 - a))) :=
        Q.eq_trans (eval3_mul _ _ a g 0) (Q.mul_congr hg
          (Q.eq_trans (eval3_add _ _ a g 0) (Q.add_congr
            (Q.eq_trans (eval3_sub _ _ a g 0) (Q.sub_congr (eval3_const 3828827415 a g 0)
              (Q.eq_trans (eval3_scale _ _ a g 0) (Q.mul_congr (Q.eq_refl _) ha))))
            (Q.eq_trans (eval3_scale _ _ a g 0) (Q.mul_congr (Q.eq_refl _)
              (Q.eq_trans (eval3_mul _ _ a g 0) (Q.mul_congr ha
                (Q.eq_trans (eval3_sub _ _ a g 0) (Q.sub_congr h1 ha)))))))))
      have c1 : Q.ofInt 3828827415 ≈ (D * lam1Q) * (A0Q - 1) := by decide
      have c2 : Q.ofInt 26961200000 ≈ D * lam1Q := by decide
      have c3 : Q.ofInt 32353440000 ≈ (D * lam1Q) * betaQ := by decide
      have hinner : (Q.ofInt 3828827415 - Q.ofInt 26961200000 * a) + Q.ofInt 32353440000 * (a * (1 - a)) ≈
          (D * lam1Q) * ((A0Q - 1 - a) + betaQ * (a * (1 - a))) :=
        Q.eq_trans (Q.add_congr (Q.eq_trans (Q.sub_congr c1 (Q.mul_congr c2 (Q.eq_refl a))) (Q.eq_symm (Q.mul_sub (D * lam1Q) _ a)))
          (Q.eq_trans (Q.mul_congr c3 (Q.eq_refl _)) (Q.mul_assoc (D * lam1Q) betaQ _)))
          (Q.eq_symm (Q.mul_add (D * lam1Q) _ _))
      have hsw : g * ((D * lam1Q) * ((A0Q - 1 - a) + betaQ * (a * (1 - a)))) ≈
                 D * (lam1Q * (g * ((A0Q - 1 - a) + betaQ * (a * (1 - a))))) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc g (D * lam1Q) _))
          (Q.eq_trans (Q.mul_congr (Q.mul_comm g (D * lam1Q)) (Q.eq_refl _))
            (Q.eq_trans (Q.mul_assoc (D * lam1Q) g _) (Q.mul_assoc D lam1Q _)))
      exact Q.eq_trans s0 (Q.eq_trans (Q.mul_congr (Q.eq_refl g) hinner) hsw)
    have hcs : Q.ofInt 87657654830 ≈ D * cStarQ := by decide
    have h1ag : eval3 (p3Scale 40000000000 (p3Add (p3Add p_one p_a) p_g)) a g 0 ≈ D * (1 + a + g) :=
      Q.eq_trans (eval3_scale _ _ a g 0) (Q.mul_congr (Q.eq_refl _)
        (Q.eq_trans (eval3_add _ _ a g 0) (Q.add_congr (Q.eq_trans (eval3_add _ _ a g 0) (Q.add_congr h1 ha)) hg)))
    have hfirst : eval3 (p3Sub (p3Const 87657654830) (p3Scale 40000000000 (p3Add (p3Add p_one p_a) p_g))) a g 0 ≈
        D * (cStarQ - (1 + a + g)) :=
      Q.eq_trans (eval3_sub _ _ a g 0) (Q.eq_trans (Q.sub_congr (Q.eq_trans (eval3_const _ a g 0) hcs) h1ag)
        (Q.eq_symm (Q.mul_sub D _ _)))
    have hsec : eval3 (p3Add p_up p_dn) a g 0 ≈
        D * (lam1Q * (a * ((A0Q - 1 - g) + betaQ * (g * (1 - g))) + g * ((A0Q - 1 - a) + betaQ * (a * (1 - a))))) :=
      Q.eq_trans (eval3_add _ _ a g 0) (Q.eq_trans (Q.add_congr hup hdn)
        (Q.eq_trans (Q.eq_symm (Q.mul_add D _ _)) (Q.mul_congr (Q.eq_refl D) (Q.eq_symm (Q.mul_add lam1Q _ _)))))
    unfold outerPoly
    exact Q.eq_trans (eval3_sub _ _ a g 0) (Q.eq_trans (Q.sub_congr hfirst hsec) (Q.eq_symm (Q.mul_sub D _ _)))
  -- Bridge eval3 p_rhs a g 0 ≈ D * outerPolySym a g
  have hR : eval3 p_rhs a g 0 ≈ D * outerPolySym a g := by
    have ha := eval3_varU a g 0
    have hg := eval3_varV a g 0
    have hp := Q.eq_trans (eval3_mul _ _ a g 0) (Q.mul_congr ha hg)
    have hs := Q.eq_trans (eval3_add _ _ a g 0) (Q.add_congr ha hg)
    have dc00 : Q.ofInt 47657654830 ≈ D * c00Q := by decide
    have dc10 : Q.ofInt (-43828827415) ≈ D * c10Q := by decide
    have dc11 : Q.ofInt (-10784480000) ≈ D * c11Q := by decide
    have dc21 : Q.ofInt 32353440000 ≈ D * c21Q := by decide
    have ht1 : eval3 (p3Add (p3Const 47657654830) (p3Scale (-10784480000) p_prod)) a g 0 ≈
        D * (c00Q + c11Q * (a * g)) :=
      Q.eq_trans (eval3_add _ _ a g 0) (Q.eq_trans (Q.add_congr (Q.eq_trans (eval3_const _ a g 0) dc00)
        (Q.eq_trans (eval3_scale _ _ a g 0) (Q.eq_trans (Q.mul_congr dc11 hp) (Q.mul_assoc D c11Q (a * g)))))
        (Q.eq_symm (Q.mul_add D _ _)))
    have ht2 : eval3 (p3Mul (p3Add (p3Const (-43828827415)) (p3Scale 32353440000 p_prod)) p_sum) a g 0 ≈
        D * ((c10Q + c21Q * (a * g)) * (a + g)) := by
      have hlin : eval3 (p3Add (p3Const (-43828827415)) (p3Scale 32353440000 p_prod)) a g 0 ≈
          D * (c10Q + c21Q * (a * g)) :=
        Q.eq_trans (eval3_add _ _ a g 0) (Q.eq_trans (Q.add_congr (Q.eq_trans (eval3_const _ a g 0) dc10)
          (Q.eq_trans (eval3_scale _ _ a g 0) (Q.eq_trans (Q.mul_congr dc21 hp) (Q.mul_assoc D c21Q (a * g)))))
          (Q.eq_symm (Q.mul_add D _ _)))
      exact Q.eq_trans (eval3_mul _ _ a g 0) (Q.eq_trans (Q.mul_congr hlin hs) (Q.mul_assoc D _ _))
    unfold outerPolySym
    exact Q.eq_trans (eval3_add _ _ a g 0) (Q.eq_trans (Q.add_congr ht1 ht2) (Q.eq_symm (Q.mul_add D _ _)))
  have hD_eq : D * outerPoly a g ≈ D * outerPolySym a g :=
    Q.eq_trans (Q.eq_symm hL) (Q.eq_trans hpoly_eq hR)
  exact Q.eq_of_le_of_le
    (Q.le_of_mul_pos_left hD_pos (Q.le_of_eq hD_eq))
    (Q.le_of_mul_pos_left hD_pos (Q.le_of_eq (Q.eq_symm hD_eq)))

/-- Exact boundary quadratic positivity `P(t, 1) > 0` for ALL `t : Q` via exact square completion:
    `4 * q2 * (q0 + q1 * t + q2 * t²) = (2 * q2 * t + q1)² + (4 * q0 * q2 - q1²) > 0`. -/
theorem outer_boundary_pos (t : Q) : (0 : Q) < q0Q + q1Q * t + q2Q * (t * t) := by
  have h4q2_pos : (0 : Q) < (4 : Q) * q2Q := by decide
  have hneg_disc : (0 : Q) < (4 : Q) * q0Q * q2Q - q1Q * q1Q := by decide
  -- Square completion identity: 4 * q2 * (q0 + q1*t + q2*t^2) ≈ (2*q2*t + q1)^2 + (4*q0*q2 - q1^2)
  have hcomp : (4 : Q) * q2Q * (q0Q + q1Q * t + q2Q * (t * t)) ≈
      ((2 : Q) * q2Q * t + q1Q) * ((2 : Q) * q2Q * t + q1Q) + ((4 : Q) * q0Q * q2Q - q1Q * q1Q) := by
    let u := (2 : Q) * q2Q * t
    have hsq : (u + q1Q) * (u + q1Q) ≈ (u * u + (2 : Q) * (u * q1Q)) + q1Q * q1Q := by
      have s1 := Q.add_mul u q1Q (u + q1Q)
      have s2 := Q.mul_add u u q1Q
      have s3 := Q.mul_add q1Q u q1Q
      have s4 := Q.mul_comm q1Q u
      have h2x : ∀ z : Q, z + z ≈ (2 : Q) * z := by
        intro z
        show (z.num * z.den + z.num * z.den) * ((1 * z.den : Nat) : Int) = (2 * z.num) * ((z.den * z.den : Nat) : Int)
        simp only [Nat.one_mul, Int.natCast_mul, Int.add_mul]
        have e1 : z.num * ↑z.den * ↑z.den = z.num * (↑z.den * ↑z.den) := by ac_rfl
        have e2 : 2 * z.num * (↑z.den * ↑z.den) = 2 * (z.num * (↑z.den * ↑z.den)) := by ac_rfl
        rw [e1, e2]; omega
      have hcomb : (u * u + u * q1Q) + (u * q1Q + q1Q * q1Q) ≈ (u * u + (2 : Q) * (u * q1Q)) + q1Q * q1Q := by
        have a1 := Q.eq_symm (Q.add_assoc (u * u + u * q1Q) (u * q1Q) (q1Q * q1Q))
        have a2 := Q.add_congr (Q.eq_trans (Q.add_assoc (u * u) (u * q1Q) (u * q1Q))
          (Q.add_congr (Q.eq_refl (u * u)) (h2x (u * q1Q)))) (Q.eq_refl (q1Q * q1Q))
        exact Q.eq_trans a1 a2
      exact Q.eq_trans s1 (Q.eq_trans (Q.add_congr s2 (Q.eq_trans s3 (Q.add_congr s4 (Q.eq_refl _)))) hcomb)
    have hadd_sub : ((u * u + (2 : Q) * (u * q1Q)) + q1Q * q1Q) + ((4 : Q) * q0Q * q2Q - q1Q * q1Q) ≈
        (u * u + (2 : Q) * (u * q1Q)) + (4 : Q) * q0Q * q2Q := by
      have s1 := Q.add_assoc (u * u + (2 : Q) * (u * q1Q)) (q1Q * q1Q) ((4 : Q) * q0Q * q2Q - q1Q * q1Q)
      have s2 := Q.add_congr (Q.eq_refl (u * u + (2 : Q) * (u * q1Q)))
        (Q.eq_trans (Q.add_comm (q1Q * q1Q) ((4 : Q) * q0Q * q2Q - q1Q * q1Q)) (Q.sub_add_cancel ((4 : Q) * q0Q * q2Q) (q1Q * q1Q)))
      exact Q.eq_trans s1 s2
    have h1 : (4 : Q) * q2Q * (q0Q + q1Q * t + q2Q * (t * t)) ≈
              ((4 : Q) * q2Q * q0Q + (4 : Q) * q2Q * (q1Q * t)) + (4 : Q) * q2Q * (q2Q * (t * t)) :=
      Q.eq_trans (Q.mul_add ((4 : Q) * q2Q) (q0Q + q1Q * t) (q2Q * (t * t)))
        (Q.add_congr (Q.mul_add ((4 : Q) * q2Q) q0Q (q1Q * t)) (Q.eq_refl _))
    have htA : (4 : Q) * q2Q * q0Q ≈ (4 : Q) * q0Q * q2Q := by decide
    have htB : (4 : Q) * q2Q * (q1Q * t) ≈ (2 : Q) * (u * q1Q) := by
      show (4 * q2Q.num * (q1Q.num * t.num)) * ((1 * (1 * q2Q.den * t.den * q1Q.den) : Nat) : Int) =
           (2 * (2 * q2Q.num * t.num * q1Q.num)) * ((1 * q2Q.den * (q1Q.den * t.den) : Nat) : Int)
      simp only [Nat.one_mul, Int.natCast_mul]
      have h4 : (4 : Int) = 2 * 2 := rfl
      rw [h4]; ac_rfl
    have htC : (4 : Q) * q2Q * (q2Q * (t * t)) ≈ u * u := by
      show (4 * q2Q.num * (q2Q.num * (t.num * t.num))) * ((1 * q2Q.den * t.den * (1 * q2Q.den * t.den) : Nat) : Int) =
           (2 * q2Q.num * t.num * (2 * q2Q.num * t.num)) * ((1 * q2Q.den * (q2Q.den * (t.den * t.den)) : Nat) : Int)
      simp only [Nat.one_mul, Int.natCast_mul]
      have h4 : (4 : Int) = 2 * 2 := rfl
      rw [h4]; ac_rfl
    have hrearr : ((4 : Q) * q0Q * q2Q + (2 : Q) * (u * q1Q)) + u * u ≈
                  (u * u + (2 : Q) * (u * q1Q)) + (4 : Q) * q0Q * q2Q :=
      Q.eq_trans (Q.add_comm _ (u * u))
        (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm _ _))
          (Q.eq_symm (Q.add_assoc (u * u) ((2 : Q) * (u * q1Q)) ((4 : Q) * q0Q * q2Q))))
    exact Q.eq_trans h1 (Q.eq_trans (Q.add_congr (Q.add_congr htA htB) htC)
      (Q.eq_trans hrearr (Q.eq_symm (Q.eq_trans (Q.add_congr hsq (Q.eq_refl _)) hadd_sub))))
  have hsum_pos : (0 : Q) < ((2 : Q) * q2Q * t + q1Q) * ((2 : Q) * q2Q * t + q1Q) + ((4 : Q) * q0Q * q2Q - q1Q * q1Q) := by
    have hsq0 := Q.sq_nonneg ((2 : Q) * q2Q * t + q1Q)
    exact Q.lt_of_lt_of_le (Q.lt_of_le_of_lt (Q.le_of_eq (Q.eq_symm (Q.zero_add 0)))
      (Q.lt_of_le_of_lt (Q.le_refl _) (Q.lt_of_lt_of_le hneg_disc (Q.le_of_eq (Q.eq_symm (Q.zero_add _))))))
      (Q.add_le_add hsq0 (Q.le_refl _))
  have hprod_pos : (0 : Q) < (4 : Q) * q2Q * (q0Q + q1Q * t + q2Q * (t * t)) :=
    Q.lt_of_lt_of_le hsum_pos (Q.le_of_eq (Q.eq_symm hcomp))
  -- From 0 < (4 * q2) * X and 0 < 4 * q2, deduce 0 < X.
  by_cases hx : (0 : Q) < q0Q + q1Q * t + q2Q * (t * t)
  · exact hx
  · exfalso
    have hle0 : q0Q + q1Q * t + q2Q * (t * t) ≤ 0 := by
      rw [Q.nonpos_iff]; rw [Q.pos_iff] at hx; omega
    have hmul_le : (4 : Q) * q2Q * (q0Q + q1Q * t + q2Q * (t * t)) ≤ 0 :=
      Q.le_congr (Q.eq_refl _) (Q.mul_zero _) (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt h4q2_pos) hle0)
    have hnot := Q.not_le_iff_lt.mpr hprod_pos
    exact hnot hmul_le

/-- **MAIN OUTER DUAL THEOREM:** `outerPoly a g ≥ 0` for ALL `(a, g) ∈ [0, 1]² ∩ ℚ²`.
    Proof: Since `c10 + c21 * (a * g) ≤ c10 + c21 < 0` on `[0, 1]²` and `a + g ≤ 1 + a * g`
    (as `(1 - a)(1 - g) ≥ 0`), `P(a, g) ≥ P(a * g, 1) > 0` identically over `ℚ`. -/
theorem outer_dual_nonneg {a g : Q}
    (ha0 : (0 : Q) ≤ a) (ha1 : a ≤ 1)
    (_hg0 : (0 : Q) ≤ g) (hg1 : g ≤ 1) :
    (0 : Q) ≤ outerPoly a g := by
  let p := a * g
  have hp1 : p ≤ 1 := Q.le_congr (Q.eq_refl p) (Q.mul_one 1)
    (Q.le_trans (Q.mul_le_mul_of_nonneg_left ha0 hg1) (Q.mul_le_mul_of_nonneg_right (by decide) ha1))
  have hc21_nn : (0 : Q) ≤ c21Q := by decide
  have hslope_le : c10Q + c21Q * p ≤ c10Q + c21Q :=
    Q.add_le_add_left c10Q (Q.le_congr (Q.eq_refl _) (Q.mul_one c21Q) (Q.mul_le_mul_of_nonneg_left hc21_nn hp1))
  have hslope_neg : c10Q + c21Q ≤ 0 := by decide
  have hslope_np : c10Q + c21Q * p ≤ 0 := Q.le_trans hslope_le hslope_neg
  -- Prove a + g ≤ 1 + a * g from 0 ≤ (1 - a) * (1 - g)
  have h1a : (0 : Q) ≤ 1 - a := (Q.sub_nonneg_iff 1 a).mpr ha1
  have h1g : (0 : Q) ≤ 1 - g := (Q.sub_nonneg_iff 1 g).mpr hg1
  have hprod_nn : (0 : Q) ≤ (1 - a) * (1 - g) := Q.mul_nonneg h1a h1g
  have hprod_eq : (1 - a) * (1 - g) ≈ (1 + a * g) - (a + g) := by
    show ((1 * a.den - a.num * 1) * (1 * g.den - g.num * 1)) * (((1 * (a.den * g.den)) * (a.den * g.den) : Nat) : Int) =
         ((1 * ((a.den * g.den : Nat) : Int) + a.num * g.num * 1) * ((a.den * g.den : Nat) : Int) -
          (a.num * g.den + g.num * a.den) * ((1 * (a.den * g.den) : Nat) : Int)) * (((1 * a.den) * (1 * g.den) : Nat) : Int)
    simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul, Int.sub_mul, Int.mul_sub, Int.add_mul]
    have e1 : (a.den : Int) * (g.den : Int) * ((a.den : Int) * (g.den : Int) * ((a.den : Int) * (g.den : Int))) =
              (a.den : Int) * (g.den : Int) * ((a.den : Int) * (g.den : Int)) * ((a.den : Int) * (g.den : Int)) := by ac_rfl
    have e2 : ↑a.den * g.num * (↑a.den * ↑g.den * (↑a.den * ↑g.den)) =
              g.num * ↑a.den * (↑a.den * ↑g.den) * (↑a.den * ↑g.den) := by ac_rfl
    have e3 : a.num * ↑g.den * (↑a.den * ↑g.den * (↑a.den * ↑g.den)) =
              a.num * ↑g.den * (↑a.den * ↑g.den) * (↑a.den * ↑g.den) := by ac_rfl
    have e4 : a.num * g.num * (↑a.den * ↑g.den * (↑a.den * ↑g.den)) =
              a.num * g.num * (↑a.den * ↑g.den) * (↑a.den * ↑g.den) := by ac_rfl
    rw [e1, e2, e3, e4]; omega
  have hsum_le : a + g ≤ 1 + p :=
    (Q.sub_nonneg_iff (1 + p) (a + g)).mp (Q.le_congr (Q.eq_refl 0) hprod_eq hprod_nn)
  -- Since c10 + c21*p ≤ 0 and a + g ≤ 1 + p:
  have hstep : (c10Q + c21Q * p) * (1 + p) ≤ (c10Q + c21Q * p) * (a + g) :=
    Q.mul_le_mul_of_nonpos_left hslope_np hsum_le
  have hsym_ge : (c00Q + c11Q * p) + (c10Q + c21Q * p) * (1 + p) ≤ outerPolySym a g :=
    Q.add_le_add_left (c00Q + c11Q * p) hstep
  -- Match (c00 + c11*p) + (c10 + c21*p)*(1 + p) ≈ q0 + q1*p + q2*(p*p)
  have hquad_eq : (c00Q + c11Q * p) + (c10Q + c21Q * p) * (1 + p) ≈ q0Q + q1Q * p + q2Q * (p * p) := by
    have s1 : (c10Q + c21Q * p) * (1 + p) ≈ (c10Q + c21Q * p) + (c10Q * p + c21Q * (p * p)) :=
      Q.eq_trans (Q.mul_add (c10Q + c21Q * p) 1 p) (Q.add_congr (Q.mul_one _)
        (Q.eq_trans (Q.add_mul c10Q (c21Q * p) p) (Q.add_congr (Q.eq_refl _) (Q.mul_assoc c21Q p p))))
    have hrearr : ∀ a0 a1 b0 b1 b2 b3 : Q,
        (a0 + a1) + ((b0 + b1) + (b2 + b3)) ≈ ((a0 + b0) + ((b2 + a1) + b1)) + b3 := by
      intro a0 a1 b0 b1 b2 b3
      -- Verify via 4 steps of add_assoc / add_comm
      have r1 : (a0 + a1) + ((b0 + b1) + (b2 + b3)) ≈ ((a0 + a1) + (b0 + b1)) + (b2 + b3) :=
        Q.eq_symm (Q.add_assoc _ _ _)
      have r2 : ((a0 + a1) + (b0 + b1)) + (b2 + b3) ≈ (((a0 + a1) + (b0 + b1)) + b2) + b3 :=
        Q.eq_symm (Q.add_assoc _ b2 b3)
      have r3 : ((a0 + a1) + (b0 + b1)) + b2 ≈ (a0 + b0) + ((b2 + a1) + b1) := by
        have x1 : (a0 + a1) + (b0 + b1) ≈ (a0 + b0) + (a1 + b1) :=
          Q.eq_trans (Q.add_assoc a0 a1 (b0 + b1))
            (Q.eq_trans (Q.add_congr (Q.eq_refl a0) (Q.eq_symm (Q.add_assoc a1 b0 b1)))
            (Q.eq_trans (Q.add_congr (Q.eq_refl a0) (Q.add_congr (Q.add_comm a1 b0) (Q.eq_refl b1)))
            (Q.eq_trans (Q.add_congr (Q.eq_refl a0) (Q.add_assoc b0 a1 b1))
              (Q.eq_symm (Q.add_assoc a0 b0 (a1 + b1))))))
        have x2 : ((a0 + b0) + (a1 + b1)) + b2 ≈ (a0 + b0) + ((b2 + a1) + b1) :=
          Q.eq_trans (Q.add_assoc (a0 + b0) (a1 + b1) b2)
            (Q.add_congr (Q.eq_refl _)
              (Q.eq_trans (Q.add_comm (a1 + b1) b2) (Q.eq_symm (Q.add_assoc b2 a1 b1))))
        exact Q.eq_trans (Q.add_congr x1 (Q.eq_refl b2)) x2
      exact Q.eq_trans r1 (Q.eq_trans r2 (Q.add_congr r3 (Q.eq_refl b3)))
    have hmid : (c10Q * p + c11Q * p) + c21Q * p ≈ q1Q * p :=
      Q.eq_trans (Q.add_congr (Q.eq_symm (Q.add_mul c10Q c11Q p)) (Q.eq_refl _))
        (Q.eq_symm (Q.add_mul (c10Q + c11Q) c21Q p))
    exact Q.eq_trans (Q.add_congr (Q.eq_refl _) s1)
      (Q.eq_trans (hrearr c00Q (c11Q * p) c10Q (c21Q * p) (c10Q * p) (c21Q * (p * p)))
        (Q.add_congr (Q.add_congr (Q.eq_refl q0Q) hmid) (Q.eq_refl _)))
  have hpos := outer_boundary_pos p
  exact Q.le_congr (Q.eq_refl 0) (Q.eq_symm (outerPoly_eq_sym a g))
    (Q.le_trans (Q.le_of_lt hpos) (Q.le_congr hquad_eq (Q.eq_refl _) hsym_ge))

/-- Atom slacks in the outer dual linear combination: `p000 > 0`, `p100 = p001 > 0`, `p101 = 0`. -/
theorem outer_atom_slacks :
    (0 : Q) < cStarQ ∧
    (0 : Q) ≤ cStarQ - 1 - lam1Q * A0Q ∧
    cStarQ - 2 - (2 : Q) * lam1Q * (A0Q - 1) ≈ 0 := by
  decide

end AllLayerDiamond
