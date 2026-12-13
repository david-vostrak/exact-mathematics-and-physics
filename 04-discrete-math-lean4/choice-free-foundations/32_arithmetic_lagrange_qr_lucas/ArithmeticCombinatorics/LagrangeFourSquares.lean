/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ArithmeticCombinatorics/LagrangeFourSquares.lean
  Pillar 5: Universal Lagrange Four-Square Theorem for all `n : Nat`,
  proved constructively via Euler's Four-Square Identity, constructive
  Pigeonhole (`Core.pigeonhole_common`) for `a^2 + b^2 + 1 ≡ 0 (mod p)`,
  and computable even/odd Euler descent — zero Mathlib, zero Classical.choice.
-/
import ArithmeticCombinatorics.Core

namespace ArithmeticCombinatorics

/-! ### Integer Algebraic & Cancellation Helpers (Choice-Free) -/

/-- Sum of four integer squares. -/
def sumSq4 (q : Int × Int × Int × Int) : Int :=
  q.1 * q.1 + q.2.1 * q.2.1 + q.2.2.1 * q.2.2.1 + q.2.2.2 * q.2.2.2

/-- Sum of four natural-number squares. -/
def sumSq4Nat (q : Nat × Nat × Nat × Nat) : Nat :=
  q.1 * q.1 + q.2.1 * q.2.1 + q.2.2.1 * q.2.2.1 + q.2.2.2 * q.2.2.2

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · exfalso
    by_cases hpos : 0 < x
    · have : 0 < x * x := Int.mul_pos hpos hpos
      omega
    · have hneg : 0 < -x := by omega
      have : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
      rw [Int.neg_mul_neg] at this
      omega

theorem int_mul_left_cancel_pos {k x y : Int} (hk : 0 < k) (h : k * x = k * y) : x = y := by
  have hsub : k * (x - y) = 0 := by
    rw [Int.mul_sub]
    omega
  by_cases hxy : x - y = 0
  · omega
  · exfalso
    by_cases hpos : 0 < x - y
    · have : 0 < k * (x - y) := Int.mul_pos hk hpos
      omega
    · have hneg : 0 < -(x - y) := by omega
      have : 0 < k * (-(x - y)) := Int.mul_pos hk hneg
      rw [Int.mul_neg] at this
      omega

theorem int_lt_of_mul_lt_mul_left_pos {k x y : Int} (hk : 0 < k) (h : k * x < k * y) : x < y := by
  by_cases hlt : x < y
  · exact hlt
  · exfalso
    have hge : 0 ≤ x - y := by omega
    have hmul : 0 ≤ k * (x - y) := Int.mul_nonneg (by omega) hge
    rw [Int.mul_sub] at hmul
    omega

theorem int_sq_lt_of_abs_lt {z M : Int} (hlo : -M < z) (hhi : z < M) : z * z < M * M := by
  have h1 : 0 < M - z := by omega
  have h2 : 0 < M + z := by omega
  have hpos : 0 < (M - z) * (M + z) := Int.mul_pos h1 h2
  have hexp : (M - z) * (M + z) = M * M - z * z := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm z M]
    omega
  omega

theorem int_natAbs_sq (x : Int) : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := by
  rw [Int.natCast_mul]
  by_cases hx : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hx]
  · have hneg : 0 ≤ -x := by omega
    have habs : (x.natAbs : Int) = -x := by
      have := Int.natAbs_of_nonneg hneg
      rw [Int.natAbs_neg] at this
      exact this
    rw [habs, Int.neg_mul_neg]

/-! ### Part 1: Euler's Four-Square Identity (Quaternion Norm Multiplicativity) -/

/-- Brahmagupta-Fibonacci two-square identity (`+` / `-` sign). -/
theorem brahmagupta_sub_add (u v s t : Int) :
    (u * s - v * t) * (u * s - v * t) + (u * t + v * s) * (u * t + v * s) =
    (u * u + v * v) * (s * s + t * t) := by
  have h1 : (u * s - v * t) * (u * s - v * t) =
      (u * u) * (s * s) - 2 * (u * (v * (s * t))) + (v * v) * (t * t) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : (u * s) * (u * s) = (u * u) * (s * s) := by
      rw [Int.mul_assoc, Int.mul_left_comm s u s, ← Int.mul_assoc]
    have e2 : (v * t) * (v * t) = (v * v) * (t * t) := by
      rw [Int.mul_assoc, Int.mul_left_comm t v t, ← Int.mul_assoc]
    have e3 : (u * s) * (v * t) = u * (v * (s * t)) := by
      rw [Int.mul_assoc, Int.mul_left_comm s v t]
    have e4 : (v * t) * (u * s) = u * (v * (s * t)) := by
      rw [Int.mul_comm (v * t) (u * s), e3]
    rw [e1, e2, e3, e4]
    omega
  have h2 : (u * t + v * s) * (u * t + v * s) =
      (u * u) * (t * t) + 2 * (u * (v * (s * t))) + (v * v) * (s * s) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : (u * t) * (u * t) = (u * u) * (t * t) := by
      rw [Int.mul_assoc, Int.mul_left_comm t u t, ← Int.mul_assoc]
    have e2 : (v * s) * (v * s) = (v * v) * (s * s) := by
      rw [Int.mul_assoc, Int.mul_left_comm s v s, ← Int.mul_assoc]
    have e3 : (u * t) * (v * s) = u * (v * (s * t)) := by
      rw [Int.mul_assoc, Int.mul_left_comm t v s, Int.mul_comm t s]
    have e4 : (v * s) * (u * t) = u * (v * (s * t)) := by
      rw [Int.mul_comm (v * s) (u * t), e3]
    rw [e1, e2, e3, e4]
    omega
  have h3 : (u * u + v * v) * (s * s + t * t) =
      (u * u) * (s * s) + (u * u) * (t * t) + (v * v) * (s * s) + (v * v) * (t * t) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  rw [h1, h2, h3]
  omega

/-- Brahmagupta-Fibonacci two-square identity (`+` / `-` swapped). -/
theorem brahmagupta_add_sub (u v s t : Int) :
    (u * s + v * t) * (u * s + v * t) + (u * t - v * s) * (u * t - v * s) =
    (u * u + v * v) * (s * s + t * t) := by
  have h := brahmagupta_sub_add u (-v) s t
  have e1 : u * s - -v * t = u * s + v * t := by rw [Int.neg_mul]; omega
  have e2 : u * t + -v * s = u * t - v * s := by rw [Int.neg_mul]; omega
  have e3 : -v * -v = v * v := Int.neg_mul_neg v v
  rw [e1, e2, e3] at h
  exact h

/-- Computable Euler four-square multiplication (quaternion product). -/
def eulerMul4 (x y : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a1, a2, a3, a4) := x
  let (b1, b2, b3, b4) := y
  ( a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4,
    a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3,
    a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2,
    a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1 )

/-- Computable Euler four-square multiplication on natural-number quadruples. -/
def eulerMul4Nat (x y : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let r := eulerMul4
    ((x.1 : Int), (x.2.1 : Int), (x.2.2.1 : Int), (x.2.2.2 : Int))
    ((y.1 : Int), (y.2.1 : Int), (y.2.2.1 : Int), (y.2.2.2 : Int))
  (r.1.natAbs, r.2.1.natAbs, r.2.2.1.natAbs, r.2.2.2.natAbs)

/-- Cross-term cancellation lemma for Cayley-Dickson decomposition of Euler's identity. -/
theorem euler_cross_cancel (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    -((a1 * b1 - a2 * b2) * (a3 * b3 + a4 * b4)) +
     (a1 * b2 + a2 * b1) * (a3 * b4 - a4 * b3) +
     (a1 * b3 - a2 * b4) * (a3 * b1 + a4 * b2) +
     (a1 * b4 + a2 * b3) * (a4 * b1 - a3 * b2) = 0 := by
  have norm4 : ∀ x y z w : Int, (x * y) * (z * w) = x * (z * (y * w)) := by
    intro x y z w
    rw [Int.mul_assoc, Int.mul_left_comm y z w]
  have t1 : (a1 * b1 - a2 * b2) * (a3 * b3 + a4 * b4) =
      a1 * (a3 * (b1 * b3)) + a1 * (a4 * (b1 * b4)) -
      a2 * (a3 * (b2 * b3)) - a2 * (a4 * (b2 * b4)) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, norm4, norm4, norm4, norm4]
    omega
  have t2 : (a1 * b2 + a2 * b1) * (a3 * b4 - a4 * b3) =
      a1 * (a3 * (b2 * b4)) - a1 * (a4 * (b2 * b3)) +
      a2 * (a3 * (b1 * b4)) - a2 * (a4 * (b1 * b3)) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, norm4, norm4, norm4, norm4]
    omega
  have t3 : (a1 * b3 - a2 * b4) * (a3 * b1 + a4 * b2) =
      a1 * (a3 * (b1 * b3)) + a1 * (a4 * (b2 * b3)) -
      a2 * (a3 * (b1 * b4)) - a2 * (a4 * (b2 * b4)) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, norm4, norm4, norm4, norm4]
    rw [Int.mul_comm b3 b1, Int.mul_comm b3 b2, Int.mul_comm b4 b1, Int.mul_comm b4 b2]
    omega
  have t4 : (a1 * b4 + a2 * b3) * (a4 * b1 - a3 * b2) =
      a1 * (a4 * (b1 * b4)) - a1 * (a3 * (b2 * b4)) +
      a2 * (a4 * (b1 * b3)) - a2 * (a3 * (b2 * b3)) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, norm4, norm4, norm4, norm4]
    rw [Int.mul_comm b4 b1, Int.mul_comm b4 b2, Int.mul_comm b3 b1, Int.mul_comm b3 b2]
    omega
  rw [t1, t2, t3, t4]
  omega

/-- **THEOREM 5A — Euler's Four-Square Identity (over `Int`)**:
    For all integers `a1, a2, a3, a4, b1, b2, b3, b4`,
    `sumSq4 (eulerMul4 (a1, a2, a3, a4) (b1, b2, b3, b4)) = sumSq4 (a1, a2, a3, a4) * sumSq4 (b1, b2, b3, b4)`. -/
theorem euler_four_square_identity (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    sumSq4 (eulerMul4 (a1, a2, a3, a4) (b1, b2, b3, b4)) =
    sumSq4 (a1, a2, a3, a4) * sumSq4 (b1, b2, b3, b4) := by
  let P1 := a1 * b1 - a2 * b2
  let Q1 := a3 * b3 + a4 * b4
  let P2 := a1 * b2 + a2 * b1
  let Q2 := a3 * b4 - a4 * b3
  let P3 := a1 * b3 - a2 * b4
  let Q3 := a3 * b1 + a4 * b2
  let P4 := a1 * b4 + a2 * b3
  let Q4 := a4 * b1 - a3 * b2
  have hc1 : a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4 = P1 - Q1 := by dsimp [P1, Q1]; omega
  have hc2 : a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3 = P2 + Q2 := by dsimp [P2, Q2]; omega
  have hc3 : a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2 = P3 + Q3 := by dsimp [P3, Q3]; omega
  have hc4 : a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1 = P4 + Q4 := by dsimp [P4, Q4]; omega
  have hsq_sub : ∀ u v : Int, (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
    intro u v; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
  have hsq_add : ∀ u v : Int, (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
    intro u v; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega
  have hP12 : P1 * P1 + P2 * P2 = (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) :=
    brahmagupta_sub_add a1 a2 b1 b2
  have hP34 : P3 * P3 + P4 * P4 = (a1 * a1 + a2 * a2) * (b3 * b3 + b4 * b4) :=
    brahmagupta_sub_add a1 a2 b3 b4
  have hQ12 : Q1 * Q1 + Q2 * Q2 = (a3 * a3 + a4 * a4) * (b3 * b3 + b4 * b4) :=
    brahmagupta_add_sub a3 a4 b3 b4
  have hQ34 : Q3 * Q3 + Q4 * Q4 = (a3 * a3 + a4 * a4) * (b1 * b1 + b2 * b2) := by
    have h := brahmagupta_add_sub a3 a4 b1 b2
    have hneg : (a3 * b2 - a4 * b1) * (a3 * b2 - a4 * b1) = Q4 * Q4 := by
      have : a3 * b2 - a4 * b1 = -Q4 := by dsimp [Q4]; omega
      rw [this, Int.neg_mul_neg]
    rw [hneg] at h
    exact h
  have hcross : -(P1 * Q1) + P2 * Q2 + P3 * Q3 + P4 * Q4 = 0 :=
    euler_cross_cancel a1 a2 a3 a4 b1 b2 b3 b4
  have hlhs : sumSq4 (eulerMul4 (a1, a2, a3, a4) (b1, b2, b3, b4)) =
      (P1 * P1 + P2 * P2) + (P3 * P3 + P4 * P4) + (Q1 * Q1 + Q2 * Q2) + (Q3 * Q3 + Q4 * Q4) +
      2 * (-(P1 * Q1) + P2 * Q2 + P3 * Q3 + P4 * Q4) := by
    unfold sumSq4 eulerMul4
    dsimp only
    rw [hc1, hc2, hc3, hc4, hsq_sub P1 Q1, hsq_add P2 Q2, hsq_add P3 Q3, hsq_add P4 Q4]
    omega
  have hrhs : sumSq4 (a1, a2, a3, a4) * sumSq4 (b1, b2, b3, b4) =
      (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) +
      (a1 * a1 + a2 * a2) * (b3 * b3 + b4 * b4) +
      (a3 * a3 + a4 * a4) * (b3 * b3 + b4 * b4) +
      (a3 * a3 + a4 * a4) * (b1 * b1 + b2 * b2) := by
    unfold sumSq4
    dsimp only
    have ha : a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 = (a1 * a1 + a2 * a2) + (a3 * a3 + a4 * a4) := by omega
    have hb : b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4 = (b1 * b1 + b2 * b2) + (b3 * b3 + b4 * b4) := by omega
    rw [ha, hb, Int.add_mul, Int.mul_add (a1 * a1 + a2 * a2), Int.mul_add (a3 * a3 + a4 * a4)]
    omega
  rw [hlhs, hP12, hP34, hQ12, hQ34, hcross, hrhs]
  omega

/-- Conjugate form of Euler's four-square identity (used directly in Euler's odd descent). -/
theorem euler_four_square_identity_conj (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) +
    (a1 * b2 - a2 * b1 + a3 * b4 - a4 * b3) * (a1 * b2 - a2 * b1 + a3 * b4 - a4 * b3) +
    (a1 * b3 - a3 * b1 + a4 * b2 - a2 * b4) * (a1 * b3 - a3 * b1 + a4 * b2 - a2 * b4) +
    (a1 * b4 - a4 * b1 + a2 * b3 - a3 * b2) * (a1 * b4 - a4 * b1 + a2 * b3 - a3 * b2) =
    sumSq4 (a1, a2, a3, a4) * sumSq4 (b1, b2, b3, b4) := by
  have h := euler_four_square_identity a1 a2 a3 a4 b1 (-b2) (-b3) (-b4)
  unfold sumSq4 eulerMul4 at h
  dsimp only at h
  have e1 : a1 * b1 - a2 * -b2 - a3 * -b3 - a4 * -b4 = a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 := by
    rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]; omega
  have e2 : a1 * -b2 + a2 * b1 + a3 * -b4 - a4 * -b3 = -(a1 * b2 - a2 * b1 + a3 * b4 - a4 * b3) := by
    rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]; omega
  have e3 : a1 * -b3 - a2 * -b4 + a3 * b1 + a4 * -b2 = -(a1 * b3 - a3 * b1 + a4 * b2 - a2 * b4) := by
    rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]; omega
  have e4 : a1 * -b4 + a2 * -b3 - a3 * -b2 + a4 * b1 = -(a1 * b4 - a4 * b1 + a2 * b3 - a3 * b2) := by
    rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]; omega
  rw [e1, e2, e3, e4, Int.neg_mul_neg, Int.neg_mul_neg, Int.neg_mul_neg,
      Int.neg_mul_neg, Int.neg_mul_neg, Int.neg_mul_neg] at h
  exact h

/-- Natural-number Euler four-square multiplicativity for `eulerMul4Nat`. -/
theorem euler_four_square_identity_nat (x y : Nat × Nat × Nat × Nat) :
    sumSq4Nat (eulerMul4Nat x y) = sumSq4Nat x * sumSq4Nat y := by
  have hint := euler_four_square_identity
    (x.1 : Int) (x.2.1 : Int) (x.2.2.1 : Int) (x.2.2.2 : Int)
    (y.1 : Int) (y.2.1 : Int) (y.2.2.1 : Int) (y.2.2.2 : Int)
  let r := eulerMul4
    ((x.1 : Int), (x.2.1 : Int), (x.2.2.1 : Int), (x.2.2.2 : Int))
    ((y.1 : Int), (y.2.1 : Int), (y.2.2.1 : Int), (y.2.2.2 : Int))
  have hlhs : ((sumSq4Nat (eulerMul4Nat x y) : Nat) : Int) = sumSq4 r := by
    unfold sumSq4Nat eulerMul4Nat sumSq4
    dsimp only [r]
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_add,
        int_natAbs_sq, int_natAbs_sq, int_natAbs_sq, int_natAbs_sq]
  have hrhs : ((sumSq4Nat x * sumSq4Nat y : Nat) : Int) =
      sumSq4 ((x.1 : Int), (x.2.1 : Int), (x.2.2.1 : Int), (x.2.2.2 : Int)) *
      sumSq4 ((y.1 : Int), (y.2.1 : Int), (y.2.2.1 : Int), (y.2.2.2 : Int)) := by
    unfold sumSq4Nat sumSq4
    simp only [Int.natCast_mul, Int.natCast_add]
  have heq : ((sumSq4Nat (eulerMul4Nat x y) : Nat) : Int) = ((sumSq4Nat x * sumSq4Nat y : Nat) : Int) := by
    rw [hlhs, hrhs]
    exact hint
  omega

/-! ### Part 2: Constructive Pigeonhole for `a^2 + b^2 + 1 ≡ 0 (mod p)` -/

/-- Computable reverse index lookup in `List.range n` for `f i = target`. -/
def findIndexNat : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, _ => 0
  | k + 1, f, target => if f k = target then k else findIndexNat k f target

theorem findIndexNat_spec (n : Nat) (f : Nat → Nat) (target : Nat)
    (hmem : target ∈ (List.range n).map f) :
    findIndexNat n f target < n ∧ f (findIndexNat n f target) = target := by
  induction n with
  | zero =>
    simp at hmem
  | succ k ih =>
    unfold findIndexNat
    split
    · next hfk =>
      exact ⟨Nat.lt_succ_self k, hfk⟩
    · next hfk =>
      have hmem' : target ∈ (List.range k).map f := by
        rw [List.range_succ, List.map_append] at hmem
        cases List.mem_append.mp hmem with
        | inl h => exact h
        | inr h =>
          simp at h
          exact absurd h.symm hfk
      have ⟨hlt, heq⟩ := ih hmem'
      exact ⟨Nat.lt_succ_of_lt hlt, heq⟩

/-- Squares `a^2 mod p` are pairwise distinct for `0 ≤ a ≤ (p - 1) / 2` when `p` is an odd prime. -/
theorem sq_mod_inj_half {p a b : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (ha : a ≤ (p - 1) / 2) (hb : b ≤ (p - 1) / 2)
    (hmod : (a * a) % p = (b * b) % p) : a = b := by
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  have hdvd_diff : ∀ u v : Nat, u ≤ v → v ≤ (p - 1) / 2 → (u * u) % p = (v * v) % p → u = v := by
    intro u v huv hv hmv
    have hdiff : v * v - u * u = (v - u) * (v + u) := by
      have h1 : (v - u) * (v + u) + u * u = v * v := by
        have hvu : v = (v - u) + u := by omega
        calc (v - u) * (v + u) + u * u
            = (v - u) * v + (v - u) * u + u * u := by rw [Nat.mul_add]
          _ = (v - u) * v + ((v - u) * u + u * u) := by rw [Nat.add_assoc]
          _ = (v - u) * v + ((v - u) + u) * u := by rw [← Nat.add_mul]
          _ = (v - u) * v + v * u := by rw [← hvu]
          _ = (v - u) * v + u * v := by rw [Nat.mul_comm v u]
          _ = ((v - u) + u) * v := by rw [← Nat.add_mul]
          _ = v * v := by rw [← hvu]
      omega
    have hle_sq : u * u ≤ v * v := Nat.mul_le_mul huv huv
    have hdvd : p ∣ v * v - u * u := by
      have h1 : v * v = p * (v * v / p) + (v * v) % p := (Nat.div_add_mod (v * v) p).symm
      have h2 : u * u = p * (u * u / p) + (u * u) % p := (Nat.div_add_mod (u * u) p).symm
      have hdiv_le : u * u / p ≤ v * v / p := Nat.div_le_div_right hle_sq
      refine ⟨v * v / p - u * u / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [hdiff] at hdvd
    cases prime_dvd_mul hp hdvd with
    | inl h1 =>
      by_cases h0 : v - u = 0
      · omega
      · exact absurd h1 (prime_not_dvd_of_pos_lt (by omega) (by omega))
    | inr h2 =>
      by_cases h0 : v + u = 0
      · omega
      · exact absurd h2 (prime_not_dvd_of_pos_lt (by omega) (by omega))
  by_cases hab : a ≤ b
  · exact hdvd_diff a b hab hb hmod
  · exact (hdvd_diff b a (by omega) ha hmod.symm).symm

/-- Computable Pigeonhole witness `(a, b)` for `a^2 + b^2 + 1 ≡ 0 (mod p)`. -/
def pigeonholeTwoSqWitness (p : Nat) : Nat × Nat :=
  let h := (p - 1) / 2
  let S := (List.range (h + 1)).map (fun a => (a * a) % p)
  let T := (List.range (h + 1)).map (fun b => p - 1 - (b * b) % p)
  let x := (findCommon S T).getD 0
  let a := findIndexNat (h + 1) (fun i => (i * i) % p) x
  let b := findIndexNat (h + 1) (fun j => p - 1 - (j * j) % p) x
  (a, b)

/-- **THEOREM 5B — Constructive Pigeonhole Congruence (`a^2 + b^2 + 1 ≡ 0 (mod p)`)**:
    For every odd prime `p`, `pigeonholeTwoSqWitness p` returns `(a, b)` with
    `a ≤ (p - 1)/2`, `b ≤ (p - 1)/2`, `p ∣ (a*a + b*b + 1)`, and
    `1 ≤ (a*a + b*b + 1) / p < p`, derived directly from `Core.pigeonhole_common`. -/
theorem pigeonhole_sum_two_squares_plus_one (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    let w := pigeonholeTwoSqWitness p
    w.1 ≤ (p - 1) / 2 ∧
    w.2 ≤ (p - 1) / 2 ∧
    p ∣ (w.1 * w.1 + w.2 * w.2 + 1) ∧
    1 ≤ (w.1 * w.1 + w.2 * w.2 + 1) / p ∧
    (w.1 * w.1 + w.2 * w.2 + 1) / p < p := by
  have hp_pos : 0 < p := prime_pos hp
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  let h := (p - 1) / 2
  let fS : Nat → Nat := fun a => (a * a) % p
  let fT : Nat → Nat := fun b => p - 1 - (b * b) % p
  let S := (List.range (h + 1)).map fS
  let T := (List.range (h + 1)).map fT
  have hS : Nodup S := by
    apply nodup_map_inj (nodup_range (h + 1))
    intro a b ha hb hfa
    have ha' : a ≤ h := by have := List.mem_range.mp ha; omega
    have hb' : b ≤ h := by have := List.mem_range.mp hb; omega
    exact sq_mod_inj_half hp hodd ha' hb' hfa
  have hT : Nodup T := by
    apply nodup_map_inj (nodup_range (h + 1))
    intro a b ha hb hfb
    have ha' : a ≤ h := by have := List.mem_range.mp ha; omega
    have hb' : b ≤ h := by have := List.mem_range.mp hb; omega
    have hra : (a * a) % p < p := Nat.mod_lt _ hp_pos
    have hrb : (b * b) % p < p := Nat.mod_lt _ hp_pos
    have hmod : (a * a) % p = (b * b) % p := by dsimp [fT] at hfb; omega
    exact sq_mod_inj_half hp hodd ha' hb' hmod
  have hSlt : ∀ x, x ∈ S → x < p := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    exact Nat.mod_lt _ hp_pos
  have hTlt : ∀ x, x ∈ T → x < p := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    dsimp [fT]; omega
  have hlen : p < S.length + T.length := by
    simp only [S, T, List.length_map, List.length_range]
    omega
  rcases pigeonhole_common hS hT hSlt hTlt hlen with ⟨x, hfc, hxS, hxT⟩
  have hget : (findCommon S T).getD 0 = x := by rw [hfc]; rfl
  have ha_spec := findIndexNat_spec (h + 1) fS x hxS
  have hb_spec := findIndexNat_spec (h + 1) fT x hxT
  dsimp only [pigeonholeTwoSqWitness]
  change let a := findIndexNat (h + 1) fS ((findCommon S T).getD 0)
    let b := findIndexNat (h + 1) fT ((findCommon S T).getD 0)
    a ≤ h ∧ b ≤ h ∧ p ∣ (a * a + b * b + 1) ∧
    1 ≤ (a * a + b * b + 1) / p ∧ (a * a + b * b + 1) / p < p
  rw [hget]
  dsimp only
  let a := findIndexNat (h + 1) fS x
  let b := findIndexNat (h + 1) fT x
  have hale : a ≤ h := by omega
  have hble : b ≤ h := by omega
  have hrb : (b * b) % p < p := Nat.mod_lt _ hp_pos
  have hsum_rem : (a * a) % p + (b * b) % p + 1 = p := by
    have h1 : (a * a) % p = x := ha_spec.2
    have h2 : p - 1 - (b * b) % p = x := hb_spec.2
    omega
  have hmod0 : (a * a + b * b + 1) % p = 0 := by
    calc (a * a + b * b + 1) % p
        = (((a * a + b * b) % p) + 1 % p) % p := Nat.add_mod _ _ _
      _ = ((((a * a) % p + (b * b) % p) % p) + 1 % p) % p := by rw [Nat.add_mod (a * a) (b * b)]
      _ = (((a * a) % p + (b * b) % p) + 1) % p := (Nat.add_mod _ _ _).symm
      _ = p % p := by rw [hsum_rem]
      _ = 0 := Nat.mod_self p
  have hdvd : p ∣ a * a + b * b + 1 := Nat.dvd_of_mod_eq_zero hmod0
  have hmul_div : p * ((a * a + b * b + 1) / p) = a * a + b * b + 1 := by
    have hdm := Nat.div_add_mod (a * a + b * b + 1) p
    rw [hmod0, Nat.add_zero] at hdm
    exact hdm
  have h1le : 1 ≤ (a * a + b * b + 1) / p := by
    by_cases hz : (a * a + b * b + 1) / p = 0
    · rw [hz, Nat.mul_zero] at hmul_div
      exact absurd hmul_div.symm (Nat.succ_ne_zero _)
    · exact Nat.pos_of_ne_zero hz
  have hlt_p : (a * a + b * b + 1) / p < p := by
    have ha2 : a * a ≤ h * h := Nat.mul_le_mul hale hale
    have hb2 : b * b ≤ h * h := Nat.mul_le_mul hble hble
    have h2h : 2 * h = p - 1 := by omega
    have h4hh : 4 * (h * h) = (p - 1) * (p - 1) := by
      have : (2 * h) * (2 * h) = 4 * (h * h) := by
        calc (2 * h) * (2 * h)
            = 2 * (h * (2 * h)) := Nat.mul_assoc 2 h (2 * h)
          _ = 2 * (2 * (h * h)) := by rw [Nat.mul_left_comm h 2 h]
          _ = (2 * 2) * (h * h) := (Nat.mul_assoc 2 2 (h * h)).symm
          _ = 4 * (h * h) := rfl
      rw [← this, h2h]
    have hpp1 : (p - 1) * (p - 1) + 2 * p = p * p + 1 := by
      have hp1 : p = (p - 1) + 1 := by omega
      calc (p - 1) * (p - 1) + 2 * p
          = (p - 1) * (p - 1) + ((p - 1) + 1) + ((p - 1) + 1) := by omega
        _ = ((p - 1) * (p - 1) + (p - 1) * 1) + ((p - 1) + 1) + 1 := by omega
        _ = (p - 1) * ((p - 1) + 1) + 1 * ((p - 1) + 1) + 1 := by
              rw [← Nat.mul_add, Nat.one_mul]
        _ = ((p - 1) + 1) * ((p - 1) + 1) + 1 := by rw [← Nat.add_mul]
        _ = p * p + 1 := by rw [← hp1]
    have hstrict : a * a + b * b + 1 < p * p := by
      have h4sum : 4 * (a * a + b * b + 1) ≤ 8 * (h * h) + 4 := by omega
      have h8hh : 8 * (h * h) = 2 * (4 * (h * h)) := by omega
      rw [h8hh, h4hh] at h4sum
      have : 4 * (p * p) = 2 * (p * p) + 2 * (p * p) := by omega
      have h2pp : 2 * (p - 1) * (p - 1) + 4 * p = 2 * (p * p) + 2 := by
        rw [Nat.mul_assoc]
        omega
      have hp2_ge : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3
      omega
    cases Nat.lt_or_ge ((a * a + b * b + 1) / p) p with
    | inl hlt => exact hlt
    | inr hge =>
      have hmul : p * p ≤ p * ((a * a + b * b + 1) / p) := Nat.mul_le_mul_left p hge
      omega
  exact ⟨hale, hble, hdvd, h1le, hlt_p⟩

/-! ### Part 3: Constructive Even/Odd Euler Descent -/

/-- Even-multiplier descent step: pair coordinates by parity and halve. -/
def evenDescentQuad (q : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a1, a2, a3, a4) := q
  if a1 % 2 = a2 % 2 then
    ((a1 + a2) / 2, (a1 - a2) / 2, (a3 + a4) / 2, (a3 - a4) / 2)
  else if a1 % 2 = a3 % 2 then
    ((a1 + a3) / 2, (a1 - a3) / 2, (a2 + a4) / 2, (a2 - a4) / 2)
  else
    ((a1 + a4) / 2, (a1 - a4) / 2, (a2 + a3) / 2, (a2 - a3) / 2)

theorem int_sq_emod_two (x : Int) : (x * x) % 2 = x % 2 := by
  let q := x / 2
  have hdiv : 2 * q + x % 2 = x := Int.mul_ediv_add_emod x 2
  have hlt : x % 2 < 2 := Int.emod_lt_of_pos x (by decide)
  have hnn : 0 ≤ x % 2 := Int.emod_nonneg x (by decide)
  have h2q : (2 * q) * (2 * q) = 2 * (2 * (q * q)) := by
    rw [Int.mul_assoc, Int.mul_left_comm q 2 q]
  by_cases h0 : x % 2 = 0
  · have hx : x = 2 * q := by omega
    have hsq : x * x = 0 + 2 * (2 * (q * q)) := by
      rw [hx, h2q]; omega
    rw [hsq, Int.add_mul_emod_self_left, h0]
    rfl
  · have h1 : x % 2 = 1 := by omega
    have hx : x = 2 * q + 1 := by omega
    have hsq : x * x = 1 + 2 * (2 * (q * q) + 2 * q) := by
      rw [hx, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, h2q, Int.mul_add]
      omega
    rw [hsq, Int.add_mul_emod_self_left, h1]
    rfl

theorem pair_half_sq_sum {u v : Int} (hpar : u % 2 = v % 2) :
    2 * (((u + v) / 2) * ((u + v) / 2) + ((u - v) / 2) * ((u - v) / 2)) = u * u + v * v := by
  have hs_mod : (u + v) % 2 = 0 := by omega
  have hd_mod : (u - v) % 2 = 0 := by omega
  have hs : 2 * ((u + v) / 2) = u + v := by
    have := Int.mul_ediv_add_emod (u + v) 2
    omega
  have hd : 2 * ((u - v) / 2) = u - v := by
    have := Int.mul_ediv_add_emod (u - v) 2
    omega
  let s := (u + v) / 2
  let d := (u - v) / 2
  have h4s : 4 * (s * s) = (2 * s) * (2 * s) := by
    calc 4 * (s * s) = (2 * 2) * (s * s) := rfl
      _ = 2 * (2 * (s * s)) := Int.mul_assoc 2 2 (s * s)
      _ = 2 * (s * (2 * s)) := by rw [Int.mul_left_comm 2 s s]
      _ = (2 * s) * (2 * s) := (Int.mul_assoc 2 s (2 * s)).symm
  have h4d : 4 * (d * d) = (2 * d) * (2 * d) := by
    calc 4 * (d * d) = (2 * 2) * (d * d) := rfl
      _ = 2 * (2 * (d * d)) := Int.mul_assoc 2 2 (d * d)
      _ = 2 * (d * (2 * d)) := by rw [Int.mul_left_comm 2 d d]
      _ = (2 * d) * (2 * d) := (Int.mul_assoc 2 d (2 * d)).symm
  have hsum : (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u + v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
    omega
  have h4 : 4 * (s * s + d * d) = 2 * (u * u + v * v) := by
    rw [Int.mul_add, h4s, h4d, hs, hd, hsum]
  dsimp only [s, d] at h4
  omega

theorem evenDescentQuad_spec {p m : Nat} {q : Int × Int × Int × Int}
    (hm2 : 2 ≤ m) (heven : m % 2 = 0)
    (hsum : sumSq4 q = (m : Int) * (p : Int)) :
    1 ≤ m / 2 ∧ m / 2 < m ∧ sumSq4 (evenDescentQuad q) = ((m / 2 : Nat) : Int) * (p : Int) := by
  rcases q with ⟨a1, a2, a3, a4⟩
  have hmod2 : (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4) % 2 = 0 := by
    unfold sumSq4 at hsum
    dsimp only at hsum
    rw [hsum]
    have hm_eq : (m : Int) = 2 * ((m / 2 : Nat) : Int) := by omega
    rw [hm_eq, Int.mul_assoc]
    have : 2 * (((m / 2 : Nat) : Int) * (p : Int)) = 0 + 2 * (((m / 2 : Nat) : Int) * (p : Int)) := by omega
    rw [this, Int.add_mul_emod_self_left]
    rfl
  have hpar_sum : (a1 % 2 + a2 % 2 + a3 % 2 + a4 % 2) % 2 = 0 := by
    have h1 := int_sq_emod_two a1
    have h2 := int_sq_emod_two a2
    have h3 := int_sq_emod_two a3
    have h4 := int_sq_emod_two a4
    omega
  have hr1 : 0 ≤ a1 % 2 ∧ a1 % 2 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hr2 : 0 ≤ a2 % 2 ∧ a2 % 2 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hr3 : 0 ≤ a3 % 2 ∧ a3 % 2 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hr4 : 0 ≤ a4 % 2 ∧ a4 % 2 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have h2sum : 2 * sumSq4 (evenDescentQuad (a1, a2, a3, a4)) = sumSq4 (a1, a2, a3, a4) := by
    unfold evenDescentQuad sumSq4
    dsimp only
    by_cases c12 : a1 % 2 = a2 % 2
    · simp only [c12, ↓reduceIte]
      have c34 : a3 % 2 = a4 % 2 := by omega
      have p1 := pair_half_sq_sum c12
      have p2 := pair_half_sq_sum c34
      omega
    · simp only [c12, ↓reduceIte]
      by_cases c13 : a1 % 2 = a3 % 2
      · simp only [c13, ↓reduceIte]
        have c24 : a2 % 2 = a4 % 2 := by omega
        have p1 := pair_half_sq_sum c13
        have p2 := pair_half_sq_sum c24
        omega
      · simp only [c13, ↓reduceIte]
        have c14 : a1 % 2 = a4 % 2 := by omega
        have c23 : a2 % 2 = a3 % 2 := by omega
        have p1 := pair_half_sq_sum c14
        have p2 := pair_half_sq_sum c23
        omega
  have hm_eq : (m : Int) * (p : Int) = 2 * (((m / 2 : Nat) : Int) * (p : Int)) := by
    have : (m : Int) = 2 * ((m / 2 : Nat) : Int) := by omega
    rw [this, Int.mul_assoc]
  refine ⟨by omega, by omega, ?_⟩
  omega

/-- Balanced residue in `[-(m-1)/2, (m-1)/2]` for odd `m`. -/
def balancedMod (x : Int) (m : Nat) : Int :=
  let r := x % (m : Int)
  if 2 * r > (m : Int) then r - (m : Int) else r

theorem balancedMod_sub_dvd (x : Int) {m : Nat} (_hm : 0 < m) :
    (m : Int) ∣ (x - balancedMod x m) := by
  unfold balancedMod
  dsimp only
  have hdiv : (m : Int) * (x / (m : Int)) + x % (m : Int) = x := Int.mul_ediv_add_emod x (m : Int)
  by_cases c : 2 * (x % (m : Int)) > (m : Int)
  · simp only [c, ↓reduceIte]
    refine ⟨x / (m : Int) + 1, ?_⟩
    rw [Int.mul_add, Int.mul_one]
    omega
  · simp only [c, ↓reduceIte]
    refine ⟨x / (m : Int), ?_⟩
    omega

theorem balancedMod_sq_bound (x : Int) {m : Nat} (hm : 0 < m) (hodd : m % 2 = 1) :
    4 * (balancedMod x m * balancedMod x m) < (m : Int) * (m : Int) := by
  unfold balancedMod
  dsimp only
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hr_nn : 0 ≤ x % (m : Int) := Int.emod_nonneg x (Int.ne_of_gt hm_pos)
  have hr_lt : x % (m : Int) < (m : Int) := Int.emod_lt_of_pos x hm_pos
  have h4eq : ∀ b : Int, 4 * (b * b) = (2 * b) * (2 * b) := by
    intro b
    calc 4 * (b * b) = (2 * 2) * (b * b) := rfl
      _ = 2 * (2 * (b * b)) := Int.mul_assoc 2 2 (b * b)
      _ = 2 * (b * (2 * b)) := by rw [Int.mul_left_comm 2 b b]
      _ = (2 * b) * (2 * b) := (Int.mul_assoc 2 b (2 * b)).symm
  by_cases c : 2 * (x % (m : Int)) > (m : Int)
  · simp only [c, ↓reduceIte]
    rw [h4eq]
    exact int_sq_lt_of_abs_lt (by omega) (by omega)
  · simp only [c, ↓reduceIte]
    rw [h4eq]
    exact int_sq_lt_of_abs_lt (by omega) (by omega)

/-- Odd-multiplier Euler descent step returning `(r, newQuad)`. -/
def oddDescentStep (m : Nat) (q : Int × Int × Int × Int) : Nat × (Int × Int × Int × Int) :=
  let (a1, a2, a3, a4) := q
  let b1 := balancedMod a1 m
  let b2 := balancedMod a2 m
  let b3 := balancedMod a3 m
  let b4 := balancedMod a4 m
  let rInt := (b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4) / (m : Int)
  let c1 := a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4
  let c2 := a1 * b2 - a2 * b1 + a3 * b4 - a4 * b3
  let c3 := a1 * b3 - a3 * b1 + a4 * b2 - a2 * b4
  let c4 := a1 * b4 - a4 * b1 + a2 * b3 - a3 * b2
  (rInt.toNat, (c1 / (m : Int), c2 / (m : Int), c3 / (m : Int), c4 / (m : Int)))

theorem oddDescentStep_spec {p m : Nat} {q : Int × Int × Int × Int}
    (hp : IsPrime p) (hm3 : 3 ≤ m) (hodd : m % 2 = 1) (hmp : m < p)
    (hsum : sumSq4 q = (m : Int) * (p : Int)) :
    let res := oddDescentStep m q
    1 ≤ res.1 ∧ res.1 < m ∧ sumSq4 res.2 = (res.1 : Int) * (p : Int) := by
  rcases q with ⟨a1, a2, a3, a4⟩
  have hm_pos : 0 < m := by omega
  have hm_int_pos : (0 : Int) < (m : Int) := by omega
  let b1 := balancedMod a1 m
  let b2 := balancedMod a2 m
  let b3 := balancedMod a3 m
  let b4 := balancedMod a4 m
  rcases balancedMod_sub_dvd a1 hm_pos with ⟨k1, hk1⟩
  rcases balancedMod_sub_dvd a2 hm_pos with ⟨k2, hk2⟩
  rcases balancedMod_sub_dvd a3 hm_pos with ⟨k3, hk3⟩
  rcases balancedMod_sub_dvd a4 hm_pos with ⟨k4, hk4⟩
  have ha1 : a1 = b1 + (m : Int) * k1 := by dsimp [b1] at hk1 ⊢; omega
  have ha2 : a2 = b2 + (m : Int) * k2 := by dsimp [b2] at hk2 ⊢; omega
  have ha3 : a3 = b3 + (m : Int) * k3 := by dsimp [b3] at hk3 ⊢; omega
  have ha4 : a4 = b4 + (m : Int) * k4 := by dsimp [b4] at hk4 ⊢; omega
  let S := b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4
  -- Show m ∣ S
  have hsq_diff : ∀ b k : Int, (b + (m : Int) * k) * (b + (m : Int) * k) =
      b * b + (m : Int) * (2 * (b * k) + (m : Int) * (k * k)) := by
    intro b k
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : b * ((m : Int) * k) = (m : Int) * (b * k) := Int.mul_left_comm b (m : Int) k
    have e2 : ((m : Int) * k) * b = (m : Int) * (b * k) := by
      rw [Int.mul_assoc, Int.mul_comm k b]
    have e3 : ((m : Int) * k) * ((m : Int) * k) = (m : Int) * ((m : Int) * (k * k)) := by
      rw [Int.mul_assoc, Int.mul_left_comm k (m : Int) k]
    rw [e1, e2, e3, Int.mul_add]
    have e4 : (m : Int) * (2 * (b * k)) = 2 * ((m : Int) * (b * k)) := Int.mul_left_comm (m : Int) 2 (b * k)
    rw [e4]
    omega
  have hS_dvd : (m : Int) ∣ S := by
    unfold sumSq4 at hsum
    dsimp only at hsum
    rw [ha1, ha2, ha3, ha4, hsq_diff, hsq_diff, hsq_diff, hsq_diff] at hsum
    refine ⟨(p : Int) -
        ((2 * (b1 * k1) + (m : Int) * (k1 * k1)) +
         (2 * (b2 * k2) + (m : Int) * (k2 * k2)) +
         (2 * (b3 * k3) + (m : Int) * (k3 * k3)) +
         (2 * (b4 * k4) + (m : Int) * (k4 * k4))), ?_⟩
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]
    dsimp [S]
    omega
  rcases hS_dvd with ⟨rInt, hrInt⟩
  have hS_nonneg : 0 ≤ S := by
    have s1 := int_sq_nonneg b1
    have s2 := int_sq_nonneg b2
    have s3 := int_sq_nonneg b3
    have s4 := int_sq_nonneg b4
    dsimp [S]; omega
  have hr_nonneg : 0 ≤ rInt := by
    by_cases hneg : rInt < 0
    · have : (m : Int) * rInt < 0 := Int.mul_neg_of_pos_of_neg hm_int_pos hneg
      omega
    · omega
  have hr_div : S / (m : Int) = rInt := by
    rw [hrInt, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm_int_pos)]
  have hr_lt_m : rInt < (m : Int) := by
    have h1 := balancedMod_sq_bound a1 hm_pos hodd
    have h2 := balancedMod_sq_bound a2 hm_pos hodd
    have h3 := balancedMod_sq_bound a3 hm_pos hodd
    have h4 := balancedMod_sq_bound a4 hm_pos hodd
    have hS_lt : S < (m : Int) * (m : Int) := by dsimp [S, b1, b2, b3, b4] at *; omega
    rw [hrInt] at hS_lt
    exact int_lt_of_mul_lt_mul_left_pos hm_int_pos hS_lt
  have hr_pos : 0 < rInt := by
    by_cases hr0 : rInt = 0
    · exfalso
      rw [hr0, Int.mul_zero] at hrInt
      have s1 := int_sq_nonneg b1
      have s2 := int_sq_nonneg b2
      have s3 := int_sq_nonneg b3
      have s4 := int_sq_nonneg b4
      have hb1 : b1 = 0 := int_sq_eq_zero (by dsimp [S] at hrInt; omega)
      have hb2 : b2 = 0 := int_sq_eq_zero (by dsimp [S] at hrInt; omega)
      have hb3 : b3 = 0 := int_sq_eq_zero (by dsimp [S] at hrInt; omega)
      have hb4 : b4 = 0 := int_sq_eq_zero (by dsimp [S] at hrInt; omega)
      rw [hb1, Int.zero_add] at ha1
      rw [hb2, Int.zero_add] at ha2
      rw [hb3, Int.zero_add] at ha3
      rw [hb4, Int.zero_add] at ha4
      unfold sumSq4 at hsum
      dsimp only at hsum
      rw [ha1, ha2, ha3, ha4] at hsum
      have hfac : ∀ k : Int, ((m : Int) * k) * ((m : Int) * k) = (m : Int) * ((m : Int) * (k * k)) := by
        intro k; rw [Int.mul_assoc, Int.mul_left_comm k (m : Int) k]
      rw [hfac, hfac, hfac, hfac, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add,
          ← Int.mul_add, ← Int.mul_add, ← Int.mul_add] at hsum
      have hp_eq : (m : Int) * (k1 * k1 + k2 * k2 + k3 * k3 + k4 * k4) = (p : Int) :=
        int_mul_left_cancel_pos hm_int_pos hsum
      have hmdvd : m ∣ p := nat_dvd_of_int_dvd ⟨k1 * k1 + k2 * k2 + k3 * k3 + k4 * k4, hp_eq.symm⟩
      cases hp.2 m hmdvd with
      | inl h1 => omega
      | inr hp' => omega
    · omega
  -- Show m divides c1, c2, c3, c4
  let c1 := a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4
  let c2 := a1 * b2 - a2 * b1 + a3 * b4 - a4 * b3
  let c3 := a1 * b3 - a3 * b1 + a4 * b2 - a2 * b4
  let c4 := a1 * b4 - a4 * b1 + a2 * b3 - a3 * b2
  have hcross_dvd : ∀ bi bj ki kj : Int,
      (bi + (m : Int) * ki) * bj - (bj + (m : Int) * kj) * bi = (m : Int) * (ki * bj - kj * bi) := by
    intro bi bj ki kj
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_assoc, Int.mul_assoc, Int.mul_comm bj bi]
    omega
  have hc1_dvd : (m : Int) ∣ c1 := by
    refine ⟨rInt + k1 * b1 + k2 * b2 + k3 * b3 + k4 * b4, ?_⟩
    dsimp [c1]
    rw [ha1, ha2, ha3, ha4, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, ← hrInt]
    dsimp [S]
    omega
  have hc2_dvd : (m : Int) ∣ c2 := by
    refine ⟨(k1 * b2 - k2 * b1) + (k3 * b4 - k4 * b3), ?_⟩
    dsimp [c2]
    have e1 := hcross_dvd b1 b2 k1 k2
    have e2 := hcross_dvd b3 b4 k3 k4
    rw [ha1, ha2, ha3, ha4, Int.mul_add]
    omega
  have hc3_dvd : (m : Int) ∣ c3 := by
    refine ⟨(k1 * b3 - k3 * b1) + (k4 * b2 - k2 * b4), ?_⟩
    dsimp [c3]
    have e1 := hcross_dvd b1 b3 k1 k3
    have e2 := hcross_dvd b4 b2 k4 k2
    rw [ha1, ha2, ha3, ha4, Int.mul_add]
    omega
  have hc4_dvd : (m : Int) ∣ c4 := by
    refine ⟨(k1 * b4 - k4 * b1) + (k2 * b3 - k3 * b2), ?_⟩
    dsimp [c4]
    have e1 := hcross_dvd b1 b4 k1 k4
    have e2 := hcross_dvd b2 b3 k2 k3
    rw [ha1, ha2, ha3, ha4, Int.mul_add]
    omega
  have hdiv_exact : ∀ c : Int, (m : Int) ∣ c → (m : Int) * (c / (m : Int)) = c := by
    intro c ⟨t, ht⟩
    rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm_int_pos)]
  have hd1 := hdiv_exact c1 hc1_dvd
  have hd2 := hdiv_exact c2 hc2_dvd
  have hd3 := hdiv_exact c3 hc3_dvd
  have hd4 := hdiv_exact c4 hc4_dvd
  let d1 := c1 / (m : Int)
  let d2 := c2 / (m : Int)
  let d3 := c3 / (m : Int)
  let d4 := c4 / (m : Int)
  have heuler := euler_four_square_identity_conj a1 a2 a3 a4 b1 b2 b3 b4
  change c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 = sumSq4 (a1, a2, a3, a4) * sumSq4 (b1, b2, b3, b4) at heuler
  have hsb : sumSq4 (b1, b2, b3, b4) = (m : Int) * rInt := hrInt
  rw [hsum, hsb, ← hd1, ← hd2, ← hd3, ← hd4] at heuler
  have hsq_m : ∀ d : Int, ((m : Int) * d) * ((m : Int) * d) = ((m : Int) * (m : Int)) * (d * d) := by
    intro d
    rw [Int.mul_assoc, Int.mul_left_comm d (m : Int) d, ← Int.mul_assoc]
  rw [hsq_m, hsq_m, hsq_m, hsq_m, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add] at heuler
  have hrhs_re : ((m : Int) * (p : Int)) * ((m : Int) * rInt) = ((m : Int) * (m : Int)) * (rInt * (p : Int)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (p : Int) (m : Int) rInt, ← Int.mul_assoc, Int.mul_comm (p : Int) rInt]
  rw [hrhs_re] at heuler
  have hm2_pos : 0 < (m : Int) * (m : Int) := Int.mul_pos hm_int_pos hm_int_pos
  have hsum_d : d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 = rInt * (p : Int) :=
    int_mul_left_cancel_pos hm2_pos heuler
  have hr_toNat : ((rInt.toNat : Nat) : Int) = rInt := Int.toNat_of_nonneg hr_nonneg
  dsimp only [oddDescentStep]
  change 1 ≤ ((S / (m : Int)).toNat) ∧ ((S / (m : Int)).toNat) < m ∧
    sumSq4 (d1, d2, d3, d4) = (((S / (m : Int)).toNat : Nat) : Int) * (p : Int)
  rw [hr_div, hr_toNat]
  refine ⟨by omega, by omega, hsum_d⟩

/-- Unified computable even/odd descent step. -/
def descentStep (m : Nat) (q : Int × Int × Int × Int) : Nat × (Int × Int × Int × Int) :=
  if m % 2 = 0 then (m / 2, evenDescentQuad q) else oddDescentStep m q

/-- Computable Euler descent loop reducing `sumSq4 q = m * p` down to `m = 1`. -/
def descentLoop (m : Nat) (q : Int × Int × Int × Int) : Int × Int × Int × Int :=
  if _hm : m ≤ 1 then q
  else
    let next := descentStep m q
    if _hlt : next.1 < m then
      descentLoop next.1 next.2
    else q
termination_by m

/-- **THEOREM 5C — Constructive Even/Odd Euler Descent (`four_square_descent_prime`)**:
    For every odd prime `p`, every multiplier `1 ≤ m < p`, and every quadruple `q`
    with `sumSq4 q = m * p`, `descentLoop m q` produces a quadruple whose sum of squares is `p`. -/
theorem four_square_descent_prime (p m : Nat) (q : Int × Int × Int × Int)
    (hp : IsPrime p) (hm1 : 1 ≤ m) (hmp : m < p)
    (hsum : sumSq4 q = (m : Int) * (p : Int)) :
    sumSq4 (descentLoop m q) = (p : Int) := by
  unfold descentLoop
  by_cases hm : m ≤ 1
  · simp only [hm, ↓reduceDIte]
    have hm_eq : m = 1 := by omega
    rw [hm_eq] at hsum
    simpa using hsum
  · simp only [hm, ↓reduceDIte]
    have hm2 : 2 ≤ m := by omega
    have hstep : 1 ≤ (descentStep m q).1 ∧ (descentStep m q).1 < m ∧
        sumSq4 (descentStep m q).2 = ((descentStep m q).1 : Int) * (p : Int) := by
      unfold descentStep
      by_cases heven : m % 2 = 0
      · simp only [heven, ↓reduceIte]
        exact evenDescentQuad_spec hm2 heven hsum
      · simp only [heven, ↓reduceIte]
        have hodd : m % 2 = 1 := by omega
        have hm3 : 3 ≤ m := by omega
        exact oddDescentStep_spec hp hm3 hodd hmp hsum
    have hlt : (descentStep m q).1 < m := hstep.2.1
    simp only [hlt, ↓reduceDIte]
    exact four_square_descent_prime p (descentStep m q).1 (descentStep m q).2 hp
      hstep.1 (Nat.lt_trans hlt hmp) hstep.2.2
termination_by m

/-! ### Part 4: Computable Prime Witness & Universal Lagrange Four-Square Theorem -/

/-- Computable four-square decomposition witness for any prime `p`. -/
def primeFourSquaresWitness (p : Nat) : Nat × Nat × Nat × Nat :=
  if p = 2 then (1, 1, 0, 0)
  else
    let w := pigeonholeTwoSqWitness p
    let m := (w.1 * w.1 + w.2 * w.2 + 1) / p
    let r := descentLoop m ((w.1 : Int), (w.2 : Int), 1, 0)
    (r.1.natAbs, r.2.1.natAbs, r.2.2.1.natAbs, r.2.2.2.natAbs)

theorem primeFourSquaresWitness_spec {p : Nat} (hp : IsPrime p) :
    sumSq4Nat (primeFourSquaresWitness p) = p := by
  unfold primeFourSquaresWitness
  by_cases hp2 : p = 2
  · subst hp2; rfl
  · simp only [hp2, ↓reduceIte]
    have hodd : p % 2 = 1 := prime_odd_of_ne_two hp hp2
    have hph := pigeonhole_sum_two_squares_plus_one p hp hodd
    dsimp only at hph
    let w := pigeonholeTwoSqWitness p
    let m := (w.1 * w.1 + w.2 * w.2 + 1) / p
    have hm_mul : m * p = w.1 * w.1 + w.2 * w.2 + 1 := by
      have hdiv := Nat.div_add_mod (w.1 * w.1 + w.2 * w.2 + 1) p
      have hmod0 : (w.1 * w.1 + w.2 * w.2 + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hph.2.2.1
      rw [hmod0, Nat.add_zero, Nat.mul_comm] at hdiv
      exact hdiv
    have hinit : sumSq4 ((w.1 : Int), (w.2 : Int), 1, 0) = (m : Int) * (p : Int) := by
      unfold sumSq4
      dsimp only
      have hcast : ((m * p : Nat) : Int) = ((w.1 * w.1 + w.2 * w.2 + 1 : Nat) : Int) :=
        congrArg Nat.cast hm_mul
      simp only [Int.natCast_mul, Int.natCast_add] at hcast
      omega
    have hdesc := four_square_descent_prime p m ((w.1 : Int), (w.2 : Int), 1, 0)
      hp hph.2.2.2.1 hph.2.2.2.2 hinit
    let r := descentLoop m ((w.1 : Int), (w.2 : Int), 1, 0)
    have hnat : ((sumSq4Nat (r.1.natAbs, r.2.1.natAbs, r.2.2.1.natAbs, r.2.2.2.natAbs) : Nat) : Int) =
        sumSq4 r := by
      unfold sumSq4Nat sumSq4
      dsimp only
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_add,
          int_natAbs_sq, int_natAbs_sq, int_natAbs_sq, int_natAbs_sq]
    have heq : ((sumSq4Nat (r.1.natAbs, r.2.1.natAbs, r.2.2.1.natAbs, r.2.2.2.natAbs) : Nat) : Int) =
        (p : Int) := hnat.trans hdesc
    exact Int.ofNat.inj heq

/-- Computable universal four-square witness for every `n : Nat`. -/
def lagrangeWitness (n : Nat) : Nat × Nat × Nat × Nat :=
  if _h0 : n = 0 then (0, 0, 0, 0)
  else if _h1 : n = 1 then (1, 0, 0, 0)
  else
    let p := minFac n
    let wp := primeFourSquaresWitness p
    let wq := lagrangeWitness (n / p)
    eulerMul4Nat wp wq
termination_by n
decreasing_by
  have hn2 : 2 ≤ n := by omega
  have hp2 : 2 ≤ minFac n := minFac_ge_two hn2
  exact Nat.div_lt_self (by omega) hp2

/-- Correctness certificate for the computable witness `lagrangeWitness n`. -/
theorem lagrangeWitness_spec (n : Nat) :
    sumSq4Nat (lagrangeWitness n) = n := by
  unfold lagrangeWitness
  by_cases h0 : n = 0
  · subst h0; rfl
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : n = 1
    · subst h1; rfl
    · simp only [h1, ↓reduceDIte]
      have hn2 : 2 ≤ n := by omega
      have hp : IsPrime (minFac n) := minFac_prime hn2
      have hp2 : 2 ≤ minFac n := minFac_ge_two hn2
      have hdiv_lt : n / minFac n < n := Nat.div_lt_self (by omega) hp2
      have hmul : minFac n * (n / minFac n) = n := by
        have hdm := Nat.div_add_mod n (minFac n)
        have hmod0 : n % minFac n = 0 := Nat.mod_eq_zero_of_dvd (minFac_dvd hn2)
        omega
      rw [euler_four_square_identity_nat, primeFourSquaresWitness_spec hp,
          lagrangeWitness_spec (n / minFac n), hmul]
termination_by n

/-- **THEOREM 5D — Universal Lagrange Four-Square Theorem**:
    Every natural number `n : Nat` is the sum of four squares of natural numbers:
    `∃ a b c d : Nat, a * a + b * b + c * c + d * d = n`. -/
theorem lagrange_four_squares_all_n (n : Nat) :
    ∃ a b c d : Nat, a * a + b * b + c * c + d * d = n := by
  let w := lagrangeWitness n
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2, lagrangeWitness_spec n⟩

end ArithmeticCombinatorics
