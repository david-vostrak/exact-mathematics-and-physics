-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
-- Copyright 2026 David Vostřák
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
--
-- Self-Contained Constructive Choice-Free CAT(0) Core (Init-only, Zero Mathlib,
-- Zero Classical.choice, Zero sorry, Zero native_decide).

set_option linter.unusedSimpArgs false

namespace UniversalGP.RatCat0Core

/-! ## Section 1: Choice-Free Integer Algebra & Weighted Triangle Inequality -/

theorem rc_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem rc_le_of_mul_pos_left {k a b : Int} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hgt : k * b < k * a := Int.mul_lt_mul_of_pos_left hlt hk
    omega

theorem rc_le_of_mul_pos_right {k a b : Int} (hk : 0 < k) (h : a * k ≤ b * k) : a ≤ b := by
  rw [Int.mul_comm a k, Int.mul_comm b k] at h
  exact rc_le_of_mul_pos_left hk h

theorem rc_eq_of_mul_pos_right {k a b : Int} (hk : 0 < k) (h : a * k = b * k) : a = b :=
  Int.le_antisymm (rc_le_of_mul_pos_right hk (Int.le_of_eq h))
    (rc_le_of_mul_pos_right hk (Int.le_of_eq h.symm))

theorem rc_le_of_sq_le_sq_nonneg {a b : Int} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have ha : 0 < a := by omega
    have h1 : b * b ≤ b * a := Int.mul_le_mul_of_nonneg_left (by omega) hb
    have h2 : b * a < a * a := Int.mul_lt_mul_of_pos_right hlt ha
    omega

theorem rc_weighted_tri_2_exact {a b c p q : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hp : 0 < p) (_hq : 0 < q)
    (htri : (a + b - c) * (a + b - c) ≤ 4 * (a * b)) :
    p * q * c ≤ (p + q) * (q * a + p * b) := by
  let t := c - a - b
  have ht_sq : t * t ≤ 4 * (a * b) := by
    have hneg : a + b - c = -t := by dsimp only [t]; omega
    rw [hneg, Int.neg_mul_neg] at htri
    exact htri
  have hrhs_nn : 0 ≤ q * q * a + p * p * b := by
    have t1 : 0 ≤ q * q * a := Int.mul_nonneg (rc_sq_nonneg q) ha
    have t2 : 0 ≤ p * p * b := Int.mul_nonneg (rc_sq_nonneg p) hb
    omega
  have hsq_bound :
      (p * q * t) * (p * q * t) ≤ (q * q * a + p * p * b) * (q * q * a + p * p * b) := by
    have hdiff_sq : 0 ≤ (q * q * a - p * p * b) * (q * q * a - p * p * b) := rc_sq_nonneg _
    have hpq2_nn : 0 ≤ (p * q) * (p * q) := rc_sq_nonneg _
    have hrem_nn : 0 ≤ (p * q) * (p * q) * (4 * (a * b) - t * t) :=
      Int.mul_nonneg hpq2_nn (by omega)
    have hident :
        (q * q * a + p * p * b) * (q * q * a + p * p * b) - (p * q * t) * (p * q * t) =
        (q * q * a - p * p * b) * (q * q * a - p * p * b) +
        (p * q) * (p * q) * (4 * (a * b) - t * t) := by
      have eL : (q * q * a + p * p * b) * (q * q * a + p * p * b) -
          (q * q * a - p * p * b) * (q * q * a - p * p * b) =
          4 * ((q * q * a) * (p * p * b)) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
            Int.mul_comm (p * p * b) (q * q * a)]
        omega
      have eT : (p * q * t) * (p * q * t) = (p * q) * (p * q) * (t * t) := by ac_rfl
      have e4 : (p * q) * (p * q) * (4 * (a * b)) = 4 * ((q * q * a) * (p * p * b)) := by ac_rfl
      rw [Int.mul_sub ((p * q) * (p * q)), eT, e4]
      omega
    omega
  have hlin : p * q * t ≤ q * q * a + p * p * b :=
    rc_le_of_sq_le_sq_nonneg hrhs_nn hsq_bound
  have hpt : p * q * t = p * q * c - p * q * (a + b) := by
    dsimp only [t]
    have hs : c - a - b = c - (a + b) := by omega
    rw [hs, Int.mul_sub]
  have hbase : (p + q) * (q * a + p * b) - p * q * (a + b) = q * q * a + p * p * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : p * (q * a) = p * q * a := (Int.mul_assoc p q a).symm
    have e2 : q * (p * b) = p * q * b := by rw [← Int.mul_assoc, Int.mul_comm q p]
    have e3 : q * (q * a) = q * q * a := (Int.mul_assoc q q a).symm
    have e4 : p * (p * b) = p * p * b := (Int.mul_assoc p p b).symm
    rw [e1, e2, e3, e4]; omega
  omega

/-- Exact AM-GM elimination for integer Reshetnyak inequalities:
    if `0 ≤ A`, `0 ≤ C`, and `∀ u v > 0, 2*u*v*B ≤ u^2*A + v^2*C`, then `B ≤ 0 ∨ B*B ≤ A*C`. -/
theorem rc_amgm_elim {A B C : Int} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ u v : Int, 0 < u → 0 < v → 2 * u * v * B ≤ u * u * A + v * v * C) :
    B ≤ 0 ∨ B * B ≤ A * C := by
  by_cases hB : B ≤ 0
  · exact Or.inl hB
  · right
    have hBpos : 0 < B := by omega
    by_cases hA0 : A = 0
    · subst hA0
      have h1 := h (C + 1) 1 (by omega) (by decide)
      have hmul : 2 * (C + 1) * 1 * B = 2 * B * C + 2 * B := by
        rw [Int.mul_one, Int.mul_add, Int.mul_one, Int.add_mul]; ac_rfl
      have h0 : (C + 1) * (C + 1) * 0 + 1 * 1 * C = C := by omega
      rw [hmul, h0] at h1
      have h2BC : C ≤ 2 * B * C := by
        have h2B1 : 1 ≤ 2 * B := by omega
        have := Int.mul_le_mul_of_nonneg_right h2B1 hC
        omega
      omega
    · have hApos : 0 < A := by omega
      have h1 := h B A hBpos hApos
      have e1 : 2 * B * A * B = A * (B * B) + A * (B * B) := by
        have : 2 * B * A * B = 2 * (A * (B * B)) := by ac_rfl
        omega
      have e2 : B * B * A = A * (B * B) := by ac_rfl
      have e3 : A * A * C = A * (A * C) := by ac_rfl
      rw [e1, e2, e3] at h1
      exact rc_le_of_mul_pos_left hApos (by omega)

/-! ## Section 2: Constructive Rationals `QRat` & Non-Degenerate `RatCat0Sq` -/

structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def qOfInt (z : Int) : QRat := ⟨z, 1, by decide⟩
def qZero : QRat := qOfInt 0
def qOne : QRat := qOfInt 1
def qAdd (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def qSub (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def qMul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def qSq (a : QRat) : QRat := qMul a a
def qSmul (c : Int) (a : QRat) : QRat := ⟨c * a.num, a.den, a.den_pos⟩
def qDivPos (a : QRat) (d : Nat) (hd : 0 < d) : QRat :=
  ⟨a.num, a.den * d, Nat.mul_pos a.den_pos hd⟩

def qEq (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def qLe (a b : QRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qLt (a b : QRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def qScaled (K : Nat) (a : QRat) (z : Int) : Prop :=
  z * (a.den : Int) = a.num * (K : Int)

def qClear (K : Nat) (a : QRat) : Int :=
  a.num * ((K / a.den : Nat) : Int)

theorem qScaled_clear {K : Nat} (a : QRat) (hd : a.den ∣ K) :
    qScaled K a (qClear K a) := by
  unfold qScaled qClear
  have hmul : (K / a.den) * a.den = K := Nat.div_mul_cancel hd
  have hcast : ((K / a.den : Nat) : Int) * (a.den : Int) = (K : Int) := by
    rw [← Int.natCast_mul, hmul]
  rw [Int.mul_assoc, hcast]

theorem qScaled_zero (K : Nat) : qScaled K qZero 0 := by
  unfold qScaled qZero qOfInt; simp

theorem qScaled_add {K : Nat} {a b : QRat} {za zb : Int}
    (ha : qScaled K a za) (hb : qScaled K b zb) :
    qScaled K (qAdd a b) (za + zb) := by
  unfold qScaled at ha hb ⊢; unfold qAdd; dsimp only
  rw [Int.natCast_mul, Int.add_mul, Int.add_mul]
  have e1 : za * ((a.den : Int) * (b.den : Int)) = (za * (a.den : Int)) * (b.den : Int) := by ac_rfl
  have e2 : zb * ((a.den : Int) * (b.den : Int)) = (zb * (b.den : Int)) * (a.den : Int) := by ac_rfl
  have e3 : a.num * (b.den : Int) * (K : Int) = (a.num * (K : Int)) * (b.den : Int) := by ac_rfl
  have e4 : b.num * (a.den : Int) * (K : Int) = (b.num * (K : Int)) * (a.den : Int) := by ac_rfl
  rw [e1, e2, e3, e4, ha, hb]

theorem qScaled_sub {K : Nat} {a b : QRat} {za zb : Int}
    (ha : qScaled K a za) (hb : qScaled K b zb) :
    qScaled K (qSub a b) (za - zb) := by
  unfold qScaled at ha hb ⊢; unfold qSub; dsimp only
  rw [Int.natCast_mul, Int.sub_mul, Int.sub_mul]
  have e1 : za * ((a.den : Int) * (b.den : Int)) = (za * (a.den : Int)) * (b.den : Int) := by ac_rfl
  have e2 : zb * ((a.den : Int) * (b.den : Int)) = (zb * (b.den : Int)) * (a.den : Int) := by ac_rfl
  have e3 : a.num * (b.den : Int) * (K : Int) = (a.num * (K : Int)) * (b.den : Int) := by ac_rfl
  have e4 : b.num * (a.den : Int) * (K : Int) = (b.num * (K : Int)) * (a.den : Int) := by ac_rfl
  rw [e1, e2, e3, e4, ha, hb]

theorem qScaled_smul {K : Nat} (c : Int) {a : QRat} {za : Int}
    (ha : qScaled K a za) :
    qScaled K (qSmul c a) (c * za) := by
  unfold qScaled at ha ⊢; unfold qSmul; dsimp only
  rw [Int.mul_assoc, ha, Int.mul_assoc]

theorem qScaled_mul {K : Nat} {a b : QRat} {za zb : Int}
    (ha : qScaled K a za) (hb : qScaled K b zb) :
    qScaled (K * K) (qMul a b) (za * zb) := by
  unfold qScaled at ha hb ⊢; unfold qMul; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul]
  have e1 : za * zb * ((a.den : Int) * (b.den : Int)) = (za * (a.den : Int)) * (zb * (b.den : Int)) := by ac_rfl
  have e2 : a.num * b.num * ((K : Int) * (K : Int)) = (a.num * (K : Int)) * (b.num * (K : Int)) := by ac_rfl
  rw [e1, e2, ha, hb]

theorem qScaled_sq {K : Nat} {a : QRat} {za : Int}
    (ha : qScaled K a za) :
    qScaled (K * K) (qSq a) (za * za) :=
  qScaled_mul ha ha

theorem qScaled_scale_up {K : Nat} (d : Nat) {a : QRat} {za : Int}
    (ha : qScaled K a za) :
    qScaled (K * d) a (za * (d : Int)) := by
  unfold qScaled at ha ⊢
  rw [Int.natCast_mul]
  have e1 : za * (d : Int) * (a.den : Int) = (za * (a.den : Int)) * (d : Int) := by ac_rfl
  have e2 : a.num * ((K : Int) * (d : Int)) = (a.num * (K : Int)) * (d : Int) := by ac_rfl
  rw [e1, e2, ha]

theorem qScaled_divPos {K d : Nat} {a : QRat} {za : Int}
    (ha : qScaled K a za) (hd : 0 < d) :
    qScaled (K * d) (qDivPos a d hd) za := by
  unfold qScaled at ha ⊢; unfold qDivPos; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul]
  have e1 : za * ((a.den : Int) * (d : Int)) = (za * (a.den : Int)) * (d : Int) := by ac_rfl
  have e2 : a.num * ((K : Int) * (d : Int)) = (a.num * (K : Int)) * (d : Int) := by ac_rfl
  rw [e1, e2, ha]

theorem qEq_iff_qScaled {K : Nat} (hK : 0 < K) {a b : QRat} {za zb : Int}
    (ha : qScaled K a za) (hb : qScaled K b zb) :
    qEq a b ↔ za = zb := by
  unfold qScaled at ha hb; unfold qEq
  have hKpos : (0 : Int) < (K : Int) := by omega
  have ha_pos : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hb_pos : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  constructor
  · intro heq
    have hm : za * ((a.den : Int) * (b.den : Int)) = zb * ((a.den : Int) * (b.den : Int)) := by
      have e1 : za * ((a.den : Int) * (b.den : Int)) = (za * (a.den : Int)) * (b.den : Int) := by ac_rfl
      have e2 : zb * ((a.den : Int) * (b.den : Int)) = (zb * (b.den : Int)) * (a.den : Int) := by ac_rfl
      rw [e1, e2, ha, hb]
      have e3 : a.num * (K : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (K : Int) := by ac_rfl
      have e4 : b.num * (K : Int) * (a.den : Int) = (b.num * (a.den : Int)) * (K : Int) := by ac_rfl
      rw [e3, e4, heq]
    exact rc_eq_of_mul_pos_right (Int.mul_pos ha_pos hb_pos) hm
  · intro heq
    have hm : (a.num * (b.den : Int)) * (K : Int) = (b.num * (a.den : Int)) * (K : Int) := by
      have e1 : (a.num * (b.den : Int)) * (K : Int) = (a.num * (K : Int)) * (b.den : Int) := by ac_rfl
      have e2 : (b.num * (a.den : Int)) * (K : Int) = (b.num * (K : Int)) * (a.den : Int) := by ac_rfl
      rw [e1, e2, ← ha, ← hb, heq]; ac_rfl
    exact rc_eq_of_mul_pos_right hKpos hm

theorem qLe_iff_qScaled {K : Nat} (hK : 0 < K) {a b : QRat} {za zb : Int}
    (ha : qScaled K a za) (hb : qScaled K b zb) :
    qLe a b ↔ za ≤ zb := by
  unfold qScaled at ha hb; unfold qLe
  have hKpos : (0 : Int) < (K : Int) := by omega
  have ha_pos : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hb_pos : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  constructor
  · intro hle
    have hm : za * ((a.den : Int) * (b.den : Int)) ≤ zb * ((a.den : Int) * (b.den : Int)) := by
      have e1 : za * ((a.den : Int) * (b.den : Int)) = (za * (a.den : Int)) * (b.den : Int) := by ac_rfl
      have e2 : zb * ((a.den : Int) * (b.den : Int)) = (zb * (b.den : Int)) * (a.den : Int) := by ac_rfl
      rw [e1, e2, ha, hb]
      have e3 : a.num * (K : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (K : Int) := by ac_rfl
      have e4 : b.num * (K : Int) * (a.den : Int) = (b.num * (a.den : Int)) * (K : Int) := by ac_rfl
      rw [e3, e4]
      exact Int.mul_le_mul_of_nonneg_right hle (by omega)
    exact rc_le_of_mul_pos_right (Int.mul_pos ha_pos hb_pos) hm
  · intro hle
    have hm : (a.num * (b.den : Int)) * (K : Int) ≤ (b.num * (a.den : Int)) * (K : Int) := by
      have e1 : (a.num * (b.den : Int)) * (K : Int) = (a.num * (K : Int)) * (b.den : Int) := by ac_rfl
      have e2 : (b.num * (a.den : Int)) * (K : Int) = (b.num * (K : Int)) * (a.den : Int) := by ac_rfl
      rw [e1, e2, ← ha, ← hb]
      have e3 : za * (a.den : Int) * (b.den : Int) = za * ((a.den : Int) * (b.den : Int)) := by ac_rfl
      have e4 : zb * (b.den : Int) * (a.den : Int) = zb * ((a.den : Int) * (b.den : Int)) := by ac_rfl
      rw [e3, e4]
      exact Int.mul_le_mul_of_nonneg_right hle (Int.mul_nonneg (by omega) (by omega))
    exact rc_le_of_mul_pos_right hKpos hm

def qListDenProd : List QRat → Nat
  | [] => 1
  | q :: qs => q.den * qListDenProd qs

theorem qListDenProd_pos : ∀ L : List QRat, 0 < qListDenProd L
  | [] => by decide
  | q :: qs => Nat.mul_pos q.den_pos (qListDenProd_pos qs)

theorem qListDenProd_dvd : ∀ (L : List QRat) (q : QRat), q ∈ L → q.den ∣ qListDenProd L
  | [], _, h => nomatch h
  | a :: qs, q, h => by
    cases h with
    | head => exact Nat.dvd_mul_right a.den (qListDenProd qs)
    | tail _ hmem => exact Nat.dvd_mul_left_of_dvd (qListDenProd_dvd qs q hmem) a.den

def qMatDenProd (n : Nat) (D : Fin n → Fin n → QRat) : Nat :=
  qListDenProd ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => D u v)

theorem qMatDenProd_pos (n : Nat) (D : Fin n → Fin n → QRat) : 0 < qMatDenProd n D :=
  qListDenProd_pos _

theorem qMatDenProd_dvd (n : Nat) (D : Fin n → Fin n → QRat) (u v : Fin n) :
    (D u v).den ∣ qMatDenProd n D := by
  apply qListDenProd_dvd
  rw [List.mem_flatMap]
  refine ⟨u, List.mem_finRange u, ?_⟩
  rw [List.mem_map]
  exact ⟨v, List.mem_finRange v, rfl⟩

/-- Non-degenerate ordered-field CAT(0) squared-metric space over `QRat`. -/
structure RatCat0Sq (V : Type) where
  d2 : V → V → QRat
  d2_nonneg : ∀ x y, qLe qZero (d2 x y)
  d2_symm : ∀ x y, qEq (d2 x y) (d2 y x)
  d2_self : ∀ x, qEq (d2 x x) qZero
  sq_tri : ∀ x y z,
    qLe (qSq (qSub (qAdd (d2 x y) (d2 y z)) (d2 x z))) (qSmul 4 (qMul (d2 x y) (d2 y z)))
  geod : (ln ld : Int) → 0 ≤ ln → ln ≤ ld → 0 < ld → V → V → V
  cn_ineq : ∀ (ln ld : Int) (h0 : 0 ≤ ln) (h1 : ln ≤ ld) (hpos : 0 < ld) (x y z : V),
    qLe (qAdd (qSmul (ld * ld) (d2 x (geod ln ld h0 h1 hpos y z))) (qSmul (ln * (ld - ln)) (d2 y z)))
        (qAdd (qSmul (ld * (ld - ln)) (d2 x y)) (qSmul (ld * ln) (d2 x z)))
  geod_convex : ∀ (ln ld : Int) (h0 : 0 ≤ ln) (h1 : ln ≤ ld) (hpos : 0 < ld) (c m n : V),
    qLe (qSmul (ld * ld) (d2 (geod ln ld h0 h1 hpos c m) (geod ln ld h0 h1 hpos c n)))
        (qSmul (ln * ln) (d2 m n))

/-! Explicit inhabited non-degenerate witness: the rational line `(QRat, (x - y)^2)`. -/

def ratLineD2 (x y : QRat) : QRat := qSq (qSub x y)

def ratLineGeod (ln ld : Int) (hpos : 0 < ld) (y z : QRat) : QRat :=
  qDivPos (qAdd (qSmul (ld - ln) y) (qSmul ln z)) ld.toNat (by omega)

theorem ratLine_sq_tri (x y z : QRat) :
    qLe (qSq (qSub (qAdd (ratLineD2 x y) (ratLineD2 y z)) (ratLineD2 x z)))
        (qSmul 4 (qMul (ratLineD2 x y) (ratLineD2 y z))) := by
  let K := qListDenProd [x, y, z]
  have hK : 0 < K := qListDenProd_pos _
  have hK2 : 0 < K * K := Nat.mul_pos hK hK
  have hK4 : 0 < (K * K) * (K * K) := Nat.mul_pos hK2 hK2
  have hx := qScaled_clear (K := K) x (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have hy := qScaled_clear (K := K) y (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have hz := qScaled_clear (K := K) z (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have dxy := qScaled_sq (qScaled_sub hx hy)
  have dyz := qScaled_sq (qScaled_sub hy hz)
  have dxz := qScaled_sq (qScaled_sub hx hz)
  refine (qLe_iff_qScaled hK4 (qScaled_sq (qScaled_sub (qScaled_add dxy dyz) dxz))
    (qScaled_smul 4 (qScaled_mul dxy dyz))).mpr ?_
  let u := qClear K x - qClear K y
  let v := qClear K y - qClear K z
  have huv : qClear K x - qClear K z = u + v := by dsimp only [u, v]; omega
  rw [huv]
  have h1 : u * u + v * v - (u + v) * (u + v) = -(2 * (u * v)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega
  rw [h1, Int.neg_mul_neg]
  have h2 : 2 * (u * v) * (2 * (u * v)) = 4 * (u * u * (v * v)) := by ac_rfl
  rw [h2]; exact Int.le_refl _

theorem ratLine_cn_ineq (ln ld : Int) (_h0 : 0 ≤ ln) (_h1 : ln ≤ ld) (hpos : 0 < ld) (x y z : QRat) :
    qLe (qAdd (qSmul (ld * ld) (ratLineD2 x (ratLineGeod ln ld hpos y z)))
              (qSmul (ln * (ld - ln)) (ratLineD2 y z)))
        (qAdd (qSmul (ld * (ld - ln)) (ratLineD2 x y))
              (qSmul (ld * ln) (ratLineD2 x z))) := by
  let K := qListDenProd [x, y, z]
  have hK : 0 < K := qListDenProd_pos _
  have hd_pos : 0 < ld.toNat := by omega
  have hKd : 0 < K * ld.toNat := Nat.mul_pos hK hd_pos
  have hKd2 : 0 < (K * ld.toNat) * (K * ld.toNat) := Nat.mul_pos hKd hKd
  have hx := qScaled_clear (K := K) x (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have hy := qScaled_clear (K := K) y (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have hz := qScaled_clear (K := K) z (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have hx_up := qScaled_scale_up ld.toNat hx
  have hy_up := qScaled_scale_up ld.toNat hy
  have hz_up := qScaled_scale_up ld.toNat hz
  have hg := qScaled_divPos (qScaled_add (qScaled_smul (ld - ln) hy) (qScaled_smul ln hz)) hd_pos
  have dxg := qScaled_sq (qScaled_sub hx_up hg)
  have dyz := qScaled_sq (qScaled_sub hy_up hz_up)
  have dxy := qScaled_sq (qScaled_sub hx_up hy_up)
  have dxz := qScaled_sq (qScaled_sub hx_up hz_up)
  have hld_cast : (ld.toNat : Int) = ld := by omega
  have hL := qScaled_add (qScaled_smul (ld * ld) dxg) (qScaled_smul (ln * (ld - ln)) dyz)
  have hR := qScaled_add (qScaled_smul (ld * (ld - ln)) dxy) (qScaled_smul (ld * ln) dxz)
  refine (qLe_iff_qScaled hKd2 hL hR).mpr ?_
  rw [hld_cast]
  let a := qClear K x - qClear K y
  let b := qClear K x - qClear K z
  have h1 : qClear K x * ld - ((ld - ln) * qClear K y + ln * qClear K z) = (ld - ln) * a + ln * b := by
    dsimp only [a, b]
    rw [Int.mul_sub (ld - ln), Int.mul_sub ln]
    have hsplit : (ld - ln) * qClear K x = ld * qClear K x - ln * qClear K x := Int.sub_mul ld ln (qClear K x)
    have hx_split : qClear K x * ld = ld * qClear K x := Int.mul_comm _ _
    rw [hsplit, hx_split]; omega
  have h2 : qClear K y * ld - qClear K z * ld = ld * (b - a) := by
    dsimp only [a, b]
    rw [Int.mul_sub ld, Int.mul_sub ld, Int.mul_sub ld, Int.mul_comm (qClear K y) ld, Int.mul_comm (qClear K z) ld]
    omega
  have h3 : qClear K x * ld - qClear K y * ld = ld * a := by
    dsimp only [a]; rw [← Int.sub_mul, Int.mul_comm]
  have h4 : qClear K x * ld - qClear K z * ld = ld * b := by
    dsimp only [b]; rw [← Int.sub_mul, Int.mul_comm]
  rw [h1, h2, h3, h4]
  let t := ld - ln
  have hld_eq : ld = t + ln := by dsimp only [t]; omega
  have hcore : ((t * a + ln * b) * (t * a + ln * b)) + ln * t * ((b - a) * (b - a)) =
      (t + ln) * t * (a * a) + (t + ln) * ln * (b * b) := by
    have p1 : (t * a + ln * b) * (t * a + ln * b) =
        t * t * (a * a) + 2 * (ln * t * (a * b)) + ln * ln * (b * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have e1 : t * a * (t * a) = t * t * (a * a) := by ac_rfl
      have e2 : ln * b * (ln * b) = ln * ln * (b * b) := by ac_rfl
      have e3 : t * a * (ln * b) = ln * t * (a * b) := by ac_rfl
      have e4 : ln * b * (t * a) = ln * t * (a * b) := by ac_rfl
      rw [e1, e2, e3, e4]; omega
    have p2 : ln * t * ((b - a) * (b - a)) =
        ln * t * (b * b) - 2 * (ln * t * (a * b)) + ln * t * (a * a) := by
      have sq : (b - a) * (b - a) = b * b - 2 * (a * b) + a * a := by
        rw [Int.sub_mul b a, Int.mul_sub b b a, Int.mul_sub a b a, Int.mul_comm b a]; omega
      rw [sq, Int.mul_add, Int.mul_sub]
      have e : ln * t * (2 * (a * b)) = 2 * (ln * t * (a * b)) := by ac_rfl
      rw [e]
    have p3 : (t + ln) * t * (a * a) = t * t * (a * a) + ln * t * (a * a) := by
      rw [Int.add_mul t ln, Int.add_mul]
    have p4 : (t + ln) * ln * (b * b) = ln * t * (b * b) + ln * ln * (b * b) := by
      rw [Int.add_mul t ln, Int.add_mul]
      have e : t * ln * (b * b) = ln * t * (b * b) := by ac_rfl
      rw [e]
    rw [p1, p2, p3, p4]; omega
  have hscaled := congrArg (fun z => (ld * ld) * z) hcore
  rw [← hld_eq] at hscaled
  have s1 : ld * ld * ((t * a + ln * b) * (t * a + ln * b) + ln * t * ((b - a) * (b - a))) =
      ld * ld * ((t * a + ln * b) * (t * a + ln * b)) + ln * t * (ld * (b - a) * (ld * (b - a))) := by
    rw [Int.mul_add]; congr 1; ac_rfl
  have s2 : ld * ld * (ld * t * (a * a) + ld * ln * (b * b)) =
      ld * t * (ld * a * (ld * a)) + ld * ln * (ld * b * (ld * b)) := by
    rw [Int.mul_add]; congr 1 <;> ac_rfl
  rw [s1, s2] at hscaled
  exact Int.le_of_eq hscaled

theorem ratLine_geod_convex (ln ld : Int) (_h0 : 0 ≤ ln) (_h1 : ln ≤ ld) (hpos : 0 < ld) (c m n : QRat) :
    qLe (qSmul (ld * ld) (ratLineD2 (ratLineGeod ln ld hpos c m) (ratLineGeod ln ld hpos c n)))
        (qSmul (ln * ln) (ratLineD2 m n)) := by
  let K := qListDenProd [c, m, n]
  have hK : 0 < K := qListDenProd_pos _
  have hd_pos : 0 < ld.toNat := by omega
  have hKd : 0 < K * ld.toNat := Nat.mul_pos hK hd_pos
  have hKd2 : 0 < (K * ld.toNat) * (K * ld.toNat) := Nat.mul_pos hKd hKd
  have hc := qScaled_clear (K := K) c (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have hm := qScaled_clear (K := K) m (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have hn := qScaled_clear (K := K) n (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have gm := qScaled_divPos (qScaled_add (qScaled_smul (ld - ln) hc) (qScaled_smul ln hm)) hd_pos
  have gn := qScaled_divPos (qScaled_add (qScaled_smul (ld - ln) hc) (qScaled_smul ln hn)) hd_pos
  have hm_up := qScaled_scale_up ld.toNat hm
  have hn_up := qScaled_scale_up ld.toNat hn
  have hL := qScaled_smul (ld * ld) (qScaled_sq (qScaled_sub gm gn))
  have hR := qScaled_smul (ln * ln) (qScaled_sq (qScaled_sub hm_up hn_up))
  refine (qLe_iff_qScaled hKd2 hL hR).mpr ?_
  have hld_cast : (ld.toNat : Int) = ld := by omega
  rw [hld_cast]
  have e1 : (ld - ln) * qClear K c + ln * qClear K m - ((ld - ln) * qClear K c + ln * qClear K n) =
      ln * (qClear K m - qClear K n) := by rw [Int.mul_sub]; omega
  have e2 : qClear K m * ld - qClear K n * ld = ld * (qClear K m - qClear K n) := by
    rw [← Int.sub_mul, Int.mul_comm]
  rw [e1, e2]
  have eqv : ld * ld * (ln * (qClear K m - qClear K n) * (ln * (qClear K m - qClear K n))) =
      ln * ln * (ld * (qClear K m - qClear K n) * (ld * (qClear K m - qClear K n))) := by ac_rfl
  exact Int.le_of_eq eqv

def ratLine_isRatCat0Sq : RatCat0Sq QRat where
  d2 := ratLineD2
  d2_nonneg := fun x y => by
    let K := qListDenProd [x, y]
    have hK : 0 < K := qListDenProd_pos _
    have hx := qScaled_clear (K := K) x (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
    have hy := qScaled_clear (K := K) y (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
    exact (qLe_iff_qScaled (Nat.mul_pos hK hK) (qScaled_zero (K * K)) (qScaled_sq (qScaled_sub hx hy))).mpr (rc_sq_nonneg _)
  d2_symm := fun x y => by
    let K := qListDenProd [x, y]
    have hK : 0 < K := qListDenProd_pos _
    have hx := qScaled_clear (K := K) x (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
    have hy := qScaled_clear (K := K) y (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
    refine (qEq_iff_qScaled (Nat.mul_pos hK hK) (qScaled_sq (qScaled_sub hx hy)) (qScaled_sq (qScaled_sub hy hx))).mpr ?_
    have hneg : qClear K x - qClear K y = -(qClear K y - qClear K x) := by omega
    rw [hneg, Int.neg_mul_neg]
  d2_self := fun x => by
    let K := x.den
    have hK : 0 < K := x.den_pos
    have hx := qScaled_clear (K := K) x (Nat.dvd_refl _)
    refine (qEq_iff_qScaled (Nat.mul_pos hK hK) (qScaled_sq (qScaled_sub hx hx)) (qScaled_zero (K * K))).mpr ?_
    have h0 : qClear K x - qClear K x = 0 := by omega
    rw [h0]; rfl
  sq_tri := ratLine_sq_tri
  geod := fun ln ld _ _ hpos y z => ratLineGeod ln ld hpos y z
  cn_ineq := ratLine_cn_ineq
  geod_convex := ratLine_geod_convex

theorem ratLine_nondegenerate :
    qEq (ratLine_isRatCat0Sq.d2 qZero qOne) qOne ∧
    qLt qZero (ratLine_isRatCat0Sq.d2 qZero qOne) := by
  unfold qEq qLt ratLine_isRatCat0Sq ratLineD2 qSq qMul qSub qZero qOne qOfInt
  exact ⟨by decide, by decide⟩

/-- Weighted Berg-Nikolaev / Reshetnyak 4-point inequality derived directly from `RatCat0Sq`. -/
theorem ratCat0_reshetnyak_weighted {V : Type} (S : RatCat0Sq V)
    (a b c d : V) (p q : Int) (hp : 0 < p) (hq : 0 < q) :
    qLe (qSmul (p * q) (qSub (qSub (qAdd (S.d2 a c) (S.d2 b d)) (S.d2 a b)) (S.d2 c d)))
        (qAdd (qSmul (p * p) (S.d2 b c)) (qSmul (q * q) (S.d2 a d))) := by
  let L := p + q
  have hL : 0 < L := by omega
  let m := S.geod p L (by omega) (by omega) hL a c
  let K := qListDenProd
    [S.d2 a c, S.d2 b d, S.d2 a b, S.d2 c d, S.d2 b c, S.d2 a d,
     S.d2 b m, S.d2 d m, S.d2 m d, S.d2 b a, S.d2 d a, S.d2 d c]
  have hK : 0 < K := qListDenProd_pos _
  have hKK : 0 < K * K := Nat.mul_pos hK hK
  have cac := qScaled_clear (K := K) (S.d2 a c) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cbd := qScaled_clear (K := K) (S.d2 b d) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cab := qScaled_clear (K := K) (S.d2 a b) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have ccd := qScaled_clear (K := K) (S.d2 c d) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cbc := qScaled_clear (K := K) (S.d2 b c) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cad := qScaled_clear (K := K) (S.d2 a d) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cbm := qScaled_clear (K := K) (S.d2 b m) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cdm := qScaled_clear (K := K) (S.d2 d m) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cmd := qScaled_clear (K := K) (S.d2 m d) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cba := qScaled_clear (K := K) (S.d2 b a) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cda := qScaled_clear (K := K) (S.d2 d a) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cdc := qScaled_clear (K := K) (S.d2 d c) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have hbm_nn := (qLe_iff_qScaled hK (qScaled_zero K) cbm).mp (S.d2_nonneg b m)
  have hmd_nn := (qLe_iff_qScaled hK (qScaled_zero K) cmd).mp (S.d2_nonneg m d)
  have hsym_ba := (qEq_iff_qScaled hK cba cab).mp (S.d2_symm b a)
  have hsym_da := (qEq_iff_qScaled hK cda cad).mp (S.d2_symm d a)
  have hsym_dc := (qEq_iff_qScaled hK cdc ccd).mp (S.d2_symm d c)
  have hsym_md := (qEq_iff_qScaled hK cmd cdm).mp (S.d2_symm m d)
  have hcnB := (qLe_iff_qScaled hK
    (qScaled_add (qScaled_smul (L * L) cbm) (qScaled_smul (p * (L - p)) cac))
    (qScaled_add (qScaled_smul (L * (L - p)) cba) (qScaled_smul (L * p) cbc))).mp
    (S.cn_ineq p L (by omega) (by omega) hL b a c)
  have hcnD := (qLe_iff_qScaled hK
    (qScaled_add (qScaled_smul (L * L) cdm) (qScaled_smul (p * (L - p)) cac))
    (qScaled_add (qScaled_smul (L * (L - p)) cda) (qScaled_smul (L * p) cdc))).mp
    (S.cn_ineq p L (by omega) (by omega) hL d a c)
  have htri_raw := (qLe_iff_qScaled hKK
    (qScaled_sq (qScaled_sub (qScaled_add cbm cmd) cbd))
    (qScaled_smul 4 (qScaled_mul cbm cmd))).mp (S.sq_tri b m d)
  have htri := rc_weighted_tri_2_exact hbm_nn hmd_nn hq hp htri_raw
  have hLp : L - p = q := by dsimp only [L]; omega
  rw [hLp, hsym_ba] at hcnB
  rw [hLp, hsym_da, hsym_dc] at hcnD
  rw [hsym_md] at htri
  have h1 := Int.mul_le_mul_of_nonneg_left hcnB (by omega : 0 ≤ p)
  have h2 := Int.mul_le_mul_of_nonneg_left hcnD (by omega : 0 ≤ q)
  have htriL := Int.mul_le_mul_of_nonneg_left htri (by omega : 0 ≤ L)
  have e_tri_lhs : L * (q * p * qClear K (S.d2 b d)) = L * (p * q * qClear K (S.d2 b d)) := by ac_rfl
  have e_tri_rhs : L * ((q + p) * (p * qClear K (S.d2 b m) + q * qClear K (S.d2 d m))) =
      p * (L * L * qClear K (S.d2 b m)) + q * (L * L * qClear K (S.d2 d m)) := by
    have hqp : q + p = L := by dsimp only [L]; omega
    rw [hqp, Int.mul_add, Int.mul_add]
    have t1 : L * (L * (p * qClear K (S.d2 b m))) = p * (L * L * qClear K (S.d2 b m)) := by ac_rfl
    have t2 : L * (L * (q * qClear K (S.d2 d m))) = q * (L * L * qClear K (S.d2 d m)) := by ac_rfl
    rw [t1, t2]
  have e_ac : p * (p * q * qClear K (S.d2 a c)) + q * (p * q * qClear K (S.d2 a c)) =
      L * (p * q * qClear K (S.d2 a c)) := by rw [← Int.add_mul]
  have e_ab : p * (L * q * qClear K (S.d2 a b)) = L * (p * q * qClear K (S.d2 a b)) := by ac_rfl
  have e_cd : q * (L * p * qClear K (S.d2 c d)) = L * (p * q * qClear K (S.d2 c d)) := by ac_rfl
  have e_bc : p * (L * p * qClear K (S.d2 b c)) = L * (p * p * qClear K (S.d2 b c)) := by ac_rfl
  have e_ad : q * (L * q * qClear K (S.d2 a d)) = L * (q * q * qClear K (S.d2 a d)) := by ac_rfl
  rw [Int.mul_add p, Int.mul_add p, e_ab, e_bc] at h1
  rw [Int.mul_add q, Int.mul_add q, e_ad, e_cd] at h2
  rw [e_tri_lhs, e_tri_rhs] at htriL
  have hscaled : L * (p * q * (qClear K (S.d2 a c) + qClear K (S.d2 b d) -
        qClear K (S.d2 a b) - qClear K (S.d2 c d))) ≤
      L * (p * p * qClear K (S.d2 b c) + q * q * qClear K (S.d2 a d)) := by
    have eL : L * (p * q * (qClear K (S.d2 a c) + qClear K (S.d2 b d) -
          qClear K (S.d2 a b) - qClear K (S.d2 c d))) =
        L * (p * q * qClear K (S.d2 a c)) + L * (p * q * qClear K (S.d2 b d)) -
        L * (p * q * qClear K (S.d2 a b)) - L * (p * q * qClear K (S.d2 c d)) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
    have eR : L * (p * p * qClear K (S.d2 b c) + q * q * qClear K (S.d2 a d)) =
        L * (p * p * qClear K (S.d2 b c)) + L * (q * q * qClear K (S.d2 a d)) := Int.mul_add ..
    rw [eL, eR]; omega
  have hfin := rc_le_of_mul_pos_left hL hscaled
  exact (qLe_iff_qScaled hK
    (qScaled_smul (p * q) (qScaled_sub (qScaled_sub (qScaled_add cac cbd) cab) ccd))
    (qScaled_add (qScaled_smul (p * p) cbc) (qScaled_smul (q * q) cad))).mpr hfin

/-- 3-point squared triangle inequality `d2(a, c) ≤ 2*d2(a, b) + 2*d2(b, c)` derived directly from `RatCat0Sq`. -/
theorem ratCat0_tri_2 {V : Type} (S : RatCat0Sq V) (a b c : V) :
    qLe (S.d2 a c) (qAdd (qSmul 2 (S.d2 a b)) (qSmul 2 (S.d2 b c))) := by
  let K := qListDenProd [S.d2 a b, S.d2 b c, S.d2 a c]
  have hK : 0 < K := qListDenProd_pos _
  have hKK : 0 < K * K := Nat.mul_pos hK hK
  have cab := qScaled_clear (K := K) (S.d2 a b) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cbc := qScaled_clear (K := K) (S.d2 b c) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have cac := qScaled_clear (K := K) (S.d2 a c) (by dsimp only [K]; exact qListDenProd_dvd _ _ (by simp))
  have hab_nn := (qLe_iff_qScaled hK (qScaled_zero K) cab).mp (S.d2_nonneg a b)
  have hbc_nn := (qLe_iff_qScaled hK (qScaled_zero K) cbc).mp (S.d2_nonneg b c)
  have htri_raw := (qLe_iff_qScaled hKK
    (qScaled_sq (qScaled_sub (qScaled_add cab cbc) cac))
    (qScaled_smul 4 (qScaled_mul cab cbc))).mp (S.sq_tri a b c)
  have h2 := rc_weighted_tri_2_exact hab_nn hbc_nn (by decide : (0 : Int) < 1) (by decide : (0 : Int) < 1) htri_raw
  have hsimp : qClear K (S.d2 a c) ≤ 2 * qClear K (S.d2 a b) + 2 * qClear K (S.d2 b c) := by omega
  exact (qLe_iff_qScaled hK cac (qScaled_add (qScaled_smul 2 cab) (qScaled_smul 2 cbc))).mpr hsimp

/-! ## Section 3: Choice-Free Finite Summation Helpers -/

def qListSum {α : Type} (xs : List α) (f : α → QRat) : QRat :=
  xs.foldr (fun x acc => qAdd (f x) acc) qZero

def qFinSum (n : Nat) (f : Fin n → QRat) : QRat :=
  qListSum (List.finRange n) f

def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

def finSumInt (n : Nat) (f : Fin n → Int) : Int :=
  listSumInt ((List.finRange n).map f)

theorem qScaled_listSum {α : Type} (K : Nat) (xs : List α) (f : α → QRat) (g : α → Int)
    (h : ∀ x ∈ xs, qScaled K (f x) (g x)) :
    qScaled K (qListSum xs f) (listSumInt (xs.map g)) := by
  induction xs with
  | nil => exact qScaled_zero K
  | cons a tl ih =>
    simp only [qListSum, List.foldr_cons, List.map, listSumInt]
    exact qScaled_add (h a (List.Mem.head tl)) (ih (fun x hx => h x (List.Mem.tail a hx)))

theorem qScaled_finSum (K : Nat) (n : Nat) (f : Fin n → QRat) (g : Fin n → Int)
    (h : ∀ i : Fin n, qScaled K (f i) (g i)) :
    qScaled K (qFinSum n f) (finSumInt n g) :=
  qScaled_listSum K (List.finRange n) f g (fun i _ => h i)

theorem listSumInt_map_add {α : Type} (f g : α → Int) :
    ∀ l : List α, listSumInt (l.map fun x => f x + g x) = listSumInt (l.map f) + listSumInt (l.map g)
  | [] => rfl
  | a :: l => by simp only [List.map, listSumInt]; rw [listSumInt_map_add f g l]; omega

theorem listSumInt_map_sub {α : Type} (f g : α → Int) :
    ∀ l : List α, listSumInt (l.map fun x => f x - g x) = listSumInt (l.map f) - listSumInt (l.map g)
  | [] => rfl
  | a :: l => by simp only [List.map, listSumInt]; rw [listSumInt_map_sub f g l]; omega

theorem listSumInt_map_mul_left {α : Type} (c : Int) (f : α → Int) :
    ∀ l : List α, listSumInt (l.map fun x => c * f x) = c * listSumInt (l.map f)
  | [] => (Int.mul_zero c).symm
  | a :: l => by simp only [List.map, listSumInt]; rw [listSumInt_map_mul_left c f l, Int.mul_add]

theorem listSumInt_map_mul_right {α : Type} (c : Int) (f : α → Int) :
    ∀ l : List α, listSumInt (l.map fun x => f x * c) = listSumInt (l.map f) * c
  | [] => (Int.zero_mul c).symm
  | a :: l => by simp only [List.map, listSumInt]; rw [listSumInt_map_mul_right c f l, Int.add_mul]

theorem listSumInt_map_nonneg {α : Type} (f : α → Int) :
    ∀ l : List α, (∀ x ∈ l, 0 ≤ f x) → 0 ≤ listSumInt (l.map f)
  | [], _ => Int.le_refl 0
  | a :: l, h => by
    simp only [List.map, listSumInt]
    have ha := h a (List.Mem.head l)
    have hl := listSumInt_map_nonneg f l (fun x hx => h x (List.Mem.tail a hx))
    omega

theorem listSumInt_map_le {α : Type} (f g : α → Int) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → listSumInt (l.map f) ≤ listSumInt (l.map g)
  | [], _ => Int.le_refl 0
  | a :: l, h => by
    simp only [List.map, listSumInt]
    have ha := h a (List.Mem.head l)
    have hl := listSumInt_map_le f g l (fun x hx => h x (List.Mem.tail a hx))
    omega

theorem listSumInt_map_congr {α : Type} (f g : α → Int) :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → listSumInt (l.map f) = listSumInt (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map, listSumInt]
    rw [h a (List.Mem.head l), listSumInt_map_congr f g l (fun x hx => h x (List.Mem.tail a hx))]

theorem listSumInt_map_zero {α : Type} : ∀ l : List α, listSumInt (l.map fun _ => (0 : Int)) = 0
  | [] => rfl
  | _ :: l => by simp only [List.map, listSumInt]; rw [listSumInt_map_zero l]; omega

theorem listSumInt_swap {α β : Type} (f : α → β → Int) :
    ∀ (la : List α) (lb : List β),
      listSumInt (la.map fun a => listSumInt (lb.map fun b => f a b)) =
      listSumInt (lb.map fun b => listSumInt (la.map fun a => f a b))
  | [], lb => by simp only [List.map, listSumInt]; exact (listSumInt_map_zero lb).symm
  | a :: la, lb => by simp only [List.map, listSumInt]; rw [listSumInt_swap f la lb, ← listSumInt_map_add]

theorem finSumInt_add (n : Nat) (f g : Fin n → Int) :
    finSumInt n (fun i => f i + g i) = finSumInt n f + finSumInt n g :=
  listSumInt_map_add f g (List.finRange n)

theorem finSumInt_sub (n : Nat) (f g : Fin n → Int) :
    finSumInt n (fun i => f i - g i) = finSumInt n f - finSumInt n g :=
  listSumInt_map_sub f g (List.finRange n)

theorem finSumInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSumInt n (fun i => c * f i) = c * finSumInt n f :=
  listSumInt_map_mul_left c f (List.finRange n)

theorem finSumInt_mul_right (n : Nat) (c : Int) (f : Fin n → Int) :
    finSumInt n (fun i => f i * c) = finSumInt n f * c :=
  listSumInt_map_mul_right c f (List.finRange n)

theorem finSumInt_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ finSumInt n f :=
  listSumInt_map_nonneg f (List.finRange n) (fun x _ => h x)

theorem finSumInt_le (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) : finSumInt n f ≤ finSumInt n g :=
  listSumInt_map_le f g (List.finRange n) (fun x _ => h x)

theorem finSumInt_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) : finSumInt n f = finSumInt n g :=
  listSumInt_map_congr f g (List.finRange n) (fun x _ => h x)

theorem finSumInt_zero (n : Nat) : finSumInt n (fun _ => 0) = 0 :=
  listSumInt_map_zero (List.finRange n)

theorem finSumInt_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    finSumInt m (fun i => finSumInt n (fun j => f i j)) =
    finSumInt n (fun j => finSumInt m (fun i => f i j)) :=
  listSumInt_swap f (List.finRange m) (List.finRange n)

theorem listSumInt_single_aux (n : Nat) (x : Fin n) (v : Int) :
    ∀ (l : List (Fin n)), l.Nodup →
      listSumInt (l.map fun i => if i = x then v else 0) = if x ∈ l then v else 0
  | [], _ => rfl
  | a :: l, hnd => by
    simp only [List.map, listSumInt]
    have hnot : a ∉ l := (List.nodup_cons.mp hnd).1
    have hndl : l.Nodup := (List.nodup_cons.mp hnd).2
    rw [listSumInt_single_aux n x v l hndl]
    by_cases hax : a = x
    · subst hax; simp [hnot]
    · have hne : x ≠ a := fun h => hax h.symm; simp [hax, hne]

theorem finSumInt_single (n : Nat) (x : Fin n) (v : Int) :
    finSumInt n (fun i => if i = x then v else 0) = v := by
  unfold finSumInt
  rw [listSumInt_single_aux n x v (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem finSumInt_eq_zero_imp {n : Nat} (f : Fin n → Int)
    (hnn : ∀ i, 0 ≤ f i) (h0 : finSumInt n f = 0) (x : Fin n) : f x = 0 := by
  have hle : finSumInt n (fun i => if i = x then f x else 0) ≤ finSumInt n f := by
    apply finSumInt_le; intro i
    by_cases h : i = x
    · subst h; simp
    · simp [h, hnn i]
  rw [finSumInt_single, h0] at hle
  have hfx := hnn x
  omega

theorem finSumInt_eq_one_unique {n : Nat} (f : Fin n → Int)
    (hnn : ∀ i, 0 ≤ f i) (h1 : finSumInt n f = 1) (x y : Fin n) (hx : f x = 1) (hne : y ≠ x) :
    f y = 0 := by
  have hsub : finSumInt n (fun i => if i = x then (1 : Int) else if i = y then f y else 0) ≤ finSumInt n f := by
    apply finSumInt_le; intro i
    by_cases hix : i = x
    · subst hix; simp [hx]
    · by_cases hiy : i = y
      · subst hiy; simp [hix]
      · simp [hix, hiy, hnn i]
  have hcalc : finSumInt n (fun i => if i = x then (1 : Int) else if i = y then f y else 0) = 1 + f y := by
    have hadd : finSumInt n (fun i => if i = x then (1 : Int) else if i = y then f y else 0) =
        finSumInt n (fun i => if i = x then (1 : Int) else 0) +
        finSumInt n (fun i => if i = y then f y else 0) := by
      rw [← finSumInt_add]; apply finSumInt_congr; intro i
      by_cases hix : i = x
      · have hxy : x ≠ y := fun h => hne h.symm
        rw [hix]; simp [hxy]
      · by_cases hiy : i = y
        · subst hiy; simp [hix]
        · simp [hix, hiy]
    rw [hadd, finSumInt_single, finSumInt_single]
  rw [hcalc, h1] at hsub
  have hfy := hnn y
  omega

/-- If `∀ i, 0 ≤ f i ≤ g i` and `finSumInt n f = finSumInt n g`, then `∀ x, f x = g x`. -/
theorem finSumInt_eq_imp_pointwise {n : Nat} (f g : Fin n → Int)
    (hle : ∀ i, f i ≤ g i) (heq : finSumInt n f = finSumInt n g) (x : Fin n) : f x = g x := by
  have hdiff0 : finSumInt n (fun i => g i - f i) = 0 := by
    rw [finSumInt_sub, heq]; omega
  have hnn : ∀ i, 0 ≤ g i - f i := fun i => by have := hle i; omega
  have h0 := finSumInt_eq_zero_imp (fun i => g i - f i) hnn hdiff0 x
  omega

/-- Constructive existence of an element with `f i > 0` when `finSumInt n f > 0`. -/
theorem listSumInt_pos_exists {α : Type} (f : α → Int) :
    ∀ l : List α, 0 < listSumInt (l.map f) → ∃ x ∈ l, 0 < f x
  | [], h => by simp [listSumInt] at h
  | a :: tl, h => by
    simp only [List.map, listSumInt] at h
    by_cases ha : 0 < f a
    · exact ⟨a, List.Mem.head tl, ha⟩
    · have htl : 0 < listSumInt (tl.map f) := by omega
      rcases listSumInt_pos_exists f tl htl with ⟨x, hmem, hx⟩
      exact ⟨x, List.Mem.tail a hmem, hx⟩

theorem finSumInt_pos_exists {n : Nat} (f : Fin n → Int) (h : 0 < finSumInt n f) :
    ∃ x : Fin n, 0 < f x := by
  rcases listSumInt_pos_exists f (List.finRange n) h with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

def qGraphAllPairsEnergy (n : Nat) (D : Fin n → Fin n → QRat) : QRat :=
  qFinSum n (fun u => qFinSum n (fun v => D u v))

def qGraphEdgeEnergy (n : Nat) (A : Fin n → Fin n → Int) (D : Fin n → Fin n → QRat) : QRat :=
  qFinSum n (fun u => qFinSum n (fun v => qSmul (A u v) (D u v)))

def graphAllPairsEnergy (n : Nat) (D : Fin n → Fin n → Int) : Int :=
  finSumInt n (fun u => finSumInt n (fun v => D u v))

def graphEdgeEnergy (n : Nat) (A : Fin n → Fin n → Int) (D : Fin n → Fin n → Int) : Int :=
  finSumInt n (fun u => finSumInt n (fun v => A u v * D u v))

theorem qScaled_graphAllPairs (K n : Nat) (D : Fin n → Fin n → QRat) (Z : Fin n → Fin n → Int)
    (hZ : ∀ u v, qScaled K (D u v) (Z u v)) :
    qScaled K (qGraphAllPairsEnergy n D) (graphAllPairsEnergy n Z) := by
  unfold qGraphAllPairsEnergy graphAllPairsEnergy
  exact qScaled_finSum K n _ _ (fun u => qScaled_finSum K n _ _ (fun v => hZ u v))

theorem qScaled_graphEdge (K n : Nat) (A : Fin n → Fin n → Int)
    (D : Fin n → Fin n → QRat) (Z : Fin n → Fin n → Int)
    (hZ : ∀ u v, qScaled K (D u v) (Z u v)) :
    qScaled K (qGraphEdgeEnergy n A D) (graphEdgeEnergy n A Z) := by
  unfold qGraphEdgeEnergy graphEdgeEnergy
  exact qScaled_finSum K n _ _ (fun u => qScaled_finSum K n _ _ (fun v => qScaled_smul (A u v) (hZ u v)))

end UniversalGP.RatCat0Core
