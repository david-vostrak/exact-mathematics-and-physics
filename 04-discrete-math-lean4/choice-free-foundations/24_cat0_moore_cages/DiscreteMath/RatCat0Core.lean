-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
-- Self-Contained Constructive Pure-Mathematics Lean 4 Companion Bundle
-- Zero Mathlib, Zero Real/Complex, Choice-Free, Constructive (no native_decide, no unproven gaps)

set_option linter.unusedSimpArgs false

namespace DiscreteMath.RatCat0Core

/-!
================================================================================
SECTION 1: CHOICE-FREE INTEGER ALGEBRA & WEIGHTED TRIANGLE INEQUALITY
================================================================================
-/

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

theorem rc_lt_of_mul_pos_right {k a b : Int} (hk : 0 < k) (h : a * k < b * k) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have hmul : b * k ≤ a * k := Int.mul_le_mul_of_nonneg_right hle (by omega)
    omega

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

/-!
================================================================================
SECTION 2: CONSTRUCTIVE RATIONALS `QRat` & NON-DEGENERATE `RatCat0Sq`
================================================================================
-/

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

/-! Explicit inhabited non-degenerate witness: the rational line `(QRat, (x - y)^2)`! -/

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

/-!
================================================================================
SECTION 3: FINITE SUMMATION, ENERGIES, AND QUADRATIC FORMS
================================================================================
-/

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

theorem finSumInt_bij (n : Nat) (g gInv : Fin n → Fin n)
    (h1 : ∀ i, g (gInv i) = i) (h2 : ∀ i, gInv (g i) = i) (f : Fin n → Int) :
    finSumInt n (fun i => f (g i)) = finSumInt n f := by
  have hstep1 : finSumInt n (fun i => f (g i)) =
      finSumInt n (fun i => finSumInt n (fun j => if j = g i then f j else 0)) := by
    apply finSumInt_congr; intro i
    have hc : finSumInt n (fun j => if j = g i then f j else 0) =
        finSumInt n (fun j => if j = g i then f (g i) else 0) := by
      apply finSumInt_congr; intro j
      by_cases hj : j = g i
      · subst hj; rfl
      · simp [hj]
    rw [hc, finSumInt_single]
  rw [hstep1, finSumInt_swap]
  apply finSumInt_congr; intro j
  have hstep2 : finSumInt n (fun i => if j = g i then f j else 0) =
      finSumInt n (fun i => if i = gInv j then f j else 0) := by
    apply finSumInt_congr; intro i
    by_cases h : i = gInv j
    · subst h; rw [h1 j]; simp
    · have hne : j ≠ g i := by intro heq; apply h; rw [heq, h2 i]
      simp [h, hne]
  rw [hstep2, finSumInt_single]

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

def quadForm (n : Nat) (M : Fin n → Fin n → Int) (f : Fin n → Int) : Int :=
  finSumInt n (fun u => finSumInt n (fun v => M u v * f u * f v))

def matSq (n : Nat) (M : Fin n → Fin n → Int) (u v : Fin n) : Int :=
  finSumInt n (fun w => M u w * M w v)

def completeLap (n : Nat) (u v : Fin n) : Int :=
  (if u = v then (n : Int) else 0) - 1

def regLap (n : Nat) (deg : Int) (A : Fin n → Fin n → Int) (u v : Fin n) : Int :=
  (if u = v then deg else 0) - A u v

theorem symm_matSq_quadForm_nonneg (n : Nat) (M : Fin n → Fin n → Int)
    (hMsym : ∀ u v, M u v = M v u) (f : Fin n → Int) :
    0 ≤ quadForm n (matSq n M) f := by
  have heq : quadForm n (matSq n M) f =
      finSumInt n (fun w => finSumInt n (fun u => M w u * f u) * finSumInt n (fun v => M w v * f v)) := by
    unfold quadForm matSq
    have h1 : ∀ u : Fin n,
        finSumInt n (fun v => finSumInt n (fun w => M u w * M w v) * f u * f v) =
        finSumInt n (fun w => finSumInt n (fun v => M u w * M w v * f u * f v)) := by
      intro u
      rw [finSumInt_congr n _ (fun v => finSumInt n (fun w => M u w * M w v * f u * f v)) (fun v => by
        rw [← finSumInt_mul_right, ← finSumInt_mul_right])]
      exact finSumInt_swap n n _
    rw [finSumInt_congr n _ _ h1, finSumInt_swap]
    apply finSumInt_congr; intro w
    rw [finSumInt_congr n _ (fun u => (M w u * f u) * finSumInt n (fun v => M w v * f v)) (fun u => by
      rw [← finSumInt_mul_left]
      apply finSumInt_congr; intro v
      rw [hMsym u w]; ac_rfl)]
    rw [finSumInt_mul_right]
  rw [heq]
  exact finSumInt_nonneg n _ (fun w => rc_sq_nonneg _)

theorem dirichlet_eq_two_quadForm_lap (n : Nat) (deg : Int) (A : Fin n → Fin n → Int)
    (hAsym : ∀ u v, A u v = A v u)
    (hReg : ∀ u, finSumInt n (fun v => A u v) = deg) (f : Fin n → Int) :
    graphEdgeEnergy n A (fun u v => (f u - f v) * (f u - f v)) =
      2 * quadForm n (regLap n deg A) f := by
  have h1 : graphEdgeEnergy n A (fun u v => (f u - f v) * (f u - f v)) =
      finSumInt n (fun u => finSumInt n (fun v => A u v * (f u * f u))) +
      finSumInt n (fun u => finSumInt n (fun v => A u v * (f v * f v))) -
      2 * finSumInt n (fun u => finSumInt n (fun v => A u v * f u * f v)) := by
    unfold graphEdgeEnergy
    rw [← finSumInt_mul_left, ← finSumInt_add, ← finSumInt_sub]
    apply finSumInt_congr; intro u
    rw [← finSumInt_mul_left, ← finSumInt_add, ← finSumInt_sub]
    apply finSumInt_congr; intro v; dsimp only
    have hexp : (f u - f v) * (f u - f v) = f u * f u + f v * f v - 2 * (f u * f v) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (f v) (f u)]; omega
    rw [hexp, Int.mul_sub, Int.mul_add]
    have e2 : A u v * (2 * (f u * f v)) = 2 * (A u v * f u * f v) := by ac_rfl
    rw [e2]
  have hdeg1 : finSumInt n (fun u => finSumInt n (fun v => A u v * (f u * f u))) =
      finSumInt n (fun u => deg * (f u * f u)) := by
    apply finSumInt_congr; intro u; rw [finSumInt_mul_right, hReg u]
  have hdeg2 : finSumInt n (fun u => finSumInt n (fun v => A u v * (f v * f v))) =
      finSumInt n (fun u => deg * (f u * f u)) := by
    rw [finSumInt_swap]; apply finSumInt_congr; intro v
    rw [finSumInt_congr n _ (fun u => A v u * (f v * f v)) (fun u => by rw [hAsym u v])]
    rw [finSumInt_mul_right, hReg v]
  have hqlap : quadForm n (regLap n deg A) f =
      finSumInt n (fun u => deg * (f u * f u)) -
      finSumInt n (fun u => finSumInt n (fun v => A u v * f u * f v)) := by
    unfold quadForm regLap; rw [← finSumInt_sub]
    apply finSumInt_congr; intro u
    have hsplit : finSumInt n (fun v => ((if u = v then deg else 0) - A u v) * f u * f v) =
        finSumInt n (fun v => (if v = u then deg * (f u * f u) else 0)) -
        finSumInt n (fun v => A u v * f u * f v) := by
      rw [← finSumInt_sub]; apply finSumInt_congr; intro v
      by_cases h : v = u
      · subst h; simp only [↓reduceIte, Int.sub_mul]
        have e : deg * f v * f v = deg * (f v * f v) := by ac_rfl
        rw [e]
      · have hne : u ≠ v := fun heq => h heq.symm
        simp only [h, hne, ↓reduceIte, Int.sub_mul, Int.zero_mul]
    rw [hsplit, finSumInt_single]
  rw [h1, hdeg1, hdeg2, hqlap]; omega

theorem complete_allpairs_eq_two_quadForm (n : Nat) (f : Fin n → Int) :
    graphAllPairsEnergy n (fun u v => (f u - f v) * (f u - f v)) =
      2 * quadForm n (completeLap n) f := by
  have h := dirichlet_eq_two_quadForm_lap n (n : Int) (fun _ _ => 1)
    (fun _ _ => rfl)
    (fun _ => by
      have hc : ∀ l : List (Fin n), listSumInt (l.map fun _ => (1 : Int)) = (l.length : Int) := by
        intro l; induction l with
        | nil => rfl
        | cons _ xs ih => simp [listSumInt, ih]; omega
      unfold finSumInt; rw [hc, List.length_finRange]) f
  have he : graphEdgeEnergy n (fun _ _ => 1) (fun u v => (f u - f v) * (f u - f v)) =
      graphAllPairsEnergy n (fun u v => (f u - f v) * (f u - f v)) := by
    unfold graphEdgeEnergy graphAllPairsEnergy
    apply finSumInt_congr; intro u; apply finSumInt_congr; intro v; dsimp only; rw [Int.one_mul]
  rw [he] at h; exact h

/-!
================================================================================
SECTION 4: UNIVERSAL SYMBOLIC CAT(0) POINCARE THEOREMS FOR ALL MOORE GRAPHS
           (GIRTH 5, srg(k^2+1, k, 0, 1)) AND ALL TRIANGLE-FREE SRGs
           (GIRTH 4, srg(n, k, 0, mu), mu >= 2)
================================================================================
-/

/-- Helper: if `adjBool` takes values in `{0, 1}` via `adj u v = if adjBool u v then 1 else 0`,
    and `u ≠ v`, `adj u v = 1`, then `sum_w adj u w * (if w = v then 0 else 1) = k - 1`. -/
theorem adj_deg_minus_one {n : Nat} {k : Int} (adjBool : Fin n → Fin n → Bool)
    (hReg : ∀ u, finSumInt n (fun v => if adjBool u v then (1 : Int) else 0) = k)
    (u v : Fin n) (huv : adjBool u v = true) :
    finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if w = v then 0 else 1)) = k - 1 := by
  have hsplit : finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if w = v then 0 else 1)) =
      finSumInt n (fun w => if adjBool u w then (1 : Int) else 0) -
      finSumInt n (fun w => if w = v then (1 : Int) else 0) := by
    rw [← finSumInt_sub]; apply finSumInt_congr; intro w
    by_cases h : w = v
    · subst h; simp [huv]
    · simp [h]
  rw [hsplit, hReg u, finSumInt_single]

/-- Helper: if a sum of nonnegative terms `f : Fin n → Int` is `0`, every term is `0`. -/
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

/-- Helper: if a sum of nonnegative `{0,1}`-terms `f` equals `1` and `f x = 1`, then `f y = 0` for `y ≠ x`. -/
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

/--
UNIVERSAL THEOREM 1 (EXACT GIRTH-5 MOORE GRAPH CAT(0) POINCARE THEOREM):
For EVERY finite simple `k`-regular graph (`k >= 2`) with `lambda = 0` (triangle-free) and
`mu = 1` (every non-adjacent pair has a unique common neighbor — covering `C_5`, Petersen `P_10`,
Hoffman-Singleton `HS_50`, and any hypothetical 57-regular Moore graph `M_3250`), and EVERY
non-degenerate `RatCat0Sq V` space and map `f : Fin n → V`:
  1. Parametric weighted Berg-Nikolaev bound for all `p, q > 0`:
       `(2*p*q - q^2) * E_all <= ((k-1)*p^2 + 2*k*p*q - q^2) * E_edge`
  2. Exact irrational quadratic bound (with zero approximation):
       `2 * E_all <= (3*k - 1) * E_edge  ∨  (2 * E_all - (3*k - 1) * E_edge)^2 <= 5 * (k - 1)^2 * E_edge^2`
     i.e., `gamma(G, CAT(0)) <= k * (3*k - 1 + (k - 1)*sqrt(5)) / (2 * n)`!
-/
theorem ratCat0_girth5_moore_parametric_cleared {n : Nat} {k : Int} (hk : 2 ≤ k)
    (adjBool : Fin n → Fin n → Bool)
    (_hIrrefl : ∀ u, adjBool u u = false)
    (hSymm : ∀ u v, adjBool u v = adjBool v u)
    (hReg : ∀ u, finSumInt n (fun v => if adjBool u v then (1 : Int) else 0) = k)
    (hLam0 : ∀ u v, adjBool u v = true →
      finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) = 0)
    (hMu1 : ∀ u v, u ≠ v → adjBool u v = false →
      finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) = 1)
    {V : Type} (S : RatCat0Sq V) (f : Fin n → V) (p q : Int) (hp : 0 < p) (hq : 0 < q) :
    let adj : Fin n → Fin n → Int := fun u v => if adjBool u v then 1 else 0
    let D : Fin n → Fin n → QRat := fun u v => S.d2 (f u) (f v)
    let K := qMatDenProd n D
    let Z : Fin n → Fin n → Int := fun u v => qClear K (D u v)
    (2 * p * q - q * q) * graphAllPairsEnergy n Z ≤
      ((k - 1) * p * p + 2 * k * p * q - q * q) * graphEdgeEnergy n adj Z := by
  intro adj D K Z
  have hK : 0 < K := qMatDenProd_pos n D
  have hZsc : ∀ u v : Fin n, qScaled K (D u v) (Z u v) :=
    fun u v => qScaled_clear (D u v) (qMatDenProd_dvd n D u v)
  have hZsym : ∀ u v, Z u v = Z v u := fun u v =>
    (qEq_iff_qScaled hK (hZsc u v) (hZsc v u)).mp (S.d2_symm (f u) (f v))
  have hZdiag : ∀ u, Z u u = 0 := fun u =>
    (qEq_iff_qScaled hK (hZsc u u) (qScaled_zero K)).mp (S.d2_self (f u))
  have hAdj_nn : ∀ u v, 0 ≤ adj u v := fun u v => by dsimp only [adj]; cases adjBool u v <;> decide
  have hAdj_sym : ∀ u v, adj u v = adj v u := fun u v => by dsimp only [adj]; rw [hSymm u v]
  let P3 : Fin n → Fin n → Fin n → Fin n → Int := fun a b c d =>
    adj a b * adj b c * adj c d * (if a = c then 0 else 1) * (if b = d then 0 else 1)
  have hP3_nn : ∀ a b c d, 0 ≤ P3 a b c d := fun a b c d => by
    dsimp only [P3]
    have h1 := Int.mul_nonneg (hAdj_nn a b) (hAdj_nn b c)
    have h2 := Int.mul_nonneg h1 (hAdj_nn c d)
    have h3 : (0 : Int) ≤ if a = c then 0 else 1 := by split <;> decide
    have h4 : (0 : Int) ≤ if b = d then 0 else 1 := by split <;> decide
    exact Int.mul_nonneg (Int.mul_nonneg h2 h3) h4
  have hBN : ∀ a b c d : Fin n,
      0 ≤ P3 a b c d * (q * q * Z a d + p * p * Z b c +
        p * q * Z a b + p * q * Z c d - p * q * Z a c - p * q * Z b d) := by
    intro a b c d
    have hr := ratCat0_reshetnyak_weighted S (f a) (f b) (f c) (f d) p q hp hq
    have ihr := (qLe_iff_qScaled hK
      (qScaled_smul (p * q) (qScaled_sub (qScaled_sub (qScaled_add (hZsc a c) (hZsc b d))
        (hZsc a b)) (hZsc c d)))
      (qScaled_add (qScaled_smul (p * p) (hZsc b c)) (qScaled_smul (q * q) (hZsc a d)))).mp hr
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add] at ihr
    exact Int.mul_nonneg (hP3_nn a b c d) (by omega)
  have hSum_nn : 0 ≤ finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d =>
      P3 a b c d * (q * q * Z a d + p * p * Z b c +
        p * q * Z a b + p * q * Z c d - p * q * Z a c - p * q * Z b d))))) :=
    finSumInt_nonneg n _ fun a => finSumInt_nonneg n _ fun b =>
      finSumInt_nonneg n _ fun c => finSumInt_nonneg n _ fun d => hBN a b c d
  -- Compute the 6 slot sums S_ab, S_bc, S_cd, S_ac, S_bd, S_ad!
  let E_all := graphAllPairsEnergy n Z
  let E_edge := graphEdgeEnergy n adj Z
  let E_non := E_all - E_edge
  -- Helper: sum_{b,c,d} P3 a b c d for fixed (a, b):
  have hCnt_ab : ∀ a b : Fin n,
      finSumInt n (fun c => finSumInt n (fun d => P3 a b c d)) = (k - 1) * (k - 1) * adj a b := by
    intro a b
    by_cases hab : adjBool a b = true
    · have hadj1 : adj a b = 1 := by dsimp only [adj]; simp [hab]
      rw [hadj1, Int.mul_one]
      have hinner : ∀ c : Fin n,
          finSumInt n (fun d => P3 a b c d) =
          adj b c * (if c = a then 0 else 1) * (k - 1) := by
        intro c
        by_cases hbc : adjBool b c = true
        · have hbc1 : adj b c = 1 := by dsimp only [adj]; simp [hbc]
          have hcb : adjBool c b = true := by rw [hSymm]; exact hbc
          have hd_sum := adj_deg_minus_one adjBool hReg c b hcb
          have hcon : finSumInt n (fun d => P3 a b c d) =
              (if c = a then (0 : Int) else 1) *
              finSumInt n (fun d => adj c d * (if d = b then 0 else 1)) := by
            rw [← finSumInt_mul_left]; apply finSumInt_congr; intro d
            dsimp only [P3]; rw [hadj1, hbc1, Int.one_mul, Int.one_mul]
            by_cases hac : a = c
            · subst hac; simp
            · have hca : c ≠ a := fun h => hac h.symm
              by_cases hbd : b = d
              · subst hbd; simp [hac, hca]
              · have hdb : d ≠ b := fun h => hbd h.symm
                simp [hac, hca, hbd, hdb]
          rw [hcon, hd_sum, hbc1, Int.one_mul]
        · have hbc0 : adj b c = 0 := by dsimp only [adj]; simp [hbc]
          have h0 : finSumInt n (fun d => P3 a b c d) = 0 := by
            rw [finSumInt_congr n _ (fun _ => 0) (fun d => by dsimp only [P3]; rw [hbc0]; simp)]
            exact finSumInt_zero n
          rw [h0, hbc0]; simp
      rw [finSumInt_congr n _ _ hinner, finSumInt_mul_right]
      have hba : adjBool b a = true := by rw [hSymm]; exact hab
      rw [adj_deg_minus_one adjBool hReg b a hba]
    · have hadj0 : adj a b = 0 := by dsimp only [adj]; simp [hab]
      rw [hadj0, Int.mul_zero]
      rw [finSumInt_congr n _ (fun _ => 0) (fun c => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun d => by dsimp only [P3]; rw [hadj0]; simp)]
        exact finSumInt_zero n)]
      exact finSumInt_zero n
  -- Helper: sum_{a,d} P3 a b c d for fixed (b, c):
  have hCnt_bc : ∀ b c : Fin n,
      finSumInt n (fun a => finSumInt n (fun d => P3 a b c d)) = (k - 1) * (k - 1) * adj b c := by
    intro b c
    by_cases hbc : adjBool b c = true
    · have hbc1 : adj b c = 1 := by dsimp only [adj]; simp [hbc]
      have hcb : adjBool c b = true := by rw [hSymm]; exact hbc
      rw [hbc1, Int.mul_one]
      have hfact : finSumInt n (fun a => finSumInt n (fun d => P3 a b c d)) =
          finSumInt n (fun a => adj b a * (if a = c then 0 else 1)) *
          finSumInt n (fun d => adj c d * (if d = b then 0 else 1)) := by
        rw [← finSumInt_mul_right]; apply finSumInt_congr; intro a
        rw [← finSumInt_mul_left]; apply finSumInt_congr; intro d
        dsimp only [P3]; rw [hbc1, hAdj_sym a b]
        by_cases hbd : b = d
        · subst hbd; simp
        · have hdb : d ≠ b := fun h => hbd h.symm
          simp [hbd, hdb]; ac_rfl
      rw [hfact, adj_deg_minus_one adjBool hReg b c hbc, adj_deg_minus_one adjBool hReg c b hcb]
    · have hbc0 : adj b c = 0 := by dsimp only [adj]; simp [hbc]
      rw [hbc0, Int.mul_zero]
      rw [finSumInt_congr n _ (fun _ => 0) (fun a => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun d => by dsimp only [P3]; rw [hbc0]; simp)]
        exact finSumInt_zero n)]
      exact finSumInt_zero n
  -- Helper: sum_{b,d} P3 a b c d for fixed (a, c):
  have hCnt_ac : ∀ a c : Fin n,
      finSumInt n (fun b => finSumInt n (fun d => P3 a b c d)) =
      (k - 1) * (if a = c then 0 else 1 - adj a c) := by
    intro a c
    by_cases hac : a = c
    · subst hac; simp only [↓reduceIte, Int.mul_zero]
      rw [finSumInt_congr n _ (fun _ => 0) (fun b => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun d => by dsimp only [P3]; simp)]
        exact finSumInt_zero n)]
      exact finSumInt_zero n
    · simp only [hac, ↓reduceIte]
      have hinner : ∀ b : Fin n,
          finSumInt n (fun d => P3 a b c d) = (adj a b * adj b c) * (k - 1) := by
        intro b
        by_cases hbc : adjBool b c = true
        · have hbc1 : adj b c = 1 := by dsimp only [adj]; simp [hbc]
          have hcb : adjBool c b = true := by rw [hSymm]; exact hbc
          have hcon : finSumInt n (fun d => P3 a b c d) =
              adj a b * finSumInt n (fun d => adj c d * (if d = b then 0 else 1)) := by
            rw [← finSumInt_mul_left]; apply finSumInt_congr; intro d
            dsimp only [P3]; rw [hbc1]; simp only [hac, ↓reduceIte]
            by_cases hbd : b = d
            · subst hbd; simp
            · have hdb : d ≠ b := fun h => hbd h.symm
              simp [hbd, hdb]
          rw [hcon, adj_deg_minus_one adjBool hReg c b hcb, hbc1, Int.mul_one]
        · have hbc0 : adj b c = 0 := by dsimp only [adj]; simp [hbc]
          rw [finSumInt_congr n _ (fun _ => 0) (fun d => by dsimp only [P3]; rw [hbc0]; simp)]
          rw [finSumInt_zero, hbc0]; simp
      rw [finSumInt_congr n _ _ hinner, finSumInt_mul_right]
      by_cases hadj : adjBool a c = true
      · have h1 : adj a c = 1 := by dsimp only [adj]; simp [hadj]
        rw [h1, hLam0 a c hadj]; simp
      · have h0 : adj a c = 0 := by dsimp only [adj]; simp [hadj]
        have hf : adjBool a c = false := by cases h : adjBool a c <;> simp_all
        rw [h0, hMu1 a c hac hf]; omega
  -- Helper: sum_{b,c} P3 a b c d for fixed (a, d) with a ≠ d:
  have hCnt_ad : ∀ a d : Fin n, a ≠ d →
      finSumInt n (fun b => finSumInt n (fun c => P3 a b c d)) =
      (k - 1) * (1 - adj a d) := by
    intro a d had
    by_cases h_ad_edge : adjBool a d = true
    · have h1 : adj a d = 1 := by dsimp only [adj]; simp [h_ad_edge]
      rw [h1]; simp only [Int.sub_self, Int.mul_zero]
      -- No 4-cycles since lam=0 and mu=1! Show P3 a b c d = 0 for all b, c!
      have hzero : ∀ b c : Fin n, P3 a b c d = 0 := by
        intro b c
        dsimp only [P3]
        by_cases h1ab : adjBool a b = true
        · by_cases h2bc : adjBool b c = true
          · by_cases h3cd : adjBool c d = true
            · by_cases hac : a = c
              · simp [hac]
              · by_cases hbd : b = d
                · simp [hbd]
                · -- Now a ~ b ~ c ~ d and a ~ d, with a ≠ c, b ≠ d!
                  -- First, a ≁ c because a ~ b ~ c and lam=0!
                  have hac_f : adjBool a c = false := by
                    by_cases htr : adjBool a c = true
                    · have hl0 := hLam0 a c htr
                      have hnn : ∀ w, 0 ≤ adj a w * adj w c := fun w => Int.mul_nonneg (hAdj_nn a w) (hAdj_nn w c)
                      have hb0 := finSumInt_eq_zero_imp (fun w => adj a w * adj w c) hnn hl0 b
                      dsimp only [adj] at hb0; simp [h1ab, h2bc] at hb0
                    · cases h : adjBool a c <;> simp_all
                  -- By mu=1 on (a, c), sum_w adj a w * adj w c = 1; yet w=b and w=d both give 1!
                  have hm1 := hMu1 a c hac hac_f
                  have hnn : ∀ w, 0 ≤ adj a w * adj w c := fun w => Int.mul_nonneg (hAdj_nn a w) (hAdj_nn w c)
                  have hwb : adj a b * adj b c = 1 := by dsimp only [adj]; simp [h1ab, h2bc]
                  have hdc : adjBool d c = true := by rw [hSymm]; exact h3cd
                  have hwd : adj a d * adj d c = 1 := by dsimp only [adj]; simp [h_ad_edge, hdc]
                  have hdb : d ≠ b := fun h => hbd h.symm
                  have h0 := finSumInt_eq_one_unique (fun w => adj a w * adj w c) hnn hm1 b d hwb hdb
                  omega
            · have hc0 : adj c d = 0 := by dsimp only [adj]; simp [h3cd]
              rw [hc0]; simp
          · have hb0 : adj b c = 0 := by dsimp only [adj]; simp [h2bc]
            rw [hb0]; simp
        · have ha0 : adj a b = 0 := by dsimp only [adj]; simp [h1ab]
          rw [ha0]; simp
      rw [finSumInt_congr n _ (fun _ => 0) (fun b => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun c => hzero b c)]
        exact finSumInt_zero n)]
      exact finSumInt_zero n
    · -- a ≠ d and adjBool a d = false!
      have had_f : adjBool a d = false := by cases h : adjBool a d <;> simp_all
      have had0 : adj a d = 0 := by dsimp only [adj]; simp [had_f]
      rw [had0, Int.sub_zero, Int.mul_one]
      have hinner : ∀ b : Fin n,
          finSumInt n (fun c => P3 a b c d) = adj a b * (1 - adj b d) := by
        intro b
        by_cases hab : adjBool a b = true
        · have hab1 : adj a b = 1 := by dsimp only [adj]; simp [hab]
          have hbd_ne : b ≠ d := by intro h; subst h; rw [hab] at had_f; cases had_f
          rw [hab1, Int.one_mul]
          by_cases hbd_e : adjBool b d = true
          · have hbd1 : adj b d = 1 := by dsimp only [adj]; simp [hbd_e]
            rw [hbd1, Int.sub_self]
            have h0 : ∀ c : Fin n, P3 a b c d = 0 := by
              intro c
              have hnn : ∀ w, 0 ≤ adj b w * adj w d := fun w => Int.mul_nonneg (hAdj_nn b w) (hAdj_nn w d)
              have hc0 := finSumInt_eq_zero_imp (fun w => adj b w * adj w d) hnn (hLam0 b d hbd_e) c
              dsimp only [P3]
              have e : adj a b * adj b c * adj c d = adj a b * (adj b c * adj c d) := by ac_rfl
              rw [e, hc0]; simp
            rw [finSumInt_congr n _ (fun _ => 0) h0]; exact finSumInt_zero n
          · have hbd_f : adjBool b d = false := by cases h : adjBool b d <;> simp_all
            have hbd0 : adj b d = 0 := by dsimp only [adj]; simp [hbd_f]
            rw [hbd0, Int.sub_zero]
            have hcon : finSumInt n (fun c => P3 a b c d) =
                finSumInt n (fun c => adj b c * adj c d) := by
              apply finSumInt_congr; intro c
              dsimp only [P3]; rw [hab1, Int.one_mul]
              simp only [hbd_ne, ↓reduceIte, Int.mul_one]
              by_cases hac : a = c
              · subst hac
                have hcd0 : adj a d = 0 := had0
                rw [hcd0]; simp
              · simp [hac]
            rw [hcon, hMu1 b d hbd_ne hbd_f]
        · have hab0 : adj a b = 0 := by dsimp only [adj]; simp [hab]
          rw [hab0, Int.zero_mul]
          rw [finSumInt_congr n _ (fun _ => 0) (fun c => by dsimp only [P3]; rw [hab0]; simp)]
          exact finSumInt_zero n
      rw [finSumInt_congr n _ _ hinner]
      have hsplit : finSumInt n (fun b => adj a b * (1 - adj b d)) =
          finSumInt n (fun b => adj a b) - finSumInt n (fun b => adj a b * adj b d) := by
        rw [← finSumInt_sub]; apply finSumInt_congr; intro b; rw [Int.mul_sub, Int.mul_one]
      rw [hsplit, hReg a, hMu1 a d had had_f]
  -- Now evaluate the 6 full 4-fold sums!
  have hS_ab : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z a b)))) =
      (k - 1) * (k - 1) * E_edge := by
    have h1 : ∀ a b : Fin n,
        finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z a b)) =
        ((k - 1) * (k - 1)) * (adj a b * Z a b) := by
      intro a b
      rw [finSumInt_congr n _ (fun c => finSumInt n (fun d => P3 a b c d) * Z a b) (fun c => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, hCnt_ab a b]; ac_rfl
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => h1 a b))]
    rw [finSumInt_congr n _ (fun a => (k - 1) * (k - 1) * finSumInt n (fun b => adj a b * Z a b))
      (fun a => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]; rfl
  have hS_bc : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z b c)))) =
      (k - 1) * (k - 1) * E_edge := by
    rw [finSumInt_swap]
    rw [finSumInt_congr n _ _ (fun b => finSumInt_swap n n _)]
    have h1 : ∀ b c : Fin n,
        finSumInt n (fun a => finSumInt n (fun d => P3 a b c d * Z b c)) =
        ((k - 1) * (k - 1)) * (adj b c * Z b c) := by
      intro b c
      rw [finSumInt_congr n _ (fun a => finSumInt n (fun d => P3 a b c d) * Z b c) (fun a => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, hCnt_bc b c]; ac_rfl
    rw [finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c => h1 b c))]
    rw [finSumInt_congr n _ (fun b => (k - 1) * (k - 1) * finSumInt n (fun c => adj b c * Z b c))
      (fun b => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]; rfl
  have hP3_rev : ∀ a b c d : Fin n, P3 a b c d = P3 d c b a := by
    intro a b c d; dsimp only [P3]
    rw [hAdj_sym a b, hAdj_sym b c, hAdj_sym c d]
    by_cases hac : a = c
    · subst hac; simp
    · have hca : c ≠ a := fun h => hac h.symm
      by_cases hbd : b = d
      · subst hbd; simp [hac, hca]
      · have hdb : d ≠ b := fun h => hbd h.symm
        simp [hac, hca, hbd, hdb]; ac_rfl
  have hS_cd : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z c d)))) =
      (k - 1) * (k - 1) * E_edge := by
    have hre : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z c d)))) =
        finSumInt n (fun d => finSumInt n (fun c => finSumInt n (fun b => finSumInt n (fun a => P3 d c b a * Z d c)))) := by
      rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c =>
        finSumInt_congr n _ _ (fun d => by rw [hP3_rev a b c d, hZsym c d]))))]
      -- Swap (a,b,c,d) -> (d,c,b,a)
      rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_swap n n _))]
      rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
      rw [finSumInt_swap]
      apply finSumInt_congr; intro d
      rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
      rw [finSumInt_swap]
      apply finSumInt_congr; intro c
      exact finSumInt_swap n n _
    rw [hre]; exact hS_ab
  have hS_ac : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z a c)))) =
      (k - 1) * E_non := by
    rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
    have h1 : ∀ a c : Fin n,
        finSumInt n (fun b => finSumInt n (fun d => P3 a b c d * Z a c)) =
        (k - 1) * (Z a c - adj a c * Z a c) := by
      intro a c
      rw [finSumInt_congr n _ (fun b => finSumInt n (fun d => P3 a b c d) * Z a c) (fun b => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, hCnt_ac a c]
      by_cases hac : a = c
      · subst hac; simp [hZdiag]
      · simp only [hac, ↓reduceIte, Int.mul_sub, Int.sub_mul, Int.one_mul]; ac_rfl
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun c => h1 a c))]
    rw [finSumInt_congr n _ (fun a => (k - 1) * finSumInt n (fun c => Z a c - adj a c * Z a c))
      (fun a => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]
    have hdiff : finSumInt n (fun a => finSumInt n (fun c => Z a c - adj a c * Z a c)) = E_non := by
      dsimp only [E_non, E_all, E_edge, graphAllPairsEnergy, graphEdgeEnergy]
      rw [← finSumInt_sub]; apply finSumInt_congr; intro a; rw [← finSumInt_sub]
    rw [hdiff]
  have hS_bd : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z b d)))) =
      (k - 1) * E_non := by
    have hre : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z b d)))) =
        finSumInt n (fun d => finSumInt n (fun c => finSumInt n (fun b => finSumInt n (fun a => P3 d c b a * Z d b)))) := by
      rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c =>
        finSumInt_congr n _ _ (fun d => by rw [hP3_rev a b c d, hZsym b d]))))]
      rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_swap n n _))]
      rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
      rw [finSumInt_swap]
      apply finSumInt_congr; intro d
      rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
      rw [finSumInt_swap]
      apply finSumInt_congr; intro c
      exact finSumInt_swap n n _
    rw [hre]; exact hS_ac
  have hS_ad : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z a d)))) =
      (k - 1) * E_non := by
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_swap n n _))]
    rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
    have h1 : ∀ a d : Fin n,
        finSumInt n (fun b => finSumInt n (fun c => P3 a b c d * Z a d)) =
        (k - 1) * (Z a d - adj a d * Z a d) := by
      intro a d
      rw [finSumInt_congr n _ (fun b => finSumInt n (fun c => P3 a b c d) * Z a d) (fun b => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right]
      by_cases had : a = d
      · subst had; simp [hZdiag]
      · rw [hCnt_ad a d had, Int.mul_assoc, Int.sub_mul 1 (adj a d), Int.one_mul]
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun d => h1 a d))]
    rw [finSumInt_congr n _ (fun a => (k - 1) * finSumInt n (fun d => Z a d - adj a d * Z a d))
      (fun a => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]
    have hdiff : finSumInt n (fun a => finSumInt n (fun d => Z a d - adj a d * Z a d)) = E_non := by
      dsimp only [E_non, E_all, E_edge, graphAllPairsEnergy, graphEdgeEnergy]
      rw [← finSumInt_sub]; apply finSumInt_congr; intro a; rw [← finSumInt_sub]
    rw [hdiff]
  -- Expand hSum_nn into linear combination of the 6 sums!
  have hexp_sum :
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d =>
        P3 a b c d * (q * q * Z a d + p * p * Z b c +
          p * q * Z a b + p * q * Z c d - p * q * Z a c - p * q * Z b d))))) =
      (q * q) * ((k - 1) * E_non) + (p * p) * ((k - 1) * (k - 1) * E_edge) +
      (p * q) * ((k - 1) * (k - 1) * E_edge) + (p * q) * ((k - 1) * (k - 1) * E_edge) -
      (p * q) * ((k - 1) * E_non) - (p * q) * ((k - 1) * E_non) := by
    have hlin :
        finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d =>
          P3 a b c d * (q * q * Z a d + p * p * Z b c +
            p * q * Z a b + p * q * Z c d - p * q * Z a c - p * q * Z b d))))) =
        (q * q) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z a d)))) +
        (p * p) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z b c)))) +
        (p * q) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z a b)))) +
        (p * q) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z c d)))) -
        (p * q) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z a c)))) -
        (p * q) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => P3 a b c d * Z b d)))) := by
      simp only [← finSumInt_mul_left, ← finSumInt_add, ← finSumInt_sub]
      apply finSumInt_congr; intro a; apply finSumInt_congr; intro b
      apply finSumInt_congr; intro c; apply finSumInt_congr; intro d
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]
      have e1 : P3 a b c d * (q * q * Z a d) = q * q * (P3 a b c d * Z a d) := by ac_rfl
      have e2 : P3 a b c d * (p * p * Z b c) = p * p * (P3 a b c d * Z b c) := by ac_rfl
      have e3 : P3 a b c d * (p * q * Z a b) = p * q * (P3 a b c d * Z a b) := by ac_rfl
      have e4 : P3 a b c d * (p * q * Z c d) = p * q * (P3 a b c d * Z c d) := by ac_rfl
      have e5 : P3 a b c d * (p * q * Z a c) = p * q * (P3 a b c d * Z a c) := by ac_rfl
      have e6 : P3 a b c d * (p * q * Z b d) = p * q * (P3 a b c d * Z b d) := by ac_rfl
      rw [e1, e2, e3, e4, e5, e6]
    rw [hlin, hS_ad, hS_bc, hS_ab, hS_cd, hS_ac, hS_bd]
  rw [hexp_sum] at hSum_nn
  -- Cancel (k - 1) > 0!
  have hfact_k :
      (k - 1) * ((2 * p * q - q * q) * E_all) ≤
      (k - 1) * (((k - 1) * p * p + 2 * k * p * q - q * q) * E_edge) := by
    have hL : (k - 1) * ((2 * p * q - q * q) * E_all) =
        2 * ((p * q) * ((k - 1) * E_all)) - (q * q) * ((k - 1) * E_all) := by
      rw [Int.sub_mul (2 * p * q), Int.mul_sub (k - 1)]
      have t1 : (k - 1) * (2 * p * q * E_all) = 2 * (p * q * ((k - 1) * E_all)) := by ac_rfl
      have t2 : (k - 1) * (q * q * E_all) = q * q * ((k - 1) * E_all) := by ac_rfl
      rw [t1, t2]
    have hR : (k - 1) * (((k - 1) * p * p + 2 * k * p * q - q * q) * E_edge) =
        (p * p) * ((k - 1) * (k - 1) * E_edge) + 2 * ((p * q) * ((k - 1) * (k - 1) * E_edge)) +
        2 * ((p * q) * ((k - 1) * E_edge)) - (q * q) * ((k - 1) * E_edge) := by
      rw [Int.sub_mul ((k - 1) * p * p + 2 * k * p * q), Int.add_mul ((k - 1) * p * p),
          Int.mul_sub (k - 1), Int.mul_add (k - 1)]
      have t1 : (k - 1) * ((k - 1) * p * p * E_edge) = p * p * ((k - 1) * (k - 1) * E_edge) := by ac_rfl
      have t2 : (k - 1) * (2 * k * p * q * E_edge) =
          2 * (p * q * ((k - 1) * (k - 1) * E_edge)) + 2 * (p * q * ((k - 1) * E_edge)) := by
        have hk1 : k = (k - 1) + 1 := by omega
        have hl : (k - 1) * (2 * k * p * q * E_edge) = (k - 1) * (2 * ((k - 1) + 1) * p * q * E_edge) := by
          congr 4; omega
        rw [hl, Int.mul_add 2 (k - 1) 1, Int.add_mul (2 * (k - 1)) (2 * 1),
            Int.add_mul, Int.add_mul, Int.mul_add (k - 1)]
        have s1 : (k - 1) * (2 * (k - 1) * p * q * E_edge) = 2 * (p * q * ((k - 1) * (k - 1) * E_edge)) := by ac_rfl
        have s2 : (k - 1) * (2 * 1 * p * q * E_edge) = 2 * (p * q * ((k - 1) * E_edge)) := by ac_rfl
        rw [s1, s2]
      have t3 : (k - 1) * (q * q * E_edge) = q * q * ((k - 1) * E_edge) := by ac_rfl
      rw [t1, t2, t3]; omega
    have he1 : (q * q) * ((k - 1) * E_non) = (q * q) * ((k - 1) * E_all) - (q * q) * ((k - 1) * E_edge) := by
      dsimp only [E_non]; rw [Int.mul_sub, Int.mul_sub]
    have he2 : (p * q) * ((k - 1) * E_non) = (p * q) * ((k - 1) * E_all) - (p * q) * ((k - 1) * E_edge) := by
      dsimp only [E_non]; rw [Int.mul_sub, Int.mul_sub]
    rw [he1, he2] at hSum_nn
    rw [hL, hR]; omega
  exact rc_le_of_mul_pos_left (by omega) hfact_k

/-- Exact irrational quadratic theorem for ALL girth-5 Moore graphs (`srg(k^2+1, k, 0, 1)`, `k >= 2`)
    over non-degenerate `RatCat0Sq V`! -/
theorem ratCat0_girth5_moore_exact_quadratic {n : Nat} {k : Int} (hk : 2 ≤ k)
    (adjBool : Fin n → Fin n → Bool)
    (_hIrrefl : ∀ u, adjBool u u = false)
    (hSymm : ∀ u v, adjBool u v = adjBool v u)
    (hReg : ∀ u, finSumInt n (fun v => if adjBool u v then (1 : Int) else 0) = k)
    (hLam0 : ∀ u v, adjBool u v = true →
      finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) = 0)
    (hMu1 : ∀ u v, u ≠ v → adjBool u v = false →
      finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) = 1)
    {V : Type} (S : RatCat0Sq V) (f : Fin n → V) :
    let adj : Fin n → Fin n → Int := fun u v => if adjBool u v then 1 else 0
    let E_all := qGraphAllPairsEnergy n (fun u v => S.d2 (f u) (f v))
    let E_edge := qGraphEdgeEnergy n adj (fun u v => S.d2 (f u) (f v))
    qLe (qSmul 2 E_all) (qSmul (3 * k - 1) E_edge) ∨
    qLe (qSq (qSub (qSmul 2 E_all) (qSmul (3 * k - 1) E_edge)))
        (qSmul (5 * (k - 1) * (k - 1)) (qSq E_edge)) := by
  intro adj E_all E_edge
  let D : Fin n → Fin n → QRat := fun u v => S.d2 (f u) (f v)
  let K := qMatDenProd n D
  let Z : Fin n → Fin n → Int := fun u v => qClear K (D u v)
  have hK : 0 < K := qMatDenProd_pos n D
  have hKK : 0 < K * K := Nat.mul_pos hK hK
  have hZsc : ∀ u v : Fin n, qScaled K (D u v) (Z u v) :=
    fun u v => qScaled_clear (D u v) (qMatDenProd_dvd n D u v)
  have hZnn : ∀ u v, 0 ≤ Z u v := fun u v =>
    (qLe_iff_qScaled hK (qScaled_zero K) (hZsc u v)).mp (S.d2_nonneg (f u) (f v))
  have hEall_sc := qScaled_graphAllPairs K n D Z hZsc
  have hEedge_sc := qScaled_graphEdge K n adj D Z hZsc
  let za := graphAllPairsEnergy n Z
  let ze := graphEdgeEnergy n adj Z
  have hze_nn : 0 ≤ ze := by
    unfold ze graphEdgeEnergy
    exact finSumInt_nonneg n _ fun u => finSumInt_nonneg n _ fun v =>
      Int.mul_nonneg (by dsimp only [adj]; cases adjBool u v <;> decide) (hZnn u v)
  match Int.decLe (2 * za) ((3 * k - 1) * ze) with
  | isTrue hle =>
    exact Or.inl ((qLe_iff_qScaled hK (qScaled_smul 2 hEall_sc) (qScaled_smul (3 * k - 1) hEedge_sc)).mpr hle)
  | isFalse hle =>
    right
    match Int.decEq ze 0 with
    | isTrue hE0 =>
      have h11 := ratCat0_girth5_moore_parametric_cleared hk adjBool _hIrrefl hSymm hReg hLam0 hMu1 S f 1 1 (by decide) (by decide)
      change (2 * 1 * 1 - 1 * 1) * za ≤ ((k - 1) * 1 * 1 + 2 * k * 1 * 1 - 1 * 1) * ze at h11
      rw [hE0, Int.mul_zero] at h11
      have h1za : (2 * 1 * 1 - 1 * 1) * za = za := by omega
      rw [h1za] at h11
      rw [hE0, Int.mul_zero] at hle
      exact False.elim (by omega)
    | isFalse hE0 =>
      have hEpos : 0 < ze := by omega
      have hgt : (3 * k - 1) * ze < 2 * za := by omega
      have hkp : 0 < za - k * ze := by
        have h2k : (2 * k) * ze ≤ (3 * k - 1) * ze := Int.mul_le_mul_of_nonneg_right (by omega) hze_nn
        have h2k' : 2 * (k * ze) = (2 * k) * ze := (Int.mul_assoc 2 k ze).symm
        omega
      let p := za - k * ze
      let q := (k - 1) * ze
      have hqpos : 0 < q := Int.mul_pos (by omega) hEpos
      have hpar := ratCat0_girth5_moore_parametric_cleared hk adjBool _hIrrefl hSymm hReg hLam0 hMu1 S f p q hkp hqpos
      change (2 * p * q - q * q) * za ≤ ((k - 1) * p * p + 2 * k * p * q - q * q) * ze at hpar
      have hident :
          (k - 1) * ze * (5 * (k - 1) * (k - 1) * (ze * ze) - (2 * za - (3 * k - 1) * ze) * (2 * za - (3 * k - 1) * ze)) =
          4 * (((k - 1) * p * p + 2 * k * p * q - q * q) * ze - (2 * p * q - q * q) * za) := by
        let m := k - 1
        have hk_eq : k = m + 1 := by dsimp only [m]; omega
        have h3k_eq : 3 * k - 1 = 3 * m + 2 := by dsimp only [m]; omega
        have h2k : 2 * k = 2 * m + 2 := by rw [hk_eq]; omega
        have hp_eq : p = za - (m + 1) * ze := by dsimp only [p]; rw [hk_eq]
        have hq_eq : q = m * ze := rfl
        let A := za - (m + 1) * ze
        let B := m * ze
        have h2za : 2 * za - (3 * k - 1) * ze = 2 * A - B := by
          rw [h3k_eq]; dsimp only [A, B]
          rw [Int.mul_sub 2, Int.add_mul (3 * m) 2, Int.add_mul m 1, Int.one_mul, Int.mul_add 2]
          have t3 : 3 * m * ze = 3 * (m * ze) := by ac_rfl
          have t2 : 2 * (m * ze) = 2 * (m * ze) := rfl
          rw [t3]; omega
        have hzaA : za = A + B + ze := by
          dsimp only [A, B]; rw [Int.add_mul m 1, Int.one_mul]; omega
        have hRcore : (m * A * A + (2 * m + 2) * A * B - B * B) * ze - (2 * A * B - B * B) * (A + B + ze) =
            B * (B * B + A * B - A * A) := by
          have hBdef : m * ze = B := rfl
          have hstep1 : (m * A * A + (2 * m + 2) * A * B - B * B) * ze =
              A * A * B + 2 * A * B * B + 2 * A * B * ze - B * B * ze := by
            rw [Int.sub_mul, Int.add_mul (m * A * A)]
            have t1 : m * A * A * ze = A * A * (m * ze) := by ac_rfl
            have t2 : (2 * m + 2) * A * B * ze = 2 * A * B * (m * ze) + 2 * A * B * ze := by
              rw [Int.add_mul (2 * m) 2, Int.add_mul, Int.add_mul]
              have s1 : 2 * m * A * B * ze = 2 * A * B * (m * ze) := by ac_rfl
              rw [s1]
            rw [t1, t2, hBdef]; omega
          have hstep2 : (2 * A * B - B * B) * (A + B + ze) =
              2 * A * A * B + 2 * A * B * B + 2 * A * B * ze - A * B * B - B * B * B - B * B * ze := by
            rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
            have s1 : 2 * A * B * A = 2 * A * A * B := by ac_rfl
            have s2 : B * B * A = A * B * B := by ac_rfl
            rw [s1, s2]; omega
          have hstep3 : B * (B * B + A * B - A * A) = B * B * B + A * B * B - A * A * B := by
            rw [Int.mul_sub, Int.mul_add]
            have s1 : B * (B * B) = B * B * B := by ac_rfl
            have s2 : B * (A * B) = A * B * B := by ac_rfl
            have s3 : B * (A * A) = A * A * B := by ac_rfl
            rw [s1, s2, s3]
          rw [hstep1, hstep2, hstep3]
          have ha2 : 2 * A * A * B = 2 * (A * A * B) := by ac_rfl
          rw [ha2]; omega
        have hLHS : 5 * (k - 1) * (k - 1) * (ze * ze) - (2 * za - (3 * k - 1) * ze) * (2 * za - (3 * k - 1) * ze) =
            4 * (B * B + A * B - A * A) := by
          rw [h2za]
          have h5B : 5 * (k - 1) * (k - 1) * (ze * ze) = 5 * (B * B) := by dsimp only [B, m]; ac_rfl
          have hsq : (2 * A - B) * (2 * A - B) = 4 * (A * A) - 4 * (A * B) + B * B := by
            rw [Int.sub_mul (2 * A) B, Int.mul_sub (2 * A) (2 * A) B, Int.mul_sub B (2 * A) B]
            have t1 : 2 * A * (2 * A) = 4 * (A * A) := by ac_rfl
            have t2 : 2 * A * B = 2 * (A * B) := by ac_rfl
            have t3 : B * (2 * A) = 2 * (A * B) := by ac_rfl
            rw [t1, t2, t3]; omega
          rw [h5B, hsq, Int.mul_sub 4, Int.mul_add 4]; omega
        have hRHS : ((k - 1) * p * p + 2 * k * p * q - q * q) * ze - (2 * p * q - q * q) * za =
            B * (B * B + A * B - A * A) := by
          rw [hp_eq, hq_eq, h2k]
          change (m * A * A + (2 * m + 2) * A * B - B * B) * ze - (2 * A * B - B * B) * za = _
          rw [hzaA]
          exact hRcore
        rw [hLHS, hRHS]
        have hB : (k - 1) * ze = B := rfl
        rw [hB]; ac_rfl
      have h0 : (k - 1) * ze * 0 ≤
          (k - 1) * ze * (5 * (k - 1) * (k - 1) * (ze * ze) - (2 * za - (3 * k - 1) * ze) * (2 * za - (3 * k - 1) * ze)) := by
        rw [Int.mul_zero, hident]; omega
      have hres := rc_le_of_mul_pos_left (Int.mul_pos (by omega) hEpos) h0
      have hfin : (2 * za - (3 * k - 1) * ze) * (2 * za - (3 * k - 1) * ze) ≤
          5 * (k - 1) * (k - 1) * (ze * ze) := by omega
      exact (qLe_iff_qScaled hKK
        (qScaled_sq (qScaled_sub (qScaled_smul 2 hEall_sc) (qScaled_smul (3 * k - 1) hEedge_sc)))
        (qScaled_smul (5 * (k - 1) * (k - 1)) (qScaled_sq hEedge_sc))).mpr hfin

/--
UNIVERSAL THEOREM 2 (EXACT TRIANGLE-FREE SRG CAT(0) POINCARE THEOREM):
For EVERY finite simple `k`-regular graph with `lambda = 0` (triangle-free) and
`mu >= 2` common neighbors for every non-adjacent pair (`srg(n, k, 0, mu)`, covering
`K_{m,m}`, Clebsch 16v, Gewirtz 56v, M22 77v, and **Higman-Sims 100v**), and EVERY
non-degenerate `RatCat0Sq V` space and map `f : Fin n → V`:
  `mu * E_all <= (2*k - 2 + mu) * E_edge`
(equivalently, since `k*(k-1) = mu*(n-1-k)`, `gamma(G, CAT(0)) <= (2*n - 2 - k) / n`)!
-/
theorem ratCat0_triangle_free_srg_exact_poincare {n : Nat} {k mu : Int} (hmu : 2 ≤ mu)
    (adjBool : Fin n → Fin n → Bool)
    (_hIrrefl : ∀ u, adjBool u u = false)
    (hSymm : ∀ u v, adjBool u v = adjBool v u)
    (hReg : ∀ u, finSumInt n (fun v => if adjBool u v then (1 : Int) else 0) = k)
    (hLam0 : ∀ u v, adjBool u v = true →
      finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) = 0)
    (hMu : ∀ u v, u ≠ v → adjBool u v = false →
      finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) = mu)
    {V : Type} (S : RatCat0Sq V) (f : Fin n → V) :
    let adj : Fin n → Fin n → Int := fun u v => if adjBool u v then 1 else 0
    let E_all := qGraphAllPairsEnergy n (fun u v => S.d2 (f u) (f v))
    let E_edge := qGraphEdgeEnergy n adj (fun u v => S.d2 (f u) (f v))
    qLe (qSmul mu E_all) (qSmul (2 * k - 2 + mu) E_edge) := by
  intro adj E_all E_edge
  let D : Fin n → Fin n → QRat := fun u v => S.d2 (f u) (f v)
  let K := qMatDenProd n D
  let Z : Fin n → Fin n → Int := fun u v => qClear K (D u v)
  have hK : 0 < K := qMatDenProd_pos n D
  have hZsc : ∀ u v : Fin n, qScaled K (D u v) (Z u v) :=
    fun u v => qScaled_clear (D u v) (qMatDenProd_dvd n D u v)
  have hZsym : ∀ u v, Z u v = Z v u := fun u v =>
    (qEq_iff_qScaled hK (hZsc u v) (hZsc v u)).mp (S.d2_symm (f u) (f v))
  have hZdiag : ∀ u, Z u u = 0 := fun u =>
    (qEq_iff_qScaled hK (hZsc u u) (qScaled_zero K)).mp (S.d2_self (f u))
  have hAdj_nn : ∀ u v, 0 ≤ adj u v := fun u v => by dsimp only [adj]; cases adjBool u v <;> decide
  have hAdj_sym : ∀ u v, adj u v = adj v u := fun u v => by dsimp only [adj]; rw [hSymm u v]
  let C4 : Fin n → Fin n → Fin n → Fin n → Int := fun a b c d =>
    adj a b * adj b c * adj c d * adj d a * (if a = c then 0 else 1) * (if b = d then 0 else 1)
  have hC4_nn : ∀ a b c d, 0 ≤ C4 a b c d := fun a b c d => by
    dsimp only [C4]
    have h1 := Int.mul_nonneg (Int.mul_nonneg (hAdj_nn a b) (hAdj_nn b c)) (Int.mul_nonneg (hAdj_nn c d) (hAdj_nn d a))
    have h2 : (0 : Int) ≤ if a = c then 0 else 1 := by split <;> decide
    have h3 : (0 : Int) ≤ if b = d then 0 else 1 := by split <;> decide
    have e : adj a b * adj b c * adj c d * adj d a = (adj a b * adj b c) * (adj c d * adj d a) := by ac_rfl
    rw [e]; exact Int.mul_nonneg (Int.mul_nonneg h1 h2) h3
  have hResh : ∀ a b c d : Fin n,
      0 ≤ C4 a b c d * (Z a d + Z b c + Z a b + Z c d - Z a c - Z b d) := by
    intro a b c d
    have hr := ratCat0_reshetnyak_weighted S (f a) (f b) (f c) (f d) 1 1 (by decide) (by decide)
    have ihr := (qLe_iff_qScaled hK
      (qScaled_smul (1 * 1) (qScaled_sub (qScaled_sub (qScaled_add (hZsc a c) (hZsc b d))
        (hZsc a b)) (hZsc c d)))
      (qScaled_add (qScaled_smul (1 * 1) (hZsc b c)) (qScaled_smul (1 * 1) (hZsc a d)))).mp hr
    exact Int.mul_nonneg (hC4_nn a b c d) (by omega)
  have hSum_nn : 0 ≤ finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d =>
      C4 a b c d * (Z a d + Z b c + Z a b + Z c d - Z a c - Z b d))))) :=
    finSumInt_nonneg n _ fun a => finSumInt_nonneg n _ fun b =>
      finSumInt_nonneg n _ fun c => finSumInt_nonneg n _ fun d => hResh a b c d
  -- Cyclic symmetry of C4!
  have hC4_rot : ∀ a b c d : Fin n, C4 a b c d = C4 b c d a := by
    intro a b c d; dsimp only [C4]
    by_cases hac : a = c
    · subst hac; simp
    · have hca : c ≠ a := fun h => hac h.symm
      by_cases hbd : b = d
      · subst hbd; simp [hac, hca]
      · simp [hac, hca, hbd]; ac_rfl
  -- Count for edge slot (a, b):
  have hCnt_ab : ∀ a b : Fin n,
      finSumInt n (fun c => finSumInt n (fun d => C4 a b c d)) = (k - 1) * (mu - 1) * adj a b := by
    intro a b
    by_cases hab : adjBool a b = true
    · have hab1 : adj a b = 1 := by dsimp only [adj]; simp [hab]
      rw [hab1, Int.mul_one]
      have hinner : ∀ c : Fin n,
          finSumInt n (fun d => C4 a b c d) =
          adj b c * (if c = a then 0 else 1) * (mu - 1) := by
        intro c
        by_cases hbc : adjBool b c = true
        · have hbc1 : adj b c = 1 := by dsimp only [adj]; simp [hbc]
          by_cases hca : c = a
          · subst hca; simp only [↓reduceIte, Int.mul_zero, Int.zero_mul]
            rw [finSumInt_congr n _ (fun _ => 0) (fun d => by dsimp only [C4]; simp)]
            exact finSumInt_zero n
          · have hac : a ≠ c := fun h => hca h.symm
            -- a ~ b ~ c and lam=0 => adjBool a c = false!
            have hac_f : adjBool a c = false := by
              by_cases htr : adjBool a c = true
              · have hnn : ∀ w, 0 ≤ adj a w * adj w c := fun w => Int.mul_nonneg (hAdj_nn a w) (hAdj_nn w c)
                have hb0 := finSumInt_eq_zero_imp (fun w => adj a w * adj w c) hnn (hLam0 a c htr) b
                dsimp only [adj] at hb0; simp [hab, hbc] at hb0
              · cases h : adjBool a c <;> simp_all
            simp only [hca, ↓reduceIte, hbc1, Int.one_mul]
            have hcon : finSumInt n (fun d => C4 a b c d) =
                finSumInt n (fun d => adj a d * adj d c) -
                finSumInt n (fun d => if d = b then (1 : Int) else 0) := by
              rw [← finSumInt_sub]; apply finSumInt_congr; intro d
              dsimp only [C4]; rw [hab1, hbc1, hAdj_sym d a, hAdj_sym c d]
              simp only [hac, ↓reduceIte]
              by_cases hbd : b = d
              · subst hbd; simp [hab1, hbc1]
              · have hdb : d ≠ b := fun h => hbd h.symm
                simp [hbd, hdb]; ac_rfl
            rw [hcon, hMu a c hac hac_f, finSumInt_single]
        · have hbc0 : adj b c = 0 := by dsimp only [adj]; simp [hbc]
          rw [finSumInt_congr n _ (fun _ => 0) (fun d => by dsimp only [C4]; rw [hbc0]; simp)]
          rw [finSumInt_zero, hbc0]; simp
      rw [finSumInt_congr n _ _ hinner, finSumInt_mul_right]
      have hba : adjBool b a = true := by rw [hSymm]; exact hab
      rw [adj_deg_minus_one adjBool hReg b a hba]
    · have hab0 : adj a b = 0 := by dsimp only [adj]; simp [hab]
      rw [hab0, Int.mul_zero]
      rw [finSumInt_congr n _ (fun _ => 0) (fun c => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun d => by dsimp only [C4]; rw [hab0]; simp)]
        exact finSumInt_zero n)]
      exact finSumInt_zero n
  -- Count for diagonal slot (a, c):
  have hCnt_ac : ∀ a c : Fin n,
      finSumInt n (fun b => finSumInt n (fun d => C4 a b c d)) =
      mu * (mu - 1) * (if a = c then 0 else 1 - adj a c) := by
    intro a c
    by_cases hac : a = c
    · subst hac; simp only [↓reduceIte, Int.mul_zero]
      rw [finSumInt_congr n _ (fun _ => 0) (fun b => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun d => by dsimp only [C4]; simp)]
        exact finSumInt_zero n)]
      exact finSumInt_zero n
    · simp only [hac, ↓reduceIte]
      have hsplit : finSumInt n (fun b => finSumInt n (fun d => C4 a b c d)) =
          finSumInt n (fun b => adj a b * adj b c) * finSumInt n (fun d => adj a d * adj d c) -
          finSumInt n (fun b => adj a b * adj b c) := by
        have h1 : ∀ b : Fin n,
            finSumInt n (fun d => C4 a b c d) =
            (adj a b * adj b c) * finSumInt n (fun d => adj a d * adj d c) - (adj a b * adj b c) := by
          intro b
          have hsub : finSumInt n (fun d => C4 a b c d) =
              finSumInt n (fun d => (adj a b * adj b c) * (adj a d * adj d c)) -
              finSumInt n (fun d => if d = b then adj a b * adj b c else 0) := by
            rw [← finSumInt_sub]; apply finSumInt_congr; intro d
            dsimp only [C4]; rw [hAdj_sym d a, hAdj_sym c d]; simp only [hac, ↓reduceIte]
            by_cases hbd : b = d
            · subst hbd
              have hsq : (adj a b * adj b c) * (adj a b * adj b c) = adj a b * adj b c := by
                dsimp only [adj]; cases adjBool a b <;> cases adjBool b c <;> decide
              simp [hsq]
            · have hdb : d ≠ b := fun h => hbd h.symm
              simp only [hbd, hdb, ↓reduceIte, Int.mul_one, Int.sub_zero]
              ac_rfl
          rw [hsub, finSumInt_mul_left, finSumInt_single]
        rw [finSumInt_congr n _ _ h1, finSumInt_sub, finSumInt_mul_right]
      rw [hsplit]
      by_cases hadj : adjBool a c = true
      · have h1 : adj a c = 1 := by dsimp only [adj]; simp [hadj]
        rw [h1, hLam0 a c hadj]; simp
      · have h0 : adj a c = 0 := by dsimp only [adj]; simp [hadj]
        have hf : adjBool a c = false := by
          cases h : adjBool a c
          · rfl
          · exact absurd h hadj
        rw [h0, hMu a c hac hf, Int.sub_zero, Int.mul_one, Int.mul_sub, Int.mul_one]
  -- Evaluate the 6 full sums using cyclic rotation!
  let za := graphAllPairsEnergy n Z
  let ze := graphEdgeEnergy n adj Z
  let zn := za - ze
  have hS_ab : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z a b)))) =
      (k - 1) * (mu - 1) * ze := by
    have h1 : ∀ a b : Fin n,
        finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z a b)) =
        ((k - 1) * (mu - 1)) * (adj a b * Z a b) := by
      intro a b
      rw [finSumInt_congr n _ (fun c => finSumInt n (fun d => C4 a b c d) * Z a b) (fun c => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, hCnt_ab a b]; ac_rfl
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => h1 a b))]
    rw [finSumInt_congr n _ (fun a => (k - 1) * (mu - 1) * finSumInt n (fun b => adj a b * Z a b))
      (fun a => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]; rfl
  have hRotSum : ∀ F : Fin n → Fin n → Fin n → Fin n → Int,
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => F a b c d)))) =
      finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => finSumInt n (fun a => F a b c d)))) := by
    intro F
    rw [finSumInt_swap]
    apply finSumInt_congr; intro b
    rw [finSumInt_swap]
    apply finSumInt_congr; intro c
    exact finSumInt_swap n n _
  have hS_bc : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z b c)))) =
      (k - 1) * (mu - 1) * ze := by
    rw [hRotSum]
    rw [finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c => finSumInt_congr n _ _ (fun d =>
      finSumInt_congr n _ _ (fun a => by rw [hC4_rot a b c d]))))]
    exact hS_ab
  have hS_cd : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z c d)))) =
      (k - 1) * (mu - 1) * ze := by
    rw [hRotSum]
    rw [finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c => finSumInt_congr n _ _ (fun d =>
      finSumInt_congr n _ _ (fun a => by rw [hC4_rot a b c d]))))]
    exact hS_bc
  have hS_ad : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z a d)))) =
      (k - 1) * (mu - 1) * ze := by
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c =>
      finSumInt_congr n _ _ (fun d => by rw [hZsym a d]))))]
    rw [hRotSum]
    rw [finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c => finSumInt_congr n _ _ (fun d =>
      finSumInt_congr n _ _ (fun a => by rw [hC4_rot a b c d]))))]
    exact hS_cd
  have hS_ac : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z a c)))) =
      mu * (mu - 1) * zn := by
    rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
    have h1 : ∀ a c : Fin n,
        finSumInt n (fun b => finSumInt n (fun d => C4 a b c d * Z a c)) =
        (mu * (mu - 1)) * (Z a c - adj a c * Z a c) := by
      intro a c
      rw [finSumInt_congr n _ (fun b => finSumInt n (fun d => C4 a b c d) * Z a c) (fun b => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, hCnt_ac a c]
      by_cases hac : a = c
      · subst hac; simp [hZdiag]
      · simp only [hac, ↓reduceIte, Int.mul_sub, Int.sub_mul, Int.one_mul]; ac_rfl
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun c => h1 a c))]
    rw [finSumInt_congr n _ (fun a => mu * (mu - 1) * finSumInt n (fun c => Z a c - adj a c * Z a c))
      (fun a => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]
    have hdiff : finSumInt n (fun a => finSumInt n (fun c => Z a c - adj a c * Z a c)) = zn := by
      dsimp only [zn, za, ze, graphAllPairsEnergy, graphEdgeEnergy]
      rw [← finSumInt_sub]; apply finSumInt_congr; intro a; rw [← finSumInt_sub]
    rw [hdiff]
  have hS_bd : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z b d)))) =
      mu * (mu - 1) * zn := by
    rw [hRotSum]
    rw [finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c => finSumInt_congr n _ _ (fun d =>
      finSumInt_congr n _ _ (fun a => by rw [hC4_rot a b c d]))))]
    exact hS_ac
  have hexp :
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d =>
        C4 a b c d * (Z a d + Z b c + Z a b + Z c d - Z a c - Z b d))))) =
      4 * ((k - 1) * (mu - 1) * ze) - 2 * (mu * (mu - 1) * zn) := by
    have hlin :
        finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d =>
          C4 a b c d * (Z a d + Z b c + Z a b + Z c d - Z a c - Z b d))))) =
        finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z a d)))) +
        finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z b c)))) +
        finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z a b)))) +
        finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z c d)))) -
        finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z a c)))) -
        finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => C4 a b c d * Z b d)))) := by
      simp only [← finSumInt_add, ← finSumInt_sub]
      apply finSumInt_congr; intro a; apply finSumInt_congr; intro b
      apply finSumInt_congr; intro c; apply finSumInt_congr; intro d
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [hlin, hS_ad, hS_bc, hS_ab, hS_cd, hS_ac, hS_bd]; omega
  rw [hexp] at hSum_nn
  have hfact : (2 * (mu - 1)) * (mu * za) ≤ (2 * (mu - 1)) * ((2 * k - 2 + mu) * ze) := by
    have hL : (2 * (mu - 1)) * (mu * za) = 2 * (mu * (mu - 1) * za) := by ac_rfl
    have hR : (2 * (mu - 1)) * ((2 * k - 2 + mu) * ze) =
        4 * ((k - 1) * (mu - 1) * ze) + 2 * (mu * (mu - 1) * ze) := by
      have hk2 : 2 * k - 2 + mu = 2 * (k - 1) + mu := by omega
      rw [hk2, Int.add_mul, Int.mul_add]
      have s1 : 2 * (mu - 1) * (2 * (k - 1) * ze) = 4 * ((k - 1) * (mu - 1) * ze) := by
        have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
      have s2 : 2 * (mu - 1) * (mu * ze) = 2 * (mu * (mu - 1) * ze) := by ac_rfl
      rw [s1, s2]
    have hzn : 2 * (mu * (mu - 1) * zn) = 2 * (mu * (mu - 1) * za) - 2 * (mu * (mu - 1) * ze) := by
      dsimp only [zn]; rw [Int.mul_sub, Int.mul_sub]
    rw [hzn] at hSum_nn
    rw [hL, hR]; omega
  have hfin := rc_le_of_mul_pos_left (by omega : 0 < 2 * (mu - 1)) hfact
  exact (qLe_iff_qScaled hK
    (qScaled_smul mu (qScaled_graphAllPairs K n D Z hZsc))
    (qScaled_smul (2 * k - 2 + mu) (qScaled_graphEdge K n adj D Z hZsc))).mpr hfin

end DiscreteMath.RatCat0Core
