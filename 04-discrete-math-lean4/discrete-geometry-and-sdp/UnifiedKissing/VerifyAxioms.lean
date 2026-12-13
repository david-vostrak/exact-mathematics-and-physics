-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import OrderedFieldCore
import UniversalGegenbauer
import CapData
import Cap4D
import LowDimAnd4D
import Kissing8E8
import Kissing24Leech
import SphericalDesignRigidity

namespace UnifiedKissingAudit

open UnifiedKissing

/-!
# Choice-Free Axiom Audit, Concrete QRat Ordered Field Witness, and Sharpness Refutations

1. Constructs a self-contained, zero-Mathlib, choice-free ordered field `ratOField : OField QRat`
   via Quot on positive-denominator integer fractions Int × {d : Nat // 0 < d}.
2. Establishes non-vacuity at `intORing` (ℤ) and `ratOField` (ℚ).
3. Refutes ≤ 1 (d = 1), ≤ 23 (d = 4), ≤ 239 (d = 8), and ≤ 196559 (d = 24) over ℚ,
   and proves non-attainment of 6 in d = 2 over ℚ (¬ ∃ X, IsUnitKissing 2 ratOField X ∧ X.length = 6)
   via kissing2_attained_iff_sqrt3_ofield and irrationality of √3.
4. Audits #print axioms on 100% of public theorems across all 8 library modules plus all audit theorems.
-/

-- ============================================================================
-- Section 1: Self-Contained Choice-Free Ordered Field QRat (Zero Mathlib)
-- ============================================================================

structure RawFrac where
  num : Int
  den : Nat
  den_pos : 0 < den

def fracEq (a b : RawFrac) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

abbrev QRat : Type := Quot fracEq

private def quotLift2 {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (h1 : ∀ a b1 b2, rb b1 b2 → f a b1 = f a b2)
    (h2 : ∀ a1 a2 b, ra a1 a2 → f a1 b = f a2 b) :
    Quot ra → Quot rb → γ :=
  Quot.lift (fun a => Quot.lift (f a) (h1 a))
    (fun a1 a2 ha => funext (Quot.ind (fun b => h2 a1 a2 b ha)))

private theorem int_norm (env : Nat → Int) (p q : NormPoly) (h : p = q) :
    evalNorm intORing.toCRing env p = evalNorm intORing.toCRing env q :=
  cring_norm_eq intORing.toCRing env p q h

private theorem int_nat_pos (n : Nat) (h : 0 < n) : (0 : Int) < (n : Int) := by omega

private theorem fracEq_refl (a : RawFrac) : fracEq a a := rfl

private theorem fracEq_symm {a b : RawFrac} (h : fracEq a b) : fracEq b a := h.symm

private theorem fracEq_trans {a b c : RawFrac} (h1 : fracEq a b) (h2 : fracEq b c) : fracEq a c := by
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb hmul

private def qZero : QRat := Quot.mk fracEq ⟨0, 1, by decide⟩
private def qOne : QRat := Quot.mk fracEq ⟨1, 1, by decide⟩

private def rawAdd (a b : RawFrac) : RawFrac :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def rawNeg (a : RawFrac) : RawFrac :=
  ⟨-a.num, a.den, a.den_pos⟩

private def rawMul (a b : RawFrac) : RawFrac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def rawInv (a : RawFrac) : RawFrac :=
  if h : 0 < a.num then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩

private theorem rawAdd_resp {a a' b b' : RawFrac} (ha : fracEq a a') (hb : fracEq b b') :
    fracEq (rawAdd a b) (rawAdd a' b') := by
  unfold fracEq rawAdd at *
  simp only [Int.natCast_mul]
  let env : Nat → Int := fun
    | 0 => a.num | 1 => a.den | 2 => a'.num | 3 => a'.den
    | 4 => b.num | 5 => b.den | 6 => b'.num | _ => b'.den
  have h1 : (a.num * ↑b.den + b.num * ↑a.den) * (↑a'.den * ↑b'.den) =
      (a.num * ↑a'.den) * (↑b.den * ↑b'.den) + (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by
    have h := int_norm env
      (pMul (pMerge (pMul (pVar 0) (pVar 5)) (pMul (pVar 4) (pVar 1))) (pMul (pVar 3) (pVar 7)))
      (pMerge (pMul (pMul (pVar 0) (pVar 3)) (pMul (pVar 5) (pVar 7)))
              (pMul (pMul (pVar 4) (pVar 7)) (pMul (pVar 1) (pVar 3)))) rfl
    simp only [evalNorm_pMul, evalNorm_pMerge, evalNorm_pVar] at h; exact h
  have h2 : (a'.num * ↑a.den) * (↑b.den * ↑b'.den) + (b'.num * ↑b.den) * (↑a.den * ↑a'.den) =
      (a'.num * ↑b'.den + b'.num * ↑a'.den) * (↑a.den * ↑b.den) := by
    have h := int_norm env
      (pMerge (pMul (pMul (pVar 2) (pVar 1)) (pMul (pVar 5) (pVar 7)))
              (pMul (pMul (pVar 6) (pVar 5)) (pMul (pVar 1) (pVar 3))))
      (pMul (pMerge (pMul (pVar 2) (pVar 7)) (pMul (pVar 6) (pVar 3))) (pMul (pVar 1) (pVar 5))) rfl
    simp only [evalNorm_pMul, evalNorm_pMerge, evalNorm_pVar] at h; exact h
  rw [h1, ha, hb, h2]

private theorem rawNeg_resp {a a' : RawFrac} (ha : fracEq a a') : fracEq (rawNeg a) (rawNeg a') := by
  unfold fracEq rawNeg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem rawMul_resp {a a' b b' : RawFrac} (ha : fracEq a a') (hb : fracEq b b') :
    fracEq (rawMul a b) (rawMul a' b') := by
  unfold fracEq rawMul at *
  simp only [Int.natCast_mul]
  let env : Nat → Int := fun
    | 0 => a.num | 1 => a.den | 2 => a'.num | 3 => a'.den
    | 4 => b.num | 5 => b.den | 6 => b'.num | _ => b'.den
  have h1 : a.num * b.num * (↑a'.den * ↑b'.den) = (a.num * ↑a'.den) * (b.num * ↑b'.den) := by
    have h := int_norm env
      (pMul (pMul (pVar 0) (pVar 4)) (pMul (pVar 3) (pVar 7)))
      (pMul (pMul (pVar 0) (pVar 3)) (pMul (pVar 4) (pVar 7))) rfl
    simp only [evalNorm_pMul, evalNorm_pVar] at h; exact h
  have h2 : (a'.num * ↑a.den) * (b'.num * ↑b.den) = a'.num * b'.num * (↑a.den * ↑b.den) := by
    have h := int_norm env
      (pMul (pMul (pVar 2) (pVar 1)) (pMul (pVar 6) (pVar 5)))
      (pMul (pMul (pVar 2) (pVar 6)) (pMul (pVar 1) (pVar 5))) rfl
    simp only [evalNorm_pMul, evalNorm_pVar] at h; exact h
  rw [h1, ha, hb, h2]

private theorem rawInv_resp {a a' : RawFrac} (ha : fracEq a a') : fracEq (rawInv a) (rawInv a') := by
  unfold fracEq at ha
  have hd1 : (0 : Int) < a.den := int_nat_pos a.den a.den_pos
  have hd2 : (0 : Int) < a'.den := int_nat_pos a'.den a'.den_pos
  unfold rawInv fracEq
  by_cases h1 : 0 < a.num
  · have h1' : 0 < a'.num := by
      have hp : 0 < a.num * (a'.den : Int) := Int.mul_pos h1 hd2
      rw [ha] at hp
      by_cases hle : a'.num ≤ 0
      · have hnp : a'.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
      · omega
    simp only [h1, h1', ↓reduceDIte]
    have ha1 : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (by omega)
    have ha2 : (a'.num.natAbs : Int) = a'.num := Int.natAbs_of_nonneg (by omega)
    rw [ha1, ha2, Int.mul_comm (a.den : Int), Int.mul_comm (a'.den : Int), ha]
  · by_cases h2 : a.num < 0
    · have h1' : ¬ (0 < a'.num) := by
        intro hp'
        have hpos : 0 < a'.num * (a.den : Int) := Int.mul_pos hp' hd1
        have hneg : a.num * (a'.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h2 hd2
        omega
      have h2' : a'.num < 0 := by
        have hneg : a.num * (a'.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h2 hd2
        rw [ha] at hneg
        by_cases hge : 0 ≤ a'.num
        · have hnn : 0 ≤ a'.num * (a.den : Int) := Int.mul_nonneg hge (by omega)
          omega
        · omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      have ha1 : (a.num.natAbs : Int) = -a.num := by omega
      have ha2 : (a'.num.natAbs : Int) = -a'.num := by omega
      rw [ha1, ha2, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.neg_neg, Int.neg_neg,
          Int.mul_comm (a.den : Int), Int.mul_comm (a'.den : Int), ha]
    · have hz1 : a.num = 0 := by omega
      have hz2 : a'.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (by omega)
      have h1' : ¬ (0 < a'.num) := by omega
      have h2' : ¬ (a'.num < 0) := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]

private def qAdd : QRat → QRat → QRat :=
  quotLift2 (fun a b => Quot.mk fracEq (rawAdd a b))
    (fun a _ _ hb => Quot.sound (rawAdd_resp (fracEq_refl a) hb))
    (fun _ _ b ha => Quot.sound (rawAdd_resp ha (fracEq_refl b)))

private def qNeg : QRat → QRat :=
  Quot.lift (fun a => Quot.mk fracEq (rawNeg a))
    (fun _ _ ha => Quot.sound (rawNeg_resp ha))

private def qMul : QRat → QRat → QRat :=
  quotLift2 (fun a b => Quot.mk fracEq (rawMul a b))
    (fun a _ _ hb => Quot.sound (rawMul_resp (fracEq_refl a) hb))
    (fun _ _ b ha => Quot.sound (rawMul_resp ha (fracEq_refl b)))

private def qInv : QRat → QRat :=
  Quot.lift (fun a => Quot.mk fracEq (rawInv a))
    (fun _ _ ha => Quot.sound (rawInv_resp ha))

private def rawLeB (a b : RawFrac) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

private def rawEqB (a b : RawFrac) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

private theorem rawLe_iff {a a' b b' : RawFrac} (ha : fracEq a a') (hb : fracEq b b') :
    (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) ↔ (a'.num * (b'.den : Int) ≤ b'.num * (a'.den : Int)) := by
  have hd1 : (0 : Int) < (a'.den : Int) * (b'.den : Int) :=
    Int.mul_pos (int_nat_pos a'.den a'.den_pos) (int_nat_pos b'.den b'.den_pos)
  have hd2 : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (int_nat_pos a.den a.den_pos) (int_nat_pos b.den b.den_pos)
  let env : Nat → Int := fun
    | 0 => a.num | 1 => a.den | 2 => a'.num | 3 => a'.den
    | 4 => b.num | 5 => b.den | 6 => b'.num | _ => b'.den
  have hL : (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
            (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    have p1 : (a.num * ↑b.den) * (↑a'.den * ↑b'.den) = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) := by
      have h := int_norm env (pMul (pMul (pVar 0) (pVar 5)) (pMul (pVar 3) (pVar 7)))
                             (pMul (pMul (pVar 0) (pVar 3)) (pMul (pVar 5) (pVar 7))) rfl
      simp only [evalNorm_pMul, evalNorm_pVar] at h; exact h
    have p2 : (a'.num * ↑a.den) * (↑b.den * ↑b'.den) = (a'.num * ↑b'.den) * (↑a.den * ↑b.den) := by
      have h := int_norm env (pMul (pMul (pVar 2) (pVar 1)) (pMul (pVar 5) (pVar 7)))
                             (pMul (pMul (pVar 2) (pVar 7)) (pMul (pVar 1) (pVar 5))) rfl
      simp only [evalNorm_pMul, evalNorm_pVar] at h; exact h
    rw [p1, ha, p2]
  have hR : (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
            (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    have p1 : (b.num * ↑a.den) * (↑a'.den * ↑b'.den) = (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by
      have h := int_norm env (pMul (pMul (pVar 4) (pVar 1)) (pMul (pVar 3) (pVar 7)))
                             (pMul (pMul (pVar 4) (pVar 7)) (pMul (pVar 1) (pVar 3))) rfl
      simp only [evalNorm_pMul, evalNorm_pVar] at h; exact h
    have p2 : (b'.num * ↑b.den) * (↑a.den * ↑a'.den) = (b'.num * ↑a'.den) * (↑a.den * ↑b.den) := by
      have h := int_norm env (pMul (pMul (pVar 6) (pVar 5)) (pMul (pVar 1) (pVar 3)))
                             (pMul (pMul (pVar 6) (pVar 3)) (pMul (pVar 1) (pVar 5))) rfl
      simp only [evalNorm_pMul, evalNorm_pVar] at h; exact h
    rw [p1, hb, p2]
  constructor
  · intro h
    have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)
    rw [hL, hR] at hm
    exact Int.le_of_mul_le_mul_right hm hd2
  · intro h
    have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
    rw [← hL, ← hR] at hm
    exact Int.le_of_mul_le_mul_right hm hd1

private theorem decide_eq_of_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hp : P
  · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]
  · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.mpr hq))]

private def qLeB : QRat → QRat → Bool :=
  quotLift2 rawLeB
    (fun a _ _ hb => decide_eq_of_iff (rawLe_iff (fracEq_refl a) hb))
    (fun _ _ b ha => decide_eq_of_iff (rawLe_iff ha (fracEq_refl b)))

private def qEqB : QRat → QRat → Bool :=
  quotLift2 rawEqB
    (fun a b b' hb => decide_eq_of_iff
      (show a.num * ↑b.den = b.num * ↑a.den ↔ a.num * ↑b'.den = b'.num * ↑a.den from
        ⟨fun h => fracEq_trans h hb, fun h => fracEq_trans h (fracEq_symm hb)⟩))
    (fun a a' b ha => decide_eq_of_iff
      (show a.num * ↑b.den = b.num * ↑a.den ↔ a'.num * ↑b.den = b.num * ↑a'.den from
        ⟨fun h => fracEq_trans (fracEq_symm ha) h, fun h => fracEq_trans ha h⟩))

private def qLe (x y : QRat) : Prop := qLeB x y = true

private theorem qEqB_true_iff (x y : QRat) : qEqB x y = true ↔ x = y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  constructor
  · intro h
    have h' : a.num * (b.den : Int) = b.num * (a.den : Int) := of_decide_eq_true h
    exact Quot.sound h'
  · intro h
    have hq : qEqB (Quot.mk fracEq a) (Quot.mk fracEq a) = true := decide_eq_true rfl
    rw [← h]; exact hq

/-- Choice-free, zero-Mathlib linearly ordered field witness `ratOField : OField QRat`. -/
def ratOField : OField QRat where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  decEq := fun x y =>
    match h : qEqB x y with
    | true => isTrue ((qEqB_true_iff x y).mp h)
    | false => isFalse (fun he => by have := (qEqB_true_iff x y).mpr he; rw [h] at this; cases this)
  decLe := fun x y => inferInstanceAs (Decidable (qLeB x y = true))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound; unfold fracEq rawAdd
    simp only [Int.natCast_mul]
    let env : Nat → Int := fun | 0 => a.num | 1 => a.den | 2 => b.num | 3 => b.den | 4 => c.num | _ => c.den
    have h := int_norm env
      (pMul (pMerge (pMul (pMerge (pMul (pVar 0) (pVar 3)) (pMul (pVar 2) (pVar 1))) (pVar 5))
                    (pMul (pVar 4) (pMul (pVar 1) (pVar 3))))
            (pMul (pVar 1) (pMul (pVar 3) (pVar 5))))
      (pMul (pMerge (pMul (pVar 0) (pMul (pVar 3) (pVar 5)))
                    (pMul (pMerge (pMul (pVar 2) (pVar 5)) (pMul (pVar 4) (pVar 3))) (pVar 1)))
            (pMul (pMul (pVar 1) (pVar 3)) (pVar 5))) rfl
    simp only [evalNorm_pMul, evalNorm_pMerge, evalNorm_pVar] at h; exact h
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound; unfold fracEq rawAdd
    simp only [Int.natCast_mul]
    rw [Int.add_comm (a.num * ↑b.den), Int.mul_comm (↑b.den) (↑a.den)]
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound; unfold fracEq rawAdd
    show (0 * (a.den : Int) + a.num * 1) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
  add_neg := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound; unfold fracEq rawAdd rawNeg
    simp only [Int.neg_mul, Int.add_right_neg, Int.zero_mul]
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound; unfold fracEq rawMul
    simp only [Int.natCast_mul, Int.mul_assoc]
  mul_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound; unfold fracEq rawMul
    simp only [Int.natCast_mul]
    rw [Int.mul_comm a.num b.num, Int.mul_comm (↑b.den) (↑a.den)]
  one_mul := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound; unfold fracEq rawMul
    simp only [Int.one_mul, Nat.one_mul]
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound; unfold fracEq rawAdd rawMul
    simp only [Int.natCast_mul]
    let env : Nat → Int := fun | 0 => a.num | 1 => a.den | 2 => b.num | 3 => b.den | 4 => c.num | _ => c.den
    have h := int_norm env
      (pMul (pMul (pVar 0) (pMerge (pMul (pVar 2) (pVar 5)) (pMul (pVar 4) (pVar 3))))
            (pMul (pMul (pVar 1) (pVar 3)) (pMul (pVar 1) (pVar 5))))
      (pMul (pMerge (pMul (pMul (pVar 0) (pVar 2)) (pMul (pVar 1) (pVar 5)))
                    (pMul (pMul (pVar 0) (pVar 4)) (pMul (pVar 1) (pVar 3))))
            (pMul (pVar 1) (pMul (pVar 3) (pVar 5)))) rfl
    simp only [evalNorm_pMul, evalNorm_pMerge, evalNorm_pVar] at h; exact h
  le_refl := fun x => by
    induction x using Quot.ind with | _ a =>
    exact decide_eq_true (Int.le_refl _)
  le_trans := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    intro h1 h2
    have h1' : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := of_decide_eq_true h1
    have h2' : b.num * (c.den : Int) ≤ c.num * (b.den : Int) := of_decide_eq_true h2
    have hbd : (0 : Int) < b.den := int_nat_pos b.den b.den_pos
    have had : (0 : Int) ≤ a.den := Int.natCast_nonneg _
    have hcd : (0 : Int) ≤ c.den := Int.natCast_nonneg _
    have m1 := Int.mul_le_mul_of_nonneg_right h1' hcd
    have m2 := Int.mul_le_mul_of_nonneg_right h2' had
    have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_right_comm]
    rw [hmid] at m1
    have htr := Int.le_trans m1 m2
    have hL : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_right_comm]
    have hR : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_right_comm]
    rw [← hL, ← hR] at htr
    exact decide_eq_true (Int.le_of_mul_le_mul_right htr hbd)
  le_antisymm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    intro h1 h2
    have h1' : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := of_decide_eq_true h1
    have h2' : b.num * (a.den : Int) ≤ a.num * (b.den : Int) := of_decide_eq_true h2
    exact Quot.sound (Int.le_antisymm h1' h2')
  le_total := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    rcases Int.le_total (a.num * (b.den : Int)) (b.num * (a.den : Int)) with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)
  add_le_add_left := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    intro h
    have h' : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := of_decide_eq_true h
    apply decide_eq_true
    unfold rawAdd
    simp only [Int.natCast_mul]
    have hcd2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hm := Int.mul_le_mul_of_nonneg_right h' hcd2
    let env : Nat → Int := fun | 0 => a.num | 1 => a.den | 2 => b.num | 3 => b.den | 4 => c.num | _ => c.den
    have hL : (c.num * ↑a.den + a.num * ↑c.den) * (↑c.den * ↑b.den) =
        c.num * (↑a.den * (↑c.den * ↑b.den)) + a.num * ↑b.den * (↑c.den * ↑c.den) := by
      have he := int_norm env
        (pMul (pMerge (pMul (pVar 4) (pVar 1)) (pMul (pVar 0) (pVar 5))) (pMul (pVar 5) (pVar 3)))
        (pMerge (pMul (pVar 4) (pMul (pVar 1) (pMul (pVar 5) (pVar 3))))
                (pMul (pMul (pVar 0) (pVar 3)) (pMul (pVar 5) (pVar 5)))) rfl
      simp only [evalNorm_pMul, evalNorm_pMerge, evalNorm_pVar] at he; exact he
    have hR : (c.num * ↑b.den + b.num * ↑c.den) * (↑c.den * ↑a.den) =
        c.num * (↑a.den * (↑c.den * ↑b.den)) + b.num * ↑a.den * (↑c.den * ↑c.den) := by
      have he := int_norm env
        (pMul (pMerge (pMul (pVar 4) (pVar 3)) (pMul (pVar 2) (pVar 5))) (pMul (pVar 5) (pVar 1)))
        (pMerge (pMul (pVar 4) (pMul (pVar 1) (pMul (pVar 5) (pVar 3))))
                (pMul (pMul (pVar 2) (pVar 1)) (pMul (pVar 5) (pVar 5)))) rfl
      simp only [evalNorm_pMul, evalNorm_pMerge, evalNorm_pVar] at he; exact he
    rw [hL, hR]
    exact Int.add_le_add_left hm _
  mul_nonneg := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    intro ha hb
    have ha' : 0 ≤ a.num := by
      have h : 0 * (a.den : Int) ≤ a.num * 1 := of_decide_eq_true ha; omega
    have hb' : 0 ≤ b.num := by
      have h : 0 * (b.den : Int) ≤ b.num * 1 := of_decide_eq_true hb; omega
    apply decide_eq_true
    show 0 * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * 1
    rw [Int.zero_mul, Int.mul_one]
    exact Int.mul_nonneg ha' hb'
  mul_pos := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    intro ha hb
    have ha1 : 0 ≤ a.num := by
      have h : 0 * (a.den : Int) ≤ a.num * 1 := of_decide_eq_true ha.1; omega
    have ha2 : a.num ≠ 0 := fun hz => ha.2 (Quot.sound (by unfold fracEq; simp [hz]))
    have hb1 : 0 ≤ b.num := by
      have h : 0 * (b.den : Int) ≤ b.num * 1 := of_decide_eq_true hb.1; omega
    have hb2 : b.num ≠ 0 := fun hz => hb.2 (Quot.sound (by unfold fracEq; simp [hz]))
    have hp : 0 < a.num * b.num := Int.mul_pos (by omega) (by omega)
    refine ⟨decide_eq_true (by
      show 0 * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * 1
      rw [Int.zero_mul, Int.mul_one]; omega), ?_⟩
    intro heq
    have h0 : 0 * ((a.den * b.den : Nat) : Int) = (a.num * b.num) * 1 :=
      of_decide_eq_true ((qEqB_true_iff _ _).mpr heq)
    rw [Int.zero_mul, Int.mul_one] at h0
    omega
  zero_lt_one := ⟨rfl, fun heq => by
    have h0 : rawEqB ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ = true := (qEqB_true_iff qZero qOne).mpr heq
    cases h0⟩
  mul_inv_cancel := fun x => by
    induction x using Quot.ind with | _ a =>
    intro hne
    have hnz : a.num ≠ 0 := fun hz => hne (Quot.sound (by unfold fracEq; simp [hz]))
    apply Quot.sound
    unfold fracEq rawMul rawInv
    by_cases h1 : 0 < a.num
    · simp only [h1, ↓reduceDIte]
      show (a.num * (a.den : Int)) * 1 = 1 * ((a.den * a.num.natAbs : Nat) : Int)
      have ha1 : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (by omega)
      rw [Int.mul_one, Int.one_mul, Int.natCast_mul, ha1, Int.mul_comm]
    · have h2 : a.num < 0 := by omega
      simp only [h1, h2, ↓reduceDIte]
      show (a.num * (-(a.den : Int))) * 1 = 1 * ((a.den * a.num.natAbs : Nat) : Int)
      have ha2 : (a.num.natAbs : Int) = -a.num := by omega
      rw [Int.mul_one, Int.one_mul, Int.natCast_mul, ha2, Int.mul_neg, Int.mul_neg, Int.mul_comm]

-- ============================================================================
-- Section 2: Non-Vacuity & Sharpness Refutations at Int and QRat
-- ============================================================================

theorem nonvacuity_int_all_dims :
    (∀ X : List (Fin 1 → Int), IsUnitKissingRing 1 intORing X → X.length ≤ 2) ∧
    (∃ X : List (Fin 1 → Int), IsUnitKissingRing 1 intORing X ∧ X.length = 2) ∧
    (∀ X : List (Fin 2 → Int), IsUnitKissingRing 2 intORing X → X.length ≤ 6) ∧
    (∀ X : List (Fin 4 → Int), IsUnitKissingRing 4 intORing X → X.length ≤ 24) ∧
    (∀ X : List (Fin 8 → Int), IsUnitKissingRing 8 intORing X → X.length ≤ 240) ∧
    (∀ X : List (Fin 24 → Int), IsUnitKissingRing 24 intORing X → X.length ≤ 196560) :=
  ⟨kissing1_le_2_oring intORing, kissing1_attained_oring intORing,
   kissing2_le_6_int, kissing4_le_24_int, kissing8_le_240_int, kissing24_le_196560_int⟩

theorem refute_kissing1_le_1_rat :
    ¬ (∀ X : List (Fin 1 → QRat), IsUnitKissing 1 ratOField X → X.length ≤ 1) := by
  intro h
  rcases kissing1_attained_oring ratOField.toORing with ⟨X, hK, hLen⟩
  have hle := h X hK
  omega

theorem refute_kissing4_le_23_rat :
    ¬ (∀ X : List (Fin 4 → QRat), IsUnitKissing 4 ratOField X → X.length ≤ 23) := by
  intro h
  rcases cell24_attained_ofield ratOField with ⟨X, hK, hLen⟩
  have hle := h X hK
  omega

theorem refute_kissing8_le_239_rat :
    ¬ (∀ X : List (Fin 8 → QRat), IsUnitKissing 8 ratOField X → X.length ≤ 239) := by
  intro h
  rcases e8_attained_ofield ratOField with ⟨X, hK, hLen⟩
  have hle := h X hK
  omega

theorem refute_kissing24_le_196559_rat :
    ¬ (∀ X : List (Fin 24 → QRat), IsUnitKissing 24 ratOField X → X.length ≤ 196559) := by
  intro h
  rcases leech24_attained_ofield ratOField with ⟨X, hK, hLen⟩
  have hle := h X hK
  omega

private theorem no_nat_sq_eq_3_sq : ∀ n : Nat, ∀ a b : Nat, a + b ≤ n → 0 < b → a * a ≠ 3 * (b * b)
  | 0, _, _, hle, hb => by omega
  | n + 1, a, b, hle, hb => by
      intro heq
      have ha3 : a % 3 = 0 := by
        have hmod : (a * a) % 3 = 0 := by rw [heq]; exact Nat.mul_mod_right 3 (b * b)
        match h3 : a % 3 with
        | 0 => rfl
        | 1 =>
          have h1 : (a * a) % 3 = 1 := by
            have := Nat.mul_mod a a 3; rw [h3] at this; exact this
          omega
        | 2 =>
          have h2 : (a * a) % 3 = 1 := by
            have := Nat.mul_mod a a 3; rw [h3] at this; exact this
          omega
        | _ + 3 =>
          have hlt := Nat.mod_lt a (by decide : 0 < 3)
          omega
      let a' := a / 3
      have ha_eq : a = 3 * a' := by omega
      have hb_sq : b * b = 3 * (a' * a') := by
        have h1 : (3 * a') * (3 * a') = 3 * (b * b) := by rw [← ha_eq]; exact heq
        have h2 : 3 * (3 * (a' * a')) = 3 * (b * b) := by
          calc 3 * (3 * (a' * a')) = (3 * a') * (3 * a') := by
                rw [Nat.mul_assoc, Nat.mul_left_comm a' 3, ← Nat.mul_assoc, Nat.mul_assoc]
            _ = 3 * (b * b) := h1
        exact (Nat.eq_of_mul_eq_mul_left (by decide) h2).symm
      have ha'_pos : 0 < a' := by
        cases ha' : a' with
        | zero =>
          rw [ha'] at hb_sq
          have hbp : 0 < b * b := Nat.mul_pos hb hb
          omega
        | succ _ => exact Nat.succ_pos _
      have hlt : b + a' ≤ n := by omega
      exact no_nat_sq_eq_3_sq n b a' hlt ha'_pos hb_sq

/-- Over `ℚ` (`ratOField`), no 6-point kissing configuration exists in `ℚ²` (since `√3 ∉ ℚ`). -/
theorem refute_kissing2_attained_rat :
    ¬ (∃ X : List (Fin 2 → QRat), IsUnitKissing 2 ratOField X ∧ X.length = 6) := by
  intro h
  rcases (kissing2_attained_iff_sqrt3_ofield ratOField).mp h with ⟨s, hs3⟩
  induction s using Quot.ind with | _ a =>
  have h3eq : ratOField.toCRing.ofInt 3 = Quot.mk fracEq ⟨3, 1, by decide⟩ := by
    apply Quot.sound
    unfold fracEq rawAdd
    decide
  rw [h3eq] at hs3
  have hq : (a.num * a.num) * 1 = 3 * ((a.den * a.den : Nat) : Int) :=
    of_decide_eq_true ((qEqB_true_iff _ _).mpr hs3)
  rw [Int.mul_one, Int.natCast_mul] at hq
  have hnat : a.num.natAbs * a.num.natAbs = 3 * (a.den * a.den) := by
    have h1 : (a.num.natAbs : Int) * (a.num.natAbs : Int) = a.num * a.num := by
      cases hn : a.num with
      | ofNat k => rfl
      | negSucc k =>
        show (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) = Int.negSucc k * Int.negSucc k
        rw [Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_add, Int.natCast_one]
    have h2 : ((a.num.natAbs * a.num.natAbs : Nat) : Int) = ((3 * (a.den * a.den) : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, h1, hq]; rfl
    exact Int.ofNat.inj h2
  exact no_nat_sq_eq_3_sq (a.num.natAbs + a.den) a.num.natAbs a.den (Nat.le_refl _) a.den_pos hnat

/-- Explicit Bannai–Sloane instantiation on the attained 240-vector E₈ witness over ℚ. -/
theorem bannai_sloane_e8_attained_rat :
    ∃ X : List (Fin 8 → QRat), IsUnitKissing 8 ratOField X ∧ X.length = 240 ∧
      (∀ x ∈ X,
        countScaledDot ratOField.toORing 8 2 (-2) x X = 1 ∧
        countScaledDot ratOField.toORing 8 2 (-1) x X = 56 ∧
        countScaledDot ratOField.toORing 8 2 0 x X = 126 ∧
        countScaledDot ratOField.toORing 8 2 1 x X = 56) ∧
      (∀ x ∈ X, (fun i => ratOField.neg (x i)) ∈ X) := by
  rcases e8_attained_ofield ratOField with ⟨X, hK, hLen⟩
  have hBS := bannai_sloane_e8_oring ratOField.toORing X hK hLen
  exact ⟨X, hK, hLen, hBS.2.1, hBS.2.2.1⟩

/-- Explicit Bannai–Sloane instantiation on the attained 196,560-vector Leech witness over ℚ. -/
theorem bannai_sloane_leech24_attained_rat :
    ∃ X : List (Fin 24 → QRat), IsUnitKissing 24 ratOField X ∧ X.length = 196560 ∧
      (∀ x ∈ X,
        countScaledDot ratOField.toORing 24 4 (-4) x X = 1 ∧
        countScaledDot ratOField.toORing 24 4 (-2) x X = 4600 ∧
        countScaledDot ratOField.toORing 24 4 (-1) x X = 47104 ∧
        countScaledDot ratOField.toORing 24 4 0 x X = 93150 ∧
        countScaledDot ratOField.toORing 24 4 1 x X = 47104 ∧
        countScaledDot ratOField.toORing 24 4 2 x X = 4600) ∧
      (∀ x ∈ X, (fun i => ratOField.neg (x i)) ∈ X) := by
  rcases leech24_attained_ofield ratOField with ⟨X, hK, hLen⟩
  have hBS := bannai_sloane_leech24_oring ratOField.toORing X hK hLen
  exact ⟨X, hK, hLen, hBS.2.1, hBS.2.2.1⟩

end UnifiedKissingAudit

-- ============================================================================
-- Section 3: 100% Public Theorem Axiom Audit Across All 8 Library Modules
-- ============================================================================

#print axioms UnifiedKissing.intORing
#print axioms UnifiedKissingAudit.ratOField
#print axioms UnifiedKissingAudit.nonvacuity_int_all_dims
#print axioms UnifiedKissingAudit.refute_kissing1_le_1_rat
#print axioms UnifiedKissingAudit.refute_kissing4_le_23_rat
#print axioms UnifiedKissingAudit.refute_kissing8_le_239_rat
#print axioms UnifiedKissingAudit.refute_kissing24_le_196559_rat
#print axioms UnifiedKissingAudit.refute_kissing2_attained_rat
#print axioms UnifiedKissingAudit.bannai_sloane_e8_attained_rat
#print axioms UnifiedKissingAudit.bannai_sloane_leech24_attained_rat

-- OrderedFieldCore (167 public theorems)
#print axioms UnifiedKissing.CRing.add_zero
#print axioms UnifiedKissing.CRing.neg_add
#print axioms UnifiedKissing.CRing.mul_one
#print axioms UnifiedKissing.CRing.right_distrib
#print axioms UnifiedKissing.CRing.add_left_cancel
#print axioms UnifiedKissing.CRing.neg_unique
#print axioms UnifiedKissing.CRing.neg_zero
#print axioms UnifiedKissing.CRing.neg_neg
#print axioms UnifiedKissing.CRing.neg_add_distrib
#print axioms UnifiedKissing.CRing.mul_zero
#print axioms UnifiedKissing.CRing.zero_mul
#print axioms UnifiedKissing.CRing.mul_neg
#print axioms UnifiedKissing.CRing.neg_mul
#print axioms UnifiedKissing.CRing.neg_mul_neg
#print axioms UnifiedKissing.CRing.sub_self
#print axioms UnifiedKissing.CRing.sub_zero
#print axioms UnifiedKissing.CRing.zero_sub
#print axioms UnifiedKissing.CRing.neg_sub
#print axioms UnifiedKissing.CRing.sub_add_cancel
#print axioms UnifiedKissing.CRing.mul_sub
#print axioms UnifiedKissing.CRing.sub_mul
#print axioms UnifiedKissing.CRing.add_add_comm
#print axioms UnifiedKissing.CRing.sub_add_sub
#print axioms UnifiedKissing.CRing.rPow_add
#print axioms UnifiedKissing.CRing.rSum_congr
#print axioms UnifiedKissing.CRing.rSum_zero
#print axioms UnifiedKissing.CRing.rSum_add
#print axioms UnifiedKissing.CRing.rSum_mul_left
#print axioms UnifiedKissing.CRing.rSum_mul_right
#print axioms UnifiedKissing.CRing.rSum_single
#print axioms UnifiedKissing.CRing.fSum_congr
#print axioms UnifiedKissing.CRing.fSum_zero
#print axioms UnifiedKissing.CRing.fSum_add
#print axioms UnifiedKissing.CRing.fSum_neg
#print axioms UnifiedKissing.CRing.fSum_sub
#print axioms UnifiedKissing.CRing.fSum_mul_left
#print axioms UnifiedKissing.CRing.fSum_mul_right
#print axioms UnifiedKissing.CRing.fSum_comm
#print axioms UnifiedKissing.CRing.fSum_single
#print axioms UnifiedKissing.CRing.fSum_single_sym
#print axioms UnifiedKissing.CRing.rNMul_zero
#print axioms UnifiedKissing.CRing.rNMul_one
#print axioms UnifiedKissing.CRing.rNMul_add_left
#print axioms UnifiedKissing.CRing.rNMul_add_right
#print axioms UnifiedKissing.CRing.rNMul_mul_left
#print axioms UnifiedKissing.CRing.rNMul_mul_assoc
#print axioms UnifiedKissing.CRing.rNMul_mul_assoc_right
#print axioms UnifiedKissing.CRing.rNMul_neg_distrib
#print axioms UnifiedKissing.CRing.rNMul_sub_right
#print axioms UnifiedKissing.CRing.rNMul_of_zero
#print axioms UnifiedKissing.CRing.fSum_const
#print axioms UnifiedKissing.CRing.fSum_rNMul
#print axioms UnifiedKissing.CRing.rZMul_zero
#print axioms UnifiedKissing.CRing.rZMul_one
#print axioms UnifiedKissing.CRing.rZMul_ofNat
#print axioms UnifiedKissing.CRing.rZMul_neg
#print axioms UnifiedKissing.CRing.rZMul_add
#print axioms UnifiedKissing.CRing.rZMul_add_right
#print axioms UnifiedKissing.CRing.rZMul_mul_assoc
#print axioms UnifiedKissing.CRing.rZMul_mul_assoc_right
#print axioms UnifiedKissing.CRing.rZMul_mul_left
#print axioms UnifiedKissing.CRing.rZMul_mul_rZMul
#print axioms UnifiedKissing.CRing.ofInt_zero
#print axioms UnifiedKissing.CRing.ofInt_one
#print axioms UnifiedKissing.CRing.ofInt_add
#print axioms UnifiedKissing.CRing.ofInt_neg
#print axioms UnifiedKissing.CRing.ofInt_mul
#print axioms UnifiedKissing.CRing.ofInt_mul_ofInt
#print axioms UnifiedKissing.CRing.rZMul_of_zero
#print axioms UnifiedKissing.CRing.rSumL_add
#print axioms UnifiedKissing.CRing.rSumL_mul_left
#print axioms UnifiedKissing.CRing.rSumL_mul_right
#print axioms UnifiedKissing.CRing.rSumL_rNMul
#print axioms UnifiedKissing.CRing.rSumL_congr
#print axioms UnifiedKissing.CRing.rSumL_rZMul
#print axioms UnifiedKissing.CRing.rSumL_const
#print axioms UnifiedKissing.CRing.rSumL_fSum
#print axioms UnifiedKissing.CRing.rSumL_filter_split
#print axioms UnifiedKissing.CRing.dot_comm
#print axioms UnifiedKissing.CRing.dot_add_left
#print axioms UnifiedKissing.CRing.dot_add_right
#print axioms UnifiedKissing.CRing.dot_rZMul_left
#print axioms UnifiedKissing.CRing.dot_rZMul_right
#print axioms UnifiedKissing.CRing.dot_zero_left
#print axioms UnifiedKissing.CRing.dot_zero_right
#print axioms UnifiedKissing.ORing.lt_irrefl
#print axioms UnifiedKissing.ORing.le_of_lt
#print axioms UnifiedKissing.ORing.lt_of_le_of_lt
#print axioms UnifiedKissing.ORing.lt_of_lt_of_le
#print axioms UnifiedKissing.ORing.lt_trans
#print axioms UnifiedKissing.ORing.add_le_add_right
#print axioms UnifiedKissing.ORing.add_le_add
#print axioms UnifiedKissing.ORing.add_nonneg
#print axioms UnifiedKissing.ORing.add_lt_add_left
#print axioms UnifiedKissing.ORing.add_lt_add_right
#print axioms UnifiedKissing.ORing.add_pos_of_nonneg_of_pos
#print axioms UnifiedKissing.ORing.add_pos_of_pos_of_nonneg
#print axioms UnifiedKissing.ORing.neg_le_neg
#print axioms UnifiedKissing.ORing.sub_nonneg_of_le
#print axioms UnifiedKissing.ORing.le_of_sub_nonneg
#print axioms UnifiedKissing.ORing.sub_nonneg_iff
#print axioms UnifiedKissing.ORing.sub_pos_iff
#print axioms UnifiedKissing.ORing.sub_nonpos_of_le
#print axioms UnifiedKissing.ORing.neg_nonneg_of_nonpos
#print axioms UnifiedKissing.ORing.nonpos_of_neg_nonneg
#print axioms UnifiedKissing.ORing.neg_pos_of_neg
#print axioms UnifiedKissing.ORing.sq_nonneg
#print axioms UnifiedKissing.ORing.sq_pos_of_ne_zero
#print axioms UnifiedKissing.ORing.mul_nonpos_of_nonneg_of_nonpos
#print axioms UnifiedKissing.ORing.mul_nonpos_of_nonpos_of_nonneg
#print axioms UnifiedKissing.ORing.mul_le_mul_of_nonneg_left
#print axioms UnifiedKissing.ORing.mul_le_mul_of_nonneg_right
#print axioms UnifiedKissing.ORing.mul_lt_mul_of_pos_left
#print axioms UnifiedKissing.ORing.nonneg_of_pos_mul_nonneg
#print axioms UnifiedKissing.ORing.le_of_sq_le_sq
#print axioms UnifiedKissing.ORing.rPow_nonneg
#print axioms UnifiedKissing.ORing.fSum_nonneg
#print axioms UnifiedKissing.ORing.rSumL_nonneg
#print axioms UnifiedKissing.ORing.rSumL_nonpos
#print axioms UnifiedKissing.ORing.rSumL_le_rSumL
#print axioms UnifiedKissing.ORing.eq_zero_of_add_eq_zero_of_nonneg
#print axioms UnifiedKissing.ORing.eq_zero_of_add_eq_zero_of_nonpos
#print axioms UnifiedKissing.ORing.fSum_eq_zero_of_nonneg
#print axioms UnifiedKissing.ORing.rSumL_eq_zero_of_nonneg
#print axioms UnifiedKissing.ORing.rSumL_eq_zero_of_nonpos
#print axioms UnifiedKissing.ORing.mul_eq_zero_iff
#print axioms UnifiedKissing.ORing.eq_zero_of_sq_eq_zero
#print axioms UnifiedKissing.ORing.rNMul_nonneg
#print axioms UnifiedKissing.ORing.rNMul_pos
#print axioms UnifiedKissing.ORing.rNMul_le_rNMul_left
#print axioms UnifiedKissing.ORing.rNMul_one_pos
#print axioms UnifiedKissing.ORing.rNMul_cancel_nonneg
#print axioms UnifiedKissing.ORing.rNMul_eq_zero_of_pos
#print axioms UnifiedKissing.ORing.rNMul_one_le_iff
#print axioms UnifiedKissing.ORing.ofInt_nonneg
#print axioms UnifiedKissing.ORing.ofInt_pos
#print axioms UnifiedKissing.ORing.ofInt_eq_zero_iff
#print axioms UnifiedKissing.ORing.ofInt_inj
#print axioms UnifiedKissing.ORing.ofInt_le_ofInt
#print axioms UnifiedKissing.ORing.ofInt_le_iff
#print axioms UnifiedKissing.ORing.unit_dot_add_one_nonneg
#print axioms UnifiedKissing.ORing.unit_dot_neg_one_eq_neg
#print axioms UnifiedKissing.ORing.rSumL_double_le_diag
#print axioms UnifiedKissing.OField.inv_mul_cancel
#print axioms UnifiedKissing.OField.inv_pos
#print axioms UnifiedKissing.isUnitKissingRing_nodup
#print axioms UnifiedKissing.UPoly.eval_add
#print axioms UnifiedKissing.UPoly.eval_scale
#print axioms UnifiedKissing.UPoly.eval_sub
#print axioms UnifiedKissing.UPoly.eval_mul
#print axioms UnifiedKissing.UPoly.eval_trim
#print axioms UnifiedKissing.UPoly.eval_eq_of_trim_eq
#print axioms UnifiedKissing.cmpNat_eq_iff
#print axioms UnifiedKissing.cmpMono_eq_iff
#print axioms UnifiedKissing.evalMono_insertVar
#print axioms UnifiedKissing.evalMono_mergeVars
#print axioms UnifiedKissing.evalNorm_pInsert
#print axioms UnifiedKissing.evalNorm_pMerge
#print axioms UnifiedKissing.evalNorm_pNeg
#print axioms UnifiedKissing.evalNorm_pSub
#print axioms UnifiedKissing.evalNorm_pMulTerm
#print axioms UnifiedKissing.evalNorm_pMul
#print axioms UnifiedKissing.evalNorm_pConst
#print axioms UnifiedKissing.evalNorm_pVar
#print axioms UnifiedKissing.evalNorm_pScale
#print axioms UnifiedKissing.evalNorm_pPow
#print axioms UnifiedKissing.cring_norm_eq

-- UniversalGegenbauer (56 public theorems)
#print axioms UnifiedKissing.finSuccAbove_zero
#print axioms UnifiedKissing.finSuccAbove_ne
#print axioms UnifiedKissing.FinPerm.inj
#print axioms UnifiedKissing.fCons_zero
#print axioms UnifiedKissing.fCons_succ
#print axioms UnifiedKissing.delAt_zero_fCons
#print axioms UnifiedKissing.delAt_succ_fCons
#print axioms UnifiedKissing.insAt_self
#print axioms UnifiedKissing.delAt_insAt
#print axioms UnifiedKissing.insAt_zero
#print axioms UnifiedKissing.insAt_succ_fCons
#print axioms UnifiedKissing.insAt_eq_fCons_comp_inv
#print axioms UnifiedKissing.succAbove_predAbove
#print axioms UnifiedKissing.predAbove_succAbove
#print axioms UnifiedKissing.succAbove_delPerm
#print axioms UnifiedKissing.fSum_split
#print axioms UnifiedKissing.fSum_perm
#print axioms UnifiedKissing.frob_congr
#print axioms UnifiedKissing.frob_comm
#print axioms UnifiedKissing.frob_add_left
#print axioms UnifiedKissing.frob_add_right
#print axioms UnifiedKissing.frob_sub_left
#print axioms UnifiedKissing.frob_sub_right
#print axioms UnifiedKissing.frob_rNMul_left
#print axioms UnifiedKissing.frob_rNMul_right
#print axioms UnifiedKissing.frob_zero_left
#print axioms UnifiedKissing.frob_zero_right
#print axioms UnifiedKissing.frob_fSum_left
#print axioms UnifiedKissing.frob_fSum_right
#print axioms UnifiedKissing.frob_mul_left_const
#print axioms UnifiedKissing.frob_self_nonneg
#print axioms UnifiedKissing.frob_rSumL_left
#print axioms UnifiedKissing.frob_rSumL_right
#print axioms UnifiedKissing.frob_double_sum_nonneg
#print axioms UnifiedKissing.frob_insAt
#print axioms UnifiedKissing.alphaCoeff_pos
#print axioms UnifiedKissing.eval_gegenQPoly
#print axioms UnifiedKissing.tensorPow_insAt
#print axioms UnifiedKissing.harmTensor_symm
#print axioms UnifiedKissing.delAt_zero_fCons_double
#print axioms UnifiedKissing.delAt_zero_delAt_succ_fCons
#print axioms UnifiedKissing.delAt_succ_delAt_succ_fCons
#print axioms UnifiedKissing.succAbove_succ_zero
#print axioms UnifiedKissing.succAbove_succ_succ
#print axioms UnifiedKissing.harmTensor_radial
#print axioms UnifiedKissing.harmTensor_traceless
#print axioms UnifiedKissing.frob_harmTensor_tensorPow
#print axioms UnifiedKissing.frob_symm_traceless_delta_zero
#print axioms UnifiedKissing.frob_harmTensor_self_pair
#print axioms UnifiedKissing.gegenbauer_psd_oring
#print axioms UnifiedKissing.eval_gegenSumPolyGo
#print axioms UnifiedKissing.eval_gegenSumPoly
#print axioms UnifiedKissing.gegenSumGo_psd
#print axioms UnifiedKissing.delsarte_upper_bound_oring
#print axioms UnifiedKissing.frob_self_eq_zero
#print axioms UnifiedKissing.harmTensor_sum_zero_of_gegenbauer_zero

-- CapData (0 public theorems)

-- Cap4D (55 public theorems)
#print axioms UnifiedKissing.evalNorm_poly1N
#print axioms UnifiedKissing.musinF_factor
#print axioms UnifiedKissing.musinF_diag
#print axioms UnifiedKissing.evalNorm_bpolyN
#print axioms UnifiedKissing.bpolyR_nonneg
#print axioms UnifiedKissing.musinH_nonneg_oring
#print axioms UnifiedKissing.musinF_nonpos_oring
#print axioms UnifiedKissing.dot4_comm
#print axioms UnifiedKissing.dot4_zero_left
#print axioms UnifiedKissing.dot4_zero_right
#print axioms UnifiedKissing.dot4_add_left
#print axioms UnifiedKissing.dot4_add_right
#print axioms UnifiedKissing.dot4_scale_left
#print axioms UnifiedKissing.dot4_scale_right
#print axioms UnifiedKissing.dot4_sub_left
#print axioms UnifiedKissing.dot4_sub_right
#print axioms UnifiedKissing.dot4_self_nonneg
#print axioms UnifiedKissing.dot4_self_eq_zero_iff
#print axioms UnifiedKissing.cauchy_schwarz_4d
#print axioms UnifiedKissing.dot4_projOrtho_self_eq_zero
#print axioms UnifiedKissing.dot4_projOrtho_pair
#print axioms UnifiedKissing.dot4_projOrtho_norm_sq
#print axioms UnifiedKissing.evalPoly1_eq_UPoly_eval
#print axioms UnifiedKissing.musinF500_trim_eq
#print axioms UnifiedKissing.musinF500_gegenQ4_expansion
#print axioms UnifiedKissing.dot4_eq_dot
#print axioms UnifiedKissing.musinF_delsarte_lower_oring
#print axioms UnifiedKissing.dd_cholesky_quadForm_nonneg
#print axioms UnifiedKissing.psd_kernel_double_sum_nonneg
#print axioms UnifiedKissing.frob4_tensorA4_eq_P2
#print axioms UnifiedKissing.quadFormR_nonneg_of_checkDD
#print axioms UnifiedKissing.pd_M0_oring
#print axioms UnifiedKissing.pd_M1_oring
#print axioms UnifiedKissing.pd_M2_oring
#print axioms UnifiedKissing.pd_Sd0_oring
#print axioms UnifiedKissing.pd_Sd1_oring
#print axioms UnifiedKissing.pd_one_oring
#print axioms UnifiedKissing.pd_half_oring
#print axioms UnifiedKissing.pd_gram_oring
#print axioms UnifiedKissing.pd_x1sq_oring
#print axioms UnifiedKissing.evalP3R_append
#print axioms UnifiedKissing.evalP3R_scale
#print axioms UnifiedKissing.evalP3R_swap
#print axioms UnifiedKissing.evalP3R_insert
#print axioms UnifiedKissing.evalP3R_norm
#print axioms UnifiedKissing.evalP3R_merge
#print axioms UnifiedKissing.evalP3R_mul
#print axioms UnifiedKissing.evalP3R_biP3
#print axioms UnifiedKissing.evalP3R_quadP3
#print axioms UnifiedKissing.musinF_u_P3_eq
#print axioms UnifiedKissing.diag_ineq_oring
#print axioms UnifiedKissing.off_ineq_oring
#print axioms UnifiedKissing.musin_cap_bound_3110_oring
#print axioms UnifiedKissing.musin_kissing4_le_24_of_cap_bound_oring
#print axioms UnifiedKissing.kissing4_le_24_oring

-- LowDimAnd4D (18 public theorems)
#print axioms UnifiedKissing.kissing1_le_2_oring
#print axioms UnifiedKissing.kissing1_attained_oring
#print axioms UnifiedKissing.kissing1_eq_2_oring
#print axioms UnifiedKissing.kissing1_eq_2_ofield
#print axioms UnifiedKissing.eval_polyF2UPoly
#print axioms UnifiedKissing.polyF2_trim_eq
#print axioms UnifiedKissing.polyF2_gegenQ_expansion
#print axioms UnifiedKissing.polyF2_diag
#print axioms UnifiedKissing.polyF2_nonpos_oring
#print axioms UnifiedKissing.kissing2_le_6_oring
#print axioms UnifiedKissing.kissing2_le_6_ofield
#print axioms UnifiedKissing.kissing2_le_6_int
#print axioms UnifiedKissing.hex2_attained_of_sqrt3_ofield
#print axioms UnifiedKissing.kissing2_eq_6_of_sqrt3_ofield
#print axioms UnifiedKissing.kissing4_le_24_ofield
#print axioms UnifiedKissing.kissing4_le_24_int
#print axioms UnifiedKissing.cell24_attained_ofield
#print axioms UnifiedKissing.kissing4_eq_24_ofield

-- Kissing8E8 (27 public theorems)
#print axioms UnifiedKissing.eval_polyF8UPoly
#print axioms UnifiedKissing.polyF8_trim_eq
#print axioms UnifiedKissing.polyF8_gegenQ_expansion
#print axioms UnifiedKissing.polyF8_diag
#print axioms UnifiedKissing.polyF8_nonpos_oring
#print axioms UnifiedKissing.kissing8_le_240_oring
#print axioms UnifiedKissing.kissing8_le_240_ofield
#print axioms UnifiedKissing.kissing8_le_240_int
#print axioms UnifiedKissing.intSum_add
#print axioms UnifiedKissing.intSum_sub
#print axioms UnifiedKissing.intSum_nonneg
#print axioms UnifiedKissing.intSum_ge_single
#print axioms UnifiedKissing.intSum_ge_pair
#print axioms UnifiedKissing.intDot_sub_self
#print axioms UnifiedKissing.in2E8_sub
#print axioms UnifiedKissing.fin_exists_or_forall_not
#print axioms UnifiedKissing.in2E8_min_norm
#print axioms UnifiedKissing.in2E8_pairwise_dot
#print axioms UnifiedKissing.e8IntRaw_len
#print axioms UnifiedKissing.e8IntRaw_valid
#print axioms UnifiedKissing.e8IntRaw_nodup
#print axioms UnifiedKissing.intDot_hadamard8
#print axioms UnifiedKissing.ofInt_four_ne_zero
#print axioms UnifiedKissing.dot8_embedE8
#print axioms UnifiedKissing.inv4_sq_mul_16
#print axioms UnifiedKissing.e8_attained_ofield
#print axioms UnifiedKissing.kissing8_eq_240_ofield

-- Kissing24Leech (63 public theorems)
#print axioms UnifiedKissing.eval_polyF24UPoly
#print axioms UnifiedKissing.polyF24_trim_eq
#print axioms UnifiedKissing.polyF24_gegenQ_expansion
#print axioms UnifiedKissing.polyF24_diag
#print axioms UnifiedKissing.polyF24_nonpos_oring
#print axioms UnifiedKissing.kissing24_le_196560_oring
#print axioms UnifiedKissing.kissing24_le_196560_ofield
#print axioms UnifiedKissing.kissing24_le_196560_int
#print axioms UnifiedKissing.popcountN_xor_and_mod2
#print axioms UnifiedKissing.popcountN_le
#print axioms UnifiedKissing.popcountN_eq_zero_iff
#print axioms UnifiedKissing.pop24Fast_eq_popcount24
#print axioms UnifiedKissing.nat_xor_lt_pow2
#print axioms UnifiedKissing.inGolay_zero
#print axioms UnifiedKissing.inGolay_allOnes
#print axioms UnifiedKissing.inGolay_xor
#print axioms UnifiedKissing.golayEncodeK_inGolay
#print axioms UnifiedKissing.golayEncode_inGolay
#print axioms UnifiedKissing.golayEncode_low12
#print axioms UnifiedKissing.inGolay_eq_encode
#print axioms UnifiedKissing.golayEncode_props
#print axioms UnifiedKissing.inGolay_weights
#print axioms UnifiedKissing.packBits24_go_lt
#print axioms UnifiedKissing.packBits24_go_testBit
#print axioms UnifiedKissing.packBits24_lt
#print axioms UnifiedKissing.packBits24_testBit
#print axioms UnifiedKissing.packBits24_xor
#print axioms UnifiedKissing.packBits24_true
#print axioms UnifiedKissing.packBits24_false
#print axioms UnifiedKissing.inLeech_sub
#print axioms UnifiedKissing.inLeech_min_norm
#print axioms UnifiedKissing.inLeech_pairwise_dot
#print axioms UnifiedKissing.pairwise_map_of_inj
#print axioms UnifiedKissing.pairwise_append
#print axioms UnifiedKissing.pairwise_flatMap
#print axioms UnifiedKissing.length_flatMap_const
#print axioms UnifiedKissing.pairwise_range_lt
#print axioms UnifiedKissing.shape1List_len
#print axioms UnifiedKissing.shape1Vec_valid
#print axioms UnifiedKissing.shape1List_valid
#print axioms UnifiedKissing.shape1List_pairwise
#print axioms UnifiedKissing.octadTree_len_eq
#print axioms UnifiedKissing.octadMsgs_len
#print axioms UnifiedKissing.octadMsgs_mem_props
#print axioms UnifiedKissing.octadMsgs_pairwise_lt
#print axioms UnifiedKissing.shape2List_len
#print axioms UnifiedKissing.exists_index_of_rank
#print axioms UnifiedKissing.shape2List_valid
#print axioms UnifiedKissing.shape2List_pairwise
#print axioms UnifiedKissing.shape3List_len
#print axioms UnifiedKissing.shape3Vec_valid
#print axioms UnifiedKissing.shape3List_valid
#print axioms UnifiedKissing.shape3List_pairwise
#print axioms UnifiedKissing.leechIntList_len
#print axioms UnifiedKissing.leechIntList_valid
#print axioms UnifiedKissing.leechIntList_pairwise
#print axioms UnifiedKissing.intDot_hadamard24
#print axioms UnifiedKissing.ofInt_eight_ne_zero
#print axioms UnifiedKissing.inv8_sq_mul_64
#print axioms UnifiedKissing.dot24_embedLeech24
#print axioms UnifiedKissing.leech24_attained_ofield
#print axioms UnifiedKissing.kissing24_eq_196560_ofield
#print axioms UnifiedKissing.kissing_8_and_24_ofield

-- SphericalDesignRigidity (28 public theorems)
#print axioms UnifiedKissing.rSumL_double_eq_diag_add_offDiag
#print axioms UnifiedKissing.offDiagSum_nonpos
#print axioms UnifiedKissing.offDiagSum_eq_zero_pairwise
#print axioms UnifiedKissing.gegenSumGo_eq_zero_each
#print axioms UnifiedKissing.pairwise_mem_ne
#print axioms UnifiedKissing.delsarte_tight_rigidity_oring
#print axioms UnifiedKissing.eqBool_eq_true_iff
#print axioms UnifiedKissing.countScaledDot_cons_eq
#print axioms UnifiedKissing.countScaledDot_cons_ne
#print axioms UnifiedKissing.sum_countScaledDot_eq_length
#print axioms UnifiedKissing.rSumL_eq_ofInt_bucket_sum
#print axioms UnifiedKissing.countScaledDot_self_eq_one
#print axioms UnifiedKissing.antipode_mem_of_count_neg_eq_one
#print axioms UnifiedKissing.eval_scaleUPoly
#print axioms UnifiedKissing.evalUPoly_ofInt
#print axioms UnifiedKissing.gegenQPoly_len
#print axioms UnifiedKissing.gegenQ_eval_of_rZMul_eq
#print axioms UnifiedKissing.gegenQ_neg_parity
#print axioms UnifiedKissing.rSumL_eq_of_nodup_subset
#print axioms UnifiedKissing.gegenQ_odd_sum_zero_of_antipodal
#print axioms UnifiedKissing.bannai_sloane_d2_oring
#print axioms UnifiedKissing.kissing2_attained_iff_sqrt3_ofield
#print axioms UnifiedKissing.bannai_sloane_e8_oring
#print axioms UnifiedKissing.bannai_sloane_leech24_oring
#print axioms UnifiedKissing.zComb_integral_and_even
#print axioms UnifiedKissing.e8_optimal_zspan_even_integral_oring
#print axioms UnifiedKissing.leech24_optimal_zspan_even_integral_oring
#print axioms UnifiedKissing.unified_kissing_grand_theorem_ofield
