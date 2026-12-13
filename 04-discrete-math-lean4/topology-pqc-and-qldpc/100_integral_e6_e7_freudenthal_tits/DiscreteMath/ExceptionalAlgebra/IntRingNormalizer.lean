-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.IntRingMeta

namespace DiscreteMath.ExceptionalAlgebra.IntRingNormalizer

inductive RE where
  | atom : Nat → RE
  | lit : Int → RE
  | add : RE → RE → RE
  | mul : RE → RE → RE
  | neg : RE → RE
  | sub : RE → RE → RE
  | pow : RE → Nat → RE

def RE.ev (ρ : List Int) : RE → Int
  | .atom i => ρ.getD i 0
  | .lit c => c
  | .add a b => a.ev ρ + b.ev ρ
  | .mul a b => a.ev ρ * b.ev ρ
  | .neg a => - a.ev ρ
  | .sub a b => a.ev ρ - b.ev ρ
  | .pow a n => a.ev ρ ^ n

def mev (ρ : List Int) : List Nat → Int
  | [] => 1
  | i :: m => ρ.getD i 0 * mev ρ m

def pev (ρ : List Int) : List (Int × List Nat) → Int
  | [] => 0
  | t :: p => t.1 * mev ρ t.2 + pev ρ p

def pneg (p : List (Int × List Nat)) : List (Int × List Nat) :=
  p.map (fun t => (-t.1, t.2))

def tmul (t : Int × List Nat) (q : List (Int × List Nat)) : List (Int × List Nat) :=
  q.map (fun s => (t.1 * s.1, t.2 ++ s.2))

def pmul : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], _ => []
  | t :: p, q => tmul t q ++ pmul p q

def ppow (p : List (Int × List Nat)) : Nat → List (Int × List Nat)
  | 0 => [(1, [])]
  | n + 1 => pmul (ppow p n) p

def RE.toPoly : RE → List (Int × List Nat)
  | .atom i => [(1, [i])]
  | .lit c => [(c, [])]
  | .add a b => a.toPoly ++ b.toPoly
  | .mul a b => pmul a.toPoly b.toPoly
  | .neg a => pneg a.toPoly
  | .sub a b => a.toPoly ++ pneg b.toPoly
  | .pow a n => ppow a.toPoly n

def minsert (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: m => if i ≤ j then i :: j :: m else j :: minsert i m

def msort : List Nat → List Nat
  | [] => []
  | i :: m => minsert i (msort m)

def mlt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: m, j :: n => if i < j then true else if j < i then false else mlt m n

def tinsert (t : Int × List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => [t]
  | s :: p =>
    if t.2 = s.2 then (t.1 + s.1, s.2) :: p
    else if mlt t.2 s.2 = true then t :: s :: p
    else s :: tinsert t p

def tcollect : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | t :: p => tinsert (t.1, msort t.2) (tcollect p)

def tprune : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | t :: p => if t.1 = 0 then tprune p else t :: tprune p

def canon (p : List (Int × List Nat)) : List (Int × List Nat) :=
  tprune (tcollect p)

theorem pev_append (ρ : List Int) (p q : List (Int × List Nat)) :
    pev ρ (p ++ q) = pev ρ p + pev ρ q := by
  induction p with
  | nil => simp only [List.nil_append, pev, Int.zero_add]
  | cons t p ih => simp only [List.cons_append, pev, ih, Int.add_assoc]

theorem pev_pneg (ρ : List Int) (p : List (Int × List Nat)) :
    pev ρ (pneg p) = - pev ρ p := by
  induction p with
  | nil => simp only [pneg, List.map, pev, Int.neg_zero]
  | cons t p ih =>
    simp only [pneg, List.map] at ih ⊢
    simp only [pev, ih, Int.neg_add, Int.neg_mul]

theorem mev_append (ρ : List Int) (m n : List Nat) :
    mev ρ (m ++ n) = mev ρ m * mev ρ n := by
  induction m with
  | nil => simp only [List.nil_append, mev, Int.one_mul]
  | cons i m ih => simp only [List.cons_append, mev, ih, Int.mul_assoc]

theorem pev_tmul (ρ : List Int) (t : Int × List Nat) (q : List (Int × List Nat)) :
    pev ρ (tmul t q) = t.1 * mev ρ t.2 * pev ρ q := by
  induction q with
  | nil => simp only [tmul, List.map, pev, Int.mul_zero]
  | cons s q ih =>
    simp only [tmul, List.map] at ih ⊢
    simp only [pev, ih, mev_append, Int.mul_add]
    congr 1
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm s.1 (mev ρ t.2) (mev ρ s.2)]

theorem pev_pmul (ρ : List Int) (p q : List (Int × List Nat)) :
    pev ρ (pmul p q) = pev ρ p * pev ρ q := by
  induction p with
  | nil => simp only [pmul, pev, Int.zero_mul]
  | cons t p ih => simp only [pmul, pev_append, pev_tmul, ih, pev, Int.add_mul]

theorem pev_ppow (ρ : List Int) (p : List (Int × List Nat)) (n : Nat) :
    pev ρ (ppow p n) = pev ρ p ^ n := by
  induction n with
  | zero => simp only [ppow, pev, mev, Int.mul_one, Int.add_zero, Int.pow_zero]
  | succ n ih => simp only [ppow, pev_pmul, ih, Int.pow_succ]

theorem toPoly_sound (ρ : List Int) (e : RE) : pev ρ e.toPoly = e.ev ρ := by
  induction e with
  | atom i => simp only [RE.toPoly, pev, mev, Int.mul_one, Int.one_mul, Int.add_zero, RE.ev]
  | lit c => simp only [RE.toPoly, pev, mev, Int.mul_one, Int.add_zero, RE.ev]
  | add a b iha ihb => simp only [RE.toPoly, pev_append, iha, ihb, RE.ev]
  | mul a b iha ihb => simp only [RE.toPoly, pev_pmul, iha, ihb, RE.ev]
  | neg a iha => simp only [RE.toPoly, pev_pneg, iha, RE.ev]
  | sub a b iha ihb => simp only [RE.toPoly, pev_append, pev_pneg, iha, ihb, RE.ev, Int.sub_eq_add_neg]
  | pow a n iha => simp only [RE.toPoly, pev_ppow, iha, RE.ev]

theorem mev_minsert (ρ : List Int) (i : Nat) (m : List Nat) :
    mev ρ (minsert i m) = ρ.getD i 0 * mev ρ m := by
  induction m with
  | nil => simp only [minsert, mev]
  | cons j m ih =>
    simp only [minsert]
    cases Nat.decLe i j with
    | isTrue h => simp only [h, ite_true, mev]
    | isFalse h =>
      simp only [h, ite_false, mev, ih]
      exact Int.mul_left_comm _ _ _

theorem mev_msort (ρ : List Int) (m : List Nat) : mev ρ (msort m) = mev ρ m := by
  induction m with
  | nil => rfl
  | cons i m ih => simp only [msort, mev_minsert, ih, mev]

theorem pev_tinsert (ρ : List Int) (t : Int × List Nat) (p : List (Int × List Nat)) :
    pev ρ (tinsert t p) = t.1 * mev ρ t.2 + pev ρ p := by
  induction p with
  | nil => simp only [tinsert, pev]
  | cons s p ih =>
    simp only [tinsert]
    cases instDecidableEqList t.2 s.2 with
    | isTrue h =>
      simp only [h, ite_true, pev, Int.add_mul, Int.add_assoc]
    | isFalse h =>
      simp only [h, ite_false]
      cases (mlt t.2 s.2) with
      | true => simp only [ite_true, pev]
      | false =>
        simp only [Bool.false_eq_true, ite_false, pev, ih]
        exact Int.add_left_comm _ _ _

theorem pev_tcollect (ρ : List Int) (p : List (Int × List Nat)) :
    pev ρ (tcollect p) = pev ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih => simp only [tcollect, pev_tinsert, mev_msort, ih, pev]

theorem pev_tprune (ρ : List Int) (p : List (Int × List Nat)) :
    pev ρ (tprune p) = pev ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [tprune]
    cases Int.decEq t.1 0 with
    | isTrue h => simp only [h, ite_true, ih, pev, Int.zero_mul, Int.zero_add]
    | isFalse h => simp only [h, ite_false, pev, ih]

theorem pev_canon (ρ : List Int) (p : List (Int × List Nat)) :
    pev ρ (canon p) = pev ρ p := by
  simp only [canon, pev_tprune, pev_tcollect]

theorem ring_sound (ρ : List Int) (e1 e2 : RE)
    (h : decide (canon e1.toPoly = canon e2.toPoly) = true) : e1.ev ρ = e2.ev ρ := by
  have h' : canon e1.toPoly = canon e2.toPoly := of_decide_eq_true h
  rw [← toPoly_sound ρ e1, ← toPoly_sound ρ e2, ← pev_canon ρ e1.toPoly, ← pev_canon ρ e2.toPoly, h']

theorem int_ring_selftest_square (a b : Int) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  int_ring

theorem int_ring_selftest_cancel (a b c : Int) : (a - b) * c + b * c - a * c = 0 := by
  int_ring

theorem int_ring_selftest_cast (k m : Nat) (x : Int) : ((k + 1 + m * 2 : Nat) : Int) * x = (k : Int) * x + x + 2 * (m : Int) * x := by
  int_ring

theorem int_ring_selftest_symbolic_pow (y : Int) (n : Nat) : y ^ (n + 2) = y * y ^ n * y := by
  int_ring

theorem int_ring_selftest_pow (x h : Int) : (x + h) ^ 3 = x ^ 3 + 3 * x ^ 2 * h + 3 * x * h ^ 2 + h ^ 3 := by
  int_ring

end DiscreteMath.ExceptionalAlgebra.IntRingNormalizer
