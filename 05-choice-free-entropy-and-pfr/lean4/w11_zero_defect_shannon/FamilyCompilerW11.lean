-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import H21ConcreteW10
import LimitOrderW11
import FarkasLimitW11
import ShannonCompilerW11
import ZhangYeungConcreteW11
import CopyCompilerW11
import MatusFamilyW11

namespace FamilyCompilerW11

open EntropyW10 GibbsW10 FarkasTransferW10 H21ConcreteW10 LimitOrderW11 FarkasLimitW11 ShannonCompilerW11
open ZhangYeungConcreteW11 MatusFamilyW11

def famG (ra rb rc : LinRow) (s : Nat) (v : Nat → Int) : Int :=
  (s : Int) * evalRow ra v + evalRow rb v + (tri s : Int) * evalRow rc v

def gq0 (ra rb : LinRow) : LinRow := rb ++ negRow (liftRow rb) ++ liftRow ra
def gq1 (ra rc : LinRow) : LinRow := ra ++ negRow (liftRow ra) ++ liftRow rc
def gq2 (rc : LinRow) : LinRow := negRow (liftRow rc) ++ rc

def lowOk (r : LinRow) : Bool := r.all (fun t => decide (t.idx < 16) && decide (t.idx ≠ 0))

theorem lowOk_spec (r : LinRow) (h : lowOk r = true) : ∀ t, t ∈ r → t.idx < 16 ∧ t.idx ≠ 0 := by
  intro t ht
  have h1 := List.all_eq_true.mp h t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1

theorem famG_congr (ra rb rc : LinRow) (ha : lowOk ra = true) (hb : lowOk rb = true) (hc : lowOk rc = true)
    (s : Nat) (v w : Nat → Int) (h : ∀ i, i < 16 → i ≠ 0 → v i = w i) : famG ra rb rc s v = famG ra rb rc s w := by
  unfold famG
  rw [evalRow_congr ra v w (fun t ht => h t.idx (lowOk_spec ra ha t ht).1 (lowOk_spec ra ha t ht).2),
    evalRow_congr rb v w (fun t ht => h t.idx (lowOk_spec rb hb t ht).1 (lowOk_spec rb hb t ht).2),
    evalRow_congr rc v w (fun t ht => h t.idx (lowOk_spec rc hc t ht).1 (lowOk_spec rc hc t ht).2)]

theorem famG_smul (ra rb rc : LinRow) (s : Nat) (D : Int) (v : Nat → Int) :
    famG ra rb rc s (fun i => D * v i) = D * famG ra rb rc s v := by
  unfold famG
  rw [evalRow_smul, evalRow_smul, evalRow_smul, Int.mul_add, Int.mul_add, Int.mul_left_comm D (s : Int),
    Int.mul_left_comm D (tri s : Int)]

theorem famG_step (ra rb rc : LinRow) (s : Nat) (v : Nat → Int) :
    famG ra rb rc (s + 1) v = famG ra rb rc s (fun i => v (i ||| 16)) + evalRow (gq0 ra rb) v +
      ((s + 1 : Nat) : Int) * evalRow (gq1 ra rc) v + (tri (s + 1) : Int) * evalRow (gq2 rc) v := by
  unfold famG gq0 gq1 gq2
  simp only [evalRow_append, evalRow_negRow, evalRow_liftRow]
  generalize evalRow ra v = x1
  generalize evalRow rb v = x2
  generalize evalRow rc v = x3
  generalize evalRow ra (fun i => v (i ||| 16)) = y1
  generalize evalRow rb (fun i => v (i ||| 16)) = y2
  generalize evalRow rc (fun i => v (i ||| 16)) = y3
  have e : (tri (s + 1) : Int) = (tri s : Int) + (s : Int) + 1 := by
    show ((tri s + (s + 1) : Nat) : Int) = _
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_one, Int.add_assoc]
  have e2 : ((s + 1 : Nat) : Int) = (s : Int) + 1 := by rw [Int.natCast_add, Int.natCast_one]
  rw [e, e2]
  generalize (s : Int) = S
  generalize (tri s : Int) = T
  simp only [Int.add_mul, Int.mul_add, Int.mul_neg, Int.one_mul]
  omega

theorem family_compiler (ra rb rc : LinRow) (ha : lowOk ra = true) (hb : lowOk rb = true) (hc : lowOk rc = true)
    (hbase : ∀ {β : Type} (L : Law β) (A B C D : β → Nat),
      LimNonpos (fun M => evalRow rb (entVec L (Yv A B C D) 4 M)) L.pts.length)
    (e0 e1 e2 : List (Nat × ElemRow)) (c0 c1 c2 : List (Nat × Nat))
    (h0 : verifySlackedFarkas (gq0 ra rb) (stepRows e0 c0) [] = true)
    (h1 : verifySlackedFarkas (gq1 ra rc) (stepRows e1 c1) [] = true)
    (h2 : verifySlackedFarkas (gq2 rc) (stepRows e2 c2) [] = true) (s : Nat) :
    ∀ {α : Type} (L : Law α) (b c a d : α → Nat),
      LimNonpos (fun M => famG ra rb rc s (entVec L (Yv b c a d) 4 M)) L.pts.length := by
  induction s with
  | zero =>
    intro α L b c a d
    exact limNonpos_mono _ _ _ (fun M => Int.le_of_eq (by
      unfold famG
      show ((0 : Nat) : Int) * _ + _ + ((0 : Nat) : Int) * _ = _
      rw [Int.natCast_zero, Int.zero_mul, Int.zero_mul, Int.zero_add, Int.add_zero])) (hbase L b c a d)
  | succ s ih =>
    intro α L b c a d
    have hIH := ih (condJoin L (keyAB b c)) (pk (bnd L b c a) b a) (pk (bnd L b c a) c a)
      (pk (bnd L b c a) a a) (pk (bnd L b c a) d a)
    have hIH' : LimNonpos (fun M => famG ra rb rc s (fun i => entVec (condJoin L (keyAB b c)) (Xc b c a d) 5 M (i ||| 16)))
        (condJoin L (keyAB b c)).pts.length :=
      limNonpos_mono _ _ _ (fun M => Int.le_of_eq
        (famG_congr ra rb rc ha hb hc s _ _ (fun i hi hi0 => entVec_lift L b c a d M i hi hi0)).symm) hIH
    have g0 := step_compiler L b c a d (gq0 ra rb) e0 c0 h0
    have g1 := limNonpos_smul (s + 1) _ _ (step_compiler L b c a d (gq1 ra rc) e1 c1 h1)
    have g2 := limNonpos_smul (tri (s + 1)) _ _ (step_compiler L b c a d (gq2 rc) e2 c2 h2)
    have hJ : LimNonpos (fun M => famG ra rb rc (s + 1) (entVec (condJoin L (keyAB b c)) (Xc b c a d) 5 M))
        (condJoin L (keyAB b c)).pts.length := by
      apply limNonpos_mono _ _ _ (fun M => Int.le_of_eq (famG_step ra rb rc s _))
      exact limNonpos_add _ _ _ (limNonpos_add _ _ _ (limNonpos_add _ _ _ hIH' g0) g1) g2
    apply transfer_lim L b c _ _ _ hJ
    intro M hM
    rw [← famG_smul]
    apply famG_congr ra rb rc ha hb hc
    intro i hi _
    exact entVec_transfer L b c a d M i (Nat.testBit_lt_two_pow (by omega)) hM

theorem matus_via_family_compiler (s : Nat) {α : Type} (L : Law α) (b c a d : α → Nat) :
    LimNonpos (fun M => famG nING nIBC nX s (entVec L (Yv b c a d) 4 M)) L.pts.length :=
  family_compiler nING nIBC nX (by decide) (by decide) (by decide)
    (fun L A B C D => shannon_compiler nIBC [(1, .submod 5 6)] (by decide) L (Yv A B C D) 4)
    q0Elems q1Elems q2Elems q0Copy q1Copy q2Copy q0_cert q1_cert q2_cert s L b c a d

end FamilyCompilerW11
