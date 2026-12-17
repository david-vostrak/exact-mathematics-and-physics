-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import H21ConcreteW10
import LimitOrderW11
import FarkasLimitW11
import ShannonCompilerW11
import ZhangYeungW11
import CopyLemmaW11
import ZhangYeungConcreteW11
import CopyCompilerW11

namespace MatusFamilyW11

open EntropyW10 GibbsW10 FarkasTransferW10 H21ConcreteW10 LimitOrderW11 FarkasLimitW11 ShannonCompilerW11
open ZhangYeungW11 CopyLemmaW11 ZhangYeungConcreteW11 CopyCompilerW11

def nING : LinRow := [⟨1, 1⟩, ⟨3, -1⟩, ⟨4, 1⟩, ⟨5, -1⟩, ⟨6, -1⟩, ⟨7, 1⟩, ⟨9, -1⟩, ⟨10, 1⟩, ⟨12, -1⟩, ⟨13, 1⟩]
def nIBC : LinRow := [⟨4, 1⟩, ⟨5, -1⟩, ⟨6, -1⟩, ⟨7, 1⟩]
def nX : LinRow := [⟨1, 1⟩, ⟨2, 1⟩, ⟨3, -2⟩, ⟨5, -1⟩, ⟨6, -1⟩, ⟨7, 2⟩]

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

def famV (s : Nat) (v : Nat → Int) : Int :=
  (s : Int) * evalRow nING v + evalRow nIBC v + (tri s : Int) * evalRow nX v

def liftRow (r : LinRow) : LinRow := r.map (fun t => ⟨t.idx ||| 16, t.coeff⟩)

def negRow (r : LinRow) : LinRow := r.map (fun t => ⟨t.idx, -t.coeff⟩)

theorem evalRow_liftRow (r : LinRow) (v : Nat → Int) :
    evalRow (liftRow r) v = evalRow r (fun i => v (i ||| 16)) := by
  induction r with
  | nil => rfl
  | cons t rest ih =>
    show t.coeff * v (t.idx ||| 16) + evalRow (liftRow rest) v = t.coeff * v (t.idx ||| 16) + evalRow rest _
    rw [ih]

theorem evalRow_negRow (r : LinRow) (v : Nat → Int) : evalRow (negRow r) v = -evalRow r v := by
  induction r with
  | nil => rfl
  | cons t rest ih =>
    show -t.coeff * v t.idx + evalRow (negRow rest) v = -(t.coeff * v t.idx + evalRow rest v)
    rw [ih, Int.neg_mul]
    omega

theorem evalRow_append (r1 r2 : LinRow) (v : Nat → Int) :
    evalRow (r1 ++ r2) v = evalRow r1 v + evalRow r2 v := by
  induction r1 with
  | nil => show evalRow r2 v = 0 + evalRow r2 v; omega
  | cons t rest ih =>
    show t.coeff * v t.idx + evalRow (rest ++ r2) v = (t.coeff * v t.idx + evalRow rest v) + evalRow r2 v
    rw [ih]
    omega

def q0Row : LinRow := nIBC ++ negRow (liftRow nIBC) ++ liftRow nING
def q1Row : LinRow := nING ++ negRow (liftRow nING) ++ liftRow nX
def q2Row : LinRow := negRow (liftRow nX) ++ nX

def cpRowList : List LinRow :=
  [[⟨17, 1⟩, ⟨5, -1⟩], [⟨5, 1⟩, ⟨17, -1⟩], [⟨18, 1⟩, ⟨6, -1⟩], [⟨6, 1⟩, ⟨18, -1⟩],
   [⟨16, 1⟩, ⟨4, -1⟩], [⟨4, 1⟩, ⟨16, -1⟩], [⟨19, 1⟩, ⟨7, -1⟩], [⟨7, 1⟩, ⟨19, -1⟩],
   [⟨19, 1⟩, ⟨15, 1⟩, ⟨31, -1⟩, ⟨3, -1⟩]]

def stepRows (elems : List (Nat × ElemRow)) (cw : List (Nat × Nat)) : List SlackedUbRow :=
  elems.map (fun p => ⟨(p.1 : Int), 2, p.2.row⟩) ++ cw.map (fun p => ⟨(p.1 : Int), 1, cpRowList.getD p.2 []⟩)

def q0Elems : List (Nat × ElemRow) := [(1, .submod 25 28), (1, .submod 18 24)]
def q0Copy : List (Nat × Nat) := [(1, 0), (1, 2), (1, 5), (1, 7)]
def q1Elems : List (Nat × ElemRow) :=
  [(1, .submod 15 30), (1, .submod 15 29), (1, .submod 7 19), (1, .submod 14 26), (1, .submod 9 17), (1, .submod 12 20)]
def q1Copy : List (Nat × Nat) := [(1, 0), (1, 2), (2, 7), (2, 8)]
def q2Elems : List (Nat × ElemRow) := [(1, .submod 5 17), (1, .submod 6 18), (2, .submod 15 23)]
def q2Copy : List (Nat × Nat) := [(2, 8)]

theorem q0_cert : verifySlackedFarkas q0Row (stepRows q0Elems q0Copy) [] = true := by decide
theorem q1_cert : verifySlackedFarkas q1Row (stepRows q1Elems q1Copy) [] = true := by decide
theorem q2_cert : verifySlackedFarkas q2Row (stepRows q2Elems q2Copy) [] = true := by decide

section

variable {α : Type} (L : Law α) (b c a d : α → Nat)

theorem cp_rows_hold (i : Nat) :
    LimNonpos (fun M => evalRow (cpRowList.getD i []) (entVec (condJoin L (keyAB b c)) (Xc b c a d) 5 M))
      (condJoin L (keyAB b c)).pts.length := by
  have hc := copy_rows_hold L b c a d
  match i with
  | 0 => exact hc.1
  | 1 =>
    apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M (condJoin L (keyAB b c)) (fun t => joint (Xc b c a d) 5 t 5) +
      (-1 * S M (condJoin L (keyAB b c)) (fun t => joint (Xc b c a d) 17 t 5) + 0) ≤ _
    rw [S_m17 L b c a d M, S_m5 L b c a d M]
    omega
  | 2 => exact hc.2.1
  | 3 =>
    apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M (condJoin L (keyAB b c)) (fun t => joint (Xc b c a d) 6 t 5) +
      (-1 * S M (condJoin L (keyAB b c)) (fun t => joint (Xc b c a d) 18 t 5) + 0) ≤ _
    rw [S_m18 L b c a d M, S_m6 L b c a d M]
    omega
  | 4 =>
    apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M (condJoin L (keyAB b c)) (fun t => joint (Xc b c a d) 16 t 5) +
      (-1 * S M (condJoin L (keyAB b c)) (fun t => joint (Xc b c a d) 4 t 5) + 0) ≤ _
    rw [S_m16 L b c a d M, S_m4 L b c a d M]
    omega
  | 5 => exact hc.2.2.1
  | 6 =>
    apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M (condJoin L (keyAB b c)) (fun t => joint (Xc b c a d) 19 t 5) +
      (-1 * S M (condJoin L (keyAB b c)) (fun t => joint (Xc b c a d) 7 t 5) + 0) ≤ _
    rw [S_m19 L b c a d M, S_m7 L b c a d M]
    omega
  | 7 => exact hc.2.2.2.1
  | 8 => exact hc.2.2.2.2
  | _ + 9 =>
    apply limNonpos_of_band _ 0
    intro M _
    show (0 : Int) ≤ _
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem step_compiler (target : LinRow) (elems : List (Nat × ElemRow)) (cw : List (Nat × Nat))
    (hcert : verifySlackedFarkas target (stepRows elems cw) [] = true) :
    LimNonpos (fun M => evalRow target (entVec (condJoin L (keyAB b c)) (Xc b c a d) 5 M))
      (condJoin L (keyAB b c)).pts.length :=
  farkas_limit_compiler target (stepRows elems cw) [] (fun M => entVec (condJoin L (keyAB b c)) (Xc b c a d) 5 M) _ hcert
    (fun r hr => by
      rcases List.mem_append.mp hr with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨p, _, rfl⟩
        exact limNonpos_of_band _ 2 _ (fun M hM => elem_band p.2 _ _ 5 M hM)
      · rcases List.mem_map.mp h2 with ⟨p, _, rfl⟩
        exact cp_rows_hold L b c a d p.2)
    (fun r hr => by cases hr)

end

theorem le_sumNat_of_mem {β : Type} (xs : List β) (f : β → Nat) (x : β) (hx : x ∈ xs) :
    f x ≤ sumNat (xs.map f) := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    rw [List.map_cons, sumNat_cons]
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; omega
    · have := ih e; omega

theorem mul_le_mul_r_cf (m n : Nat) (h : m ≤ n) : ∀ k, m * k ≤ n * k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have := mul_le_mul_r_cf m n h k
    show m * k + m ≤ n * k + n
    omega

theorem succ_mul_cf (x : Nat) : ∀ K, (x + 1) * K = x * K + K
  | 0 => rfl
  | K + 1 => by
    have := succ_mul_cf x K
    show (x + 1) * K + (x + 1) = x * K + x + (K + 1)
    omega

theorem enc_inj (x y r r' K : Nat) (hr : r < K) (hr' : r' < K) (h : x * K + r = y * K + r') :
    x = y ∧ r = r' := by
  rcases Nat.lt_or_ge x y with hxy | hxy
  · have h1 : (x + 1) * K ≤ y * K := mul_le_mul_r_cf (x + 1) y hxy K
    have h2 : (x + 1) * K = x * K + K := succ_mul_cf x K
    exact absurd h (by omega)
  · rcases Nat.lt_or_ge y x with hyx | hyx
    · have h1 : (y + 1) * K ≤ x * K := mul_le_mul_r_cf (y + 1) x hyx K
      have h2 : (y + 1) * K = y * K + K := succ_mul_cf y K
      exact absurd h (by omega)
    · have e : x = y := by omega
      subst e
      exact ⟨rfl, by omega⟩

def pk {α : Type} (K : Nat) (f a : α → Nat) (t : α × α) : Nat := f t.1 * K + a t.2

theorem mask_ne_zero_bit : ∀ m, m < 16 → m ≠ 0 →
    m.testBit 0 = true ∨ m.testBit 1 = true ∨ m.testBit 2 = true ∨ m.testBit 3 = true := by decide

theorem bit_or16_low : ∀ m, m < 16 → ∀ j, j < 4 → (m ||| 16).testBit j = m.testBit j := by decide

theorem bit_or16_four : ∀ m, m < 16 → (m ||| 16).testBit 4 = true := by decide

theorem yv_shape {α : Type} (K : Nat) (b c a d : α → Nat) (i : Nat) (hi : i < 4) :
    ∃ f : α → Nat, (∀ t, Yv (pk K b a) (pk K c a) (pk K a a) (pk K d a) i t = f t.1 * K + a t.2) ∧
      (∀ t, Xc b c a d i t = f t.1) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact ⟨b, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨c, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨a, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨d, fun _ => rfl, fun _ => rfl⟩

theorem joint_lift_iff {α : Type} (K : Nat) (b c a d : α → Nat) (m : Nat) (hm : m < 16) (hm0 : m ≠ 0)
    (t t' : α × α) (ht : a t.2 < K) (ht' : a t'.2 < K) :
    joint (Yv (pk K b a) (pk K c a) (pk K a a) (pk K d a)) m t 4 =
        joint (Yv (pk K b a) (pk K c a) (pk K a a) (pk K d a)) m t' 4 ↔
      joint (Xc b c a d) (m ||| 16) t 5 = joint (Xc b c a d) (m ||| 16) t' 5 := by
  rw [joint_eq_iff, joint_eq_iff]
  constructor
  · intro H
    have hR : a t.2 = a t'.2 := by
      have hw : ∃ i, i < 4 ∧ m.testBit i = true := by
        rcases mask_ne_zero_bit m hm hm0 with h | h | h | h
        · exact ⟨0, by omega, h⟩
        · exact ⟨1, by omega, h⟩
        · exact ⟨2, by omega, h⟩
        · exact ⟨3, by omega, h⟩
      obtain ⟨i, hi, hb⟩ := hw
      obtain ⟨f, hf1, _⟩ := yv_shape K b c a d i hi
      have e := H i hi hb
      rw [hf1, hf1] at e
      exact (enc_inj _ _ _ _ K ht ht' e).2
    intro j hj hb
    rcases (by omega : j < 4 ∨ j = 4) with hj4 | hj4
    · rw [bit_or16_low m hm j hj4] at hb
      obtain ⟨f, hf1, hf2⟩ := yv_shape K b c a d j hj4
      have e := H j hj4 hb
      rw [hf1, hf1] at e
      rw [hf2, hf2]
      exact (enc_inj _ _ _ _ K ht ht' e).1
    · subst hj4
      exact hR
  · intro G
    have hR : a t.2 = a t'.2 := G 4 (by omega) (bit_or16_four m hm)
    intro i hi hb
    obtain ⟨f, hf1, hf2⟩ := yv_shape K b c a d i hi
    have e := G i (by omega) (by rw [bit_or16_low m hm i hi]; exact hb)
    rw [hf2, hf2] at e
    rw [hf1, hf1, e, hR]

def bnd {α : Type} (L : Law α) (b c a : α → Nat) : Nat :=
  sumNat ((condJoin L (keyAB b c)).pts.map (fun t => a t.2)) + 1

theorem entVec_lift {α : Type} (L : Law α) (b c a d : α → Nat) (M m : Nat) (hm : m < 16) (hm0 : m ≠ 0) :
    entVec (condJoin L (keyAB b c)) (Yv (pk (bnd L b c a) b a) (pk (bnd L b c a) c a) (pk (bnd L b c a) a a)
        (pk (bnd L b c a) d a)) 4 M m =
      entVec (condJoin L (keyAB b c)) (Xc b c a d) 5 M (m ||| 16) := by
  show S M _ (fun t => joint _ m t 4) = S M _ (fun t => joint _ (m ||| 16) t 5)
  apply S_eq_of_iff
  intro t t' ht ht'
  have hb : ∀ u, u ∈ (condJoin L (keyAB b c)).pts → a u.2 < bnd L b c a := by
    intro u hu
    have := le_sumNat_of_mem _ (fun t => a t.2) u hu
    show a u.2 < sumNat _ + 1
    omega
  exact joint_lift_iff _ b c a d m hm hm0 t' t (hb t' ht') (hb t ht)

theorem rows_low : (∀ t, t ∈ nING → t.idx < 16 ∧ t.idx ≠ 0) ∧ (∀ t, t ∈ nIBC → t.idx < 16 ∧ t.idx ≠ 0) ∧
    (∀ t, t ∈ nX → t.idx < 16 ∧ t.idx ≠ 0) := by decide

theorem famV_congr (s : Nat) (v w : Nat → Int) (h : ∀ i, i < 16 → i ≠ 0 → v i = w i) : famV s v = famV s w := by
  unfold famV
  rw [evalRow_congr nING v w (fun t ht => h t.idx (rows_low.1 t ht).1 (rows_low.1 t ht).2),
    evalRow_congr nIBC v w (fun t ht => h t.idx (rows_low.2.1 t ht).1 (rows_low.2.1 t ht).2),
    evalRow_congr nX v w (fun t ht => h t.idx (rows_low.2.2 t ht).1 (rows_low.2.2 t ht).2)]

theorem famV_smul (s : Nat) (D : Int) (v : Nat → Int) : famV s (fun i => D * v i) = D * famV s v := by
  unfold famV
  rw [evalRow_smul, evalRow_smul, evalRow_smul, Int.mul_add, Int.mul_add, Int.mul_left_comm D (s : Int),
    Int.mul_left_comm D (tri s : Int)]

theorem famV_step (s : Nat) (v : Nat → Int) :
    famV (s + 1) v = famV s (fun i => v (i ||| 16)) + evalRow q0Row v + ((s + 1 : Nat) : Int) * evalRow q1Row v +
      (tri (s + 1) : Int) * evalRow q2Row v := by
  unfold famV q0Row q1Row q2Row
  simp only [evalRow_append, evalRow_negRow, evalRow_liftRow]
  generalize evalRow nING v = x1
  generalize evalRow nIBC v = x2
  generalize evalRow nX v = x3
  generalize evalRow nING (fun i => v (i ||| 16)) = y1
  generalize evalRow nIBC (fun i => v (i ||| 16)) = y2
  generalize evalRow nX (fun i => v (i ||| 16)) = y3
  have e : (tri (s + 1) : Int) = (tri s : Int) + (s : Int) + 1 := by
    show ((tri s + (s + 1) : Nat) : Int) = _
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_one, Int.add_assoc]
  have e2 : ((s + 1 : Nat) : Int) = (s : Int) + 1 := by rw [Int.natCast_add, Int.natCast_one]
  rw [e, e2]
  generalize (s : Int) = S
  generalize (tri s : Int) = T
  simp only [Int.add_mul, Int.mul_add, Int.mul_neg, Int.one_mul]
  omega

theorem transfer_lim {α : Type} (L : Law α) (b c : α → Nat) (F G : Nat → Int)
    (hFG : ∀ M, 0 < M → F M = (prodNat L.pts (fun x => countEq L.pts (keyAB b c) (keyAB b c x)) : Int) * G M)
    (hF : LimNonpos F (condJoin L (keyAB b c)).pts.length) : LimNonpos G L.pts.length := by
  generalize hDdef : prodNat L.pts (fun x => countEq L.pts (keyAB b c) (keyAB b c x)) = Dk at hFG
  have hlen : (condJoin L (keyAB b c)).pts.length = L.pts.length * Dk := by
    rw [← hDdef]; exact condJoin_length L (keyAB b c)
  have hD : 0 < Dk := by
    rw [← hDdef]; exact prodNat_pos L.pts _ (fun x hx => countEq_pos_of_mem hx)
  intro K hK
  obtain ⟨M0, hM0⟩ := hF K hK
  refine ⟨M0 + 1, fun M hM => ?_⟩
  have hMpos : 0 < M := by omega
  have h : (K : Int) * F M ≤ (M : Int) * ((condJoin L (keyAB b c)).pts.length : Int) := hM0 M (by omega)
  rw [hFG M hMpos, hlen] at h
  generalize G M = tv at h ⊢
  have hDi : (0 : Int) < (Dk : Int) := Int.ofNat_lt.mpr hD
  have e1 : (K : Int) * ((Dk : Int) * tv) = (K : Int) * tv * (Dk : Int) := by
    rw [Int.mul_left_comm, Int.mul_comm]
  have e2 : (M : Int) * ((L.pts.length * Dk : Nat) : Int) = (M : Int) * (L.pts.length : Int) * (Dk : Int) := by
    rw [Int.natCast_mul, Int.mul_assoc]
  rw [e1, e2] at h
  exact Int.le_of_mul_le_mul_right h hDi

theorem famV_zero_band {α : Type} (L : Law α) (X : Nat → α → Nat) (M : Nat) (hM : 0 < M) :
    famV 0 (entVec L X 4 M) ≤ ((2 : Nat) : Int) * (L.pts.length : Int) := by
  have hb := elem_band (.submod 5 6) L X 4 M hM
  have e : famV 0 (entVec L X 4 M) = evalRow (ElemRow.submod 5 6).row (entVec L X 4 M) := by
    unfold famV
    show ((0 : Nat) : Int) * _ + _ + ((0 : Nat) : Int) * _ = _
    rw [Int.natCast_zero, Int.zero_mul, Int.zero_mul, Int.zero_add, Int.add_zero]
    show 1 * entVec L X 4 M 4 + (-1 * entVec L X 4 M 5 + (-1 * entVec L X 4 M 6 + (1 * entVec L X 4 M 7 + 0))) =
      1 * entVec L X 4 M 7 + (1 * entVec L X 4 M 4 + (-1 * entVec L X 4 M 5 + (-1 * entVec L X 4 M 6 + 0)))
    omega
  rw [e]
  exact hb

theorem matus_family (s : Nat) : ∀ {α : Type} (L : Law α) (b c a d : α → Nat),
    LimNonpos (fun M => famV s (entVec L (Yv b c a d) 4 M)) L.pts.length := by
  induction s with
  | zero =>
    intro α L b c a d
    exact limNonpos_of_band _ 2 _ (fun M hM => famV_zero_band L _ M hM)
  | succ s ih =>
    intro α L b c a d
    have hIH := ih (condJoin L (keyAB b c)) (pk (bnd L b c a) b a) (pk (bnd L b c a) c a)
      (pk (bnd L b c a) a a) (pk (bnd L b c a) d a)
    have hIH' : LimNonpos (fun M => famV s (fun i => entVec (condJoin L (keyAB b c)) (Xc b c a d) 5 M (i ||| 16)))
        (condJoin L (keyAB b c)).pts.length := by
      exact limNonpos_mono _ _ _
        (fun M => Int.le_of_eq (famV_congr s _ _ (fun i hi hi0 => entVec_lift L b c a d M i hi hi0)).symm) hIH
    have h0 := step_compiler L b c a d q0Row q0Elems q0Copy q0_cert
    have h1 := limNonpos_smul (s + 1) _ _ (step_compiler L b c a d q1Row q1Elems q1Copy q1_cert)
    have h2 := limNonpos_smul (tri (s + 1)) _ _ (step_compiler L b c a d q2Row q2Elems q2Copy q2_cert)
    have hJ : LimNonpos (fun M => famV (s + 1) (entVec (condJoin L (keyAB b c)) (Xc b c a d) 5 M))
        (condJoin L (keyAB b c)).pts.length := by
      apply limNonpos_mono _ _ _ (fun M => Int.le_of_eq (famV_step s _))
      exact limNonpos_add _ _ _ (limNonpos_add _ _ _ (limNonpos_add _ _ _ hIH' h0) h1) h2
    apply transfer_lim L b c _ _ _ hJ
    intro M hM
    rw [← famV_smul]
    apply famV_congr
    intro i hi _
    exact entVec_transfer L b c a d M i (Nat.testBit_lt_two_pow (by omega)) hM

theorem matus_family_named (s : Nat) {α : Type} (L : Law α) (A B C D : α → Nat) :
    LimNonpos (fun M => famV s (entVec L (Yv B C A D) 4 M)) L.pts.length :=
  matus_family s L B C A D

end MatusFamilyW11
