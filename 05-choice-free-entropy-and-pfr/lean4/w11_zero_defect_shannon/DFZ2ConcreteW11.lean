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
import DFZTwoCopyW11

namespace DFZ2ConcreteW11

open EntropyW10 FarkasTransferW10 H21ConcreteW10 LimitOrderW11 FarkasLimitW11 ShannonCompilerW11
open ZhangYeungW11 CopyLemmaW11 ZhangYeungConcreteW11 CopyCompilerW11 DFZTwoCopyW11

def key2 {α : Type} (B C : α → Nat) (t : α × α) : Nat × Nat × Nat := (B t.1, C t.1, C t.2)

def X6 {α : Type} (A B C D : α → Nat) (i : Nat) (u : (α × α) × (α × α)) : Nat :=
  match i with
  | 0 => A u.1.1
  | 1 => B u.1.1
  | 2 => C u.1.1
  | 3 => D u.1.1
  | 4 => C u.1.2
  | 5 => A u.2.1
  | _ => 0

theorem joint6_iff {β : Type} (X : Nat → β → Nat) (m : Nat) (a b : β) :
    joint X m a 6 = joint X m b 6 ↔
      ((m.testBit 0 = true → X 0 a = X 0 b) ∧ (m.testBit 1 = true → X 1 a = X 1 b) ∧
       (m.testBit 2 = true → X 2 a = X 2 b) ∧ (m.testBit 3 = true → X 3 a = X 3 b) ∧
       (m.testBit 4 = true → X 4 a = X 4 b) ∧ (m.testBit 5 = true → X 5 a = X 5 b)) := by
  rw [joint_eq_iff]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide)⟩
  · intro h i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2

theorem key2_mem {α : Type} (L : Law α) (A B C D : α → Nat) {u : (α × α) × (α × α)}
    (hu : u ∈ (condJoin (condJoin L (keyAB A B)) (key2 B C)).pts) :
    B u.1.1 = B u.2.1 ∧ C u.1.1 = C u.2.1 ∧ C u.1.2 = C u.2.2 := by
  have h := condJoin_key (condJoin L (keyAB A B)) (key2 B C) hu
  exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩

theorem limNonpos_scale (h : Nat → Int) (W D : Nat) (hD : 0 < D) (hL : LimNonpos h W) :
    LimNonpos (fun M => (D : Int) * h M) (W * D) := by
  intro K hK
  obtain ⟨M0, hM0⟩ := hL K hK
  refine ⟨M0, fun M hM => ?_⟩
  have h1 := hM0 M hM
  have hDi : (0 : Int) ≤ (D : Int) := Int.natCast_nonneg D
  have h2 := Int.mul_le_mul_of_nonneg_left h1 hDi
  show (K : Int) * ((D : Int) * h M) ≤ (M : Int) * ((W * D : Nat) : Int)
  rw [Int.natCast_mul]
  have e1 : (K : Int) * ((D : Int) * h M) = (D : Int) * ((K : Int) * h M) := Int.mul_left_comm _ _ _
  have e2 : (M : Int) * ((W : Int) * (D : Int)) = (D : Int) * ((M : Int) * (W : Int)) := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  rw [e1, e2]
  exact h2

section

variable {α : Type} (L : Law α) (A B C D : α → Nat) (M : Nat)

local notation "J1" => condJoin L (keyAB A B)
local notation "J2" => condJoin (condJoin L (keyAB A B)) (key2 B C)
local notation "X" => X6 A B C D

theorem lift_lt32 (m : Nat) (hm : m.testBit 5 = false) (hM : 0 < M) :
    S M J2 (fun u => joint X m u 6) =
      (prodNat (J1).pts (fun x => countEq (J1).pts (key2 B C) (key2 B C x)) : Int) *
        S M J1 (fun t => joint (Xc A B C D) m t 5) := by
  have e : ∀ u : (α × α) × (α × α), joint X m u 6 = 0 :: joint (Xc A B C D) m u.1 5 := by
    intro u
    show cond (m.testBit 5) (X 5 u) 0 :: joint X m u 5 = _
    rw [hm]
    rfl
  have h1 : S M J2 (fun u => joint X m u 6) = S M J2 (fun u => (fun t => joint (Xc A B C D) m t 5) u.1) :=
    S_eq_of_iff M _ _ _ (fun a b _ _ => by
      rw [e a, e b]
      constructor
      · intro h; exact (List.cons.inj h).2
      · intro h; exact congrArg (List.cons 0) h)
  rw [h1]
  exact S_condJoin_fst M J1 (key2 B C) (fun t => joint (Xc A B C D) m t 5) hM

theorem r2_swap_eq (m m' : Nat)
    (hiff : ∀ a b : (α × α) × (α × α), a ∈ (J2).pts → b ∈ (J2).pts →
      (joint X m b 6 = joint X m a 6 ↔ joint X m' (b.2, b.1) 6 = joint X m' (a.2, a.1) 6)) :
    S M J2 (fun u => joint X m u 6) = S M J2 (fun u => joint X m' u 6) := by
  have h1 : S M J2 (fun u => joint X m u 6) = S M J2 (fun u => joint X m' (u.2, u.1) 6) :=
    S_eq_of_iff M _ _ _ hiff
  rw [h1]
  exact S_condJoin_swap M J1 (key2 B C) (fun u => joint X m' u 6)

end

theorem limNonpos_mono_pos (h h' : Nat → Int) (W : Nat) (hle : ∀ M, 0 < M → h M ≤ h' M)
    (hL : LimNonpos h' W) : LimNonpos h W := by
  intro K hK
  obtain ⟨M0, hM0⟩ := hL K hK
  refine ⟨M0 + 1, fun M hM => ?_⟩
  have h1 := Int.mul_le_mul_of_nonneg_left (hle M (by omega)) (Int.natCast_nonneg K)
  have h2 := hM0 M (by omega)
  omega

section

variable {α : Type} (L : Law α) (A B C D : α → Nat)

local notation "J1" => condJoin L (keyAB A B)
local notation "J2" => condJoin (condJoin L (keyAB A B)) (key2 B C)
local notation "X" => X6 A B C D

theorem r1_row (r r' : LinRow)
    (hidx : ∀ M, 0 < M → evalRow r (entVec J2 X 6 M) =
      (prodNat (J1).pts (fun x => countEq (J1).pts (key2 B C) (key2 B C x)) : Int) *
        evalRow r' (entVec J1 (Xc A B C D) 5 M))
    (h1 : LimNonpos (fun M => evalRow r' (entVec J1 (Xc A B C D) 5 M)) (J1).pts.length) :
    LimNonpos (fun M => evalRow r (entVec J2 X 6 M)) (J2).pts.length := by
  have hD : 0 < prodNat (J1).pts (fun x => countEq (J1).pts (key2 B C) (key2 B C x)) :=
    prodNat_pos _ _ (fun x hx => countEq_pos_of_mem hx)
  have hW : (J2).pts.length = (J1).pts.length *
      prodNat (J1).pts (fun x => countEq (J1).pts (key2 B C) (key2 B C x)) := condJoin_length J1 (key2 B C)
  rw [hW]
  exact limNonpos_mono_pos _ _ _ (fun M hM => by rw [hidx M hM]; exact Int.le_refl _)
    (limNonpos_scale _ _ _ hD h1)

theorem lift_row (r : LinRow) (hr : ∀ t, t ∈ r → t.idx.testBit 5 = false) (M : Nat) (hM : 0 < M) :
    evalRow r (entVec J2 X 6 M) =
      (prodNat (J1).pts (fun x => countEq (J1).pts (key2 B C) (key2 B C x)) : Int) *
        evalRow r (entVec J1 (Xc A B C D) 5 M) := by
  rw [← evalRow_smul]
  apply evalRow_congr
  intro t ht
  exact lift_lt32 L A B C D M t.idx (hr t ht) hM

theorem r1_facts :
    LimNonpos (fun M => evalRow dfz2CopyRow0 (entVec J2 X 6 M)) (J2).pts.length ∧
    LimNonpos (fun M => evalRow dfz2CopyRow1 (entVec J2 X 6 M)) (J2).pts.length ∧
    LimNonpos (fun M => evalRow dfz2CopyRow2 (entVec J2 X 6 M)) (J2).pts.length ∧
    LimNonpos (fun M => evalRow dfz2CopyRow3 (entVec J2 X 6 M)) (J2).pts.length ∧
    LimNonpos (fun M => evalRow dfz2CopyRow4 (entVec J2 X 6 M)) (J2).pts.length := by
  have hc := copy_rows_hold L A B C D
  have mk : ∀ (r r' : LinRow), (∀ t, t ∈ r → t.idx.testBit 5 = false) →
      (∀ M, evalRow r (entVec J1 (Xc A B C D) 5 M) ≤ evalRow r' (entVec J1 (Xc A B C D) 5 M)) →
      LimNonpos (fun M => evalRow r' (entVec J1 (Xc A B C D) 5 M)) (J1).pts.length →
      LimNonpos (fun M => evalRow r (entVec J2 X 6 M)) (J2).pts.length := by
    intro r r' hr hle h1
    exact r1_row L A B C D r r (fun M hM => lift_row L A B C D r hr M hM)
      (limNonpos_mono _ _ _ hle h1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mk dfz2CopyRow0 copyRowNil (by decide)
      (fun M => by show 1 * _ + (-1 * _ + 0) ≤ 1 * _ + (-1 * _ + 0); exact Int.le_refl _) hc.2.2.1
  · exact mk dfz2CopyRow1 copyRowA (by decide)
      (fun M => by show -1 * _ + (1 * _ + 0) ≤ 1 * _ + (-1 * _ + 0); omega) hc.1
  · exact mk dfz2CopyRow2 copyRowB (by decide)
      (fun M => by show -1 * _ + (1 * _ + 0) ≤ 1 * _ + (-1 * _ + 0); omega) hc.2.1
  · exact mk dfz2CopyRow3 copyRowAB (by decide)
      (fun M => by show 1 * _ + (-1 * _ + 0) ≤ 1 * _ + (-1 * _ + 0); exact Int.le_refl _) hc.2.2.2.1
  · exact mk dfz2CopyRow4 ciRow (by decide)
      (fun M => by
        show -1 * _ + (1 * _ + (1 * _ + (-1 * _ + 0))) ≤ 1 * _ + (1 * _ + (-1 * _ + (-1 * _ + 0)))
        omega) hc.2.2.2.2

theorem S_m32 (M : Nat) : S M J2 (fun u => joint X 32 u 6) = S M J2 (fun u => joint X 1 u 6) :=
  r2_swap_eq L A B C D M 32 1 (fun a b ha hb => by
    have ka := key2_mem L A B C D ha
    have kb := key2_mem L A B C D hb
    rw [joint6_iff, joint6_iff]
    simp (config := {decide := true}) [X6, ka.1, kb.1, ka.2.1, kb.2.1, ka.2.2, kb.2.2]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem S_m34 (M : Nat) : S M J2 (fun u => joint X 34 u 6) = S M J2 (fun u => joint X 3 u 6) :=
  r2_swap_eq L A B C D M 34 3 (fun a b ha hb => by
    have ka := key2_mem L A B C D ha
    have kb := key2_mem L A B C D hb
    rw [joint6_iff, joint6_iff]
    simp (config := {decide := true}) [X6, ka.1, kb.1, ka.2.1, kb.2.1, ka.2.2, kb.2.2]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem S_m36 (M : Nat) : S M J2 (fun u => joint X 36 u 6) = S M J2 (fun u => joint X 5 u 6) :=
  r2_swap_eq L A B C D M 36 5 (fun a b ha hb => by
    have ka := key2_mem L A B C D ha
    have kb := key2_mem L A B C D hb
    rw [joint6_iff, joint6_iff]
    simp (config := {decide := true}) [X6, ka.1, kb.1, ka.2.1, kb.2.1, ka.2.2, kb.2.2]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem S_m48 (M : Nat) : S M J2 (fun u => joint X 48 u 6) = S M J2 (fun u => joint X 17 u 6) :=
  r2_swap_eq L A B C D M 48 17 (fun a b ha hb => by
    have ka := key2_mem L A B C D ha
    have kb := key2_mem L A B C D hb
    rw [joint6_iff, joint6_iff]
    simp (config := {decide := true}) [X6, ka.1, kb.1, ka.2.1, kb.2.1, ka.2.2, kb.2.2]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem S_m50 (M : Nat) : S M J2 (fun u => joint X 50 u 6) = S M J2 (fun u => joint X 19 u 6) :=
  r2_swap_eq L A B C D M 50 19 (fun a b ha hb => by
    have ka := key2_mem L A B C D ha
    have kb := key2_mem L A B C D hb
    rw [joint6_iff, joint6_iff]
    simp (config := {decide := true}) [X6, ka.1, kb.1, ka.2.1, kb.2.1, ka.2.2, kb.2.2]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem S_m54 (M : Nat) : S M J2 (fun u => joint X 54 u 6) = S M J2 (fun u => joint X 23 u 6) :=
  r2_swap_eq L A B C D M 54 23 (fun a b ha hb => by
    have ka := key2_mem L A B C D ha
    have kb := key2_mem L A B C D hb
    rw [joint6_iff, joint6_iff]
    simp (config := {decide := true}) [X6, ka.1, kb.1, ka.2.1, kb.2.1, ka.2.2, kb.2.2]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem S_m54b (M : Nat) : S M J2 (fun u => joint X 54 u 6) =
    S M J2 (fun u => (A u.2.1, key2 B C u.1)) :=
  S_eq_of_iff M _ _ _ (fun a b _ _ => by
    rw [joint6_iff]
    simp (config := {decide := true}) [X6, key2]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem S_m31b (M : Nat) : S M J2 (fun u => joint X 31 u 6) =
    S M J2 (fun u => ((A u.1.1, D u.1.1), key2 B C u.1)) :=
  S_eq_of_iff M _ _ _ (fun a b _ _ => by
    rw [joint6_iff]
    simp (config := {decide := true}) [X6, key2]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem S_m63b (M : Nat) : S M J2 (fun u => joint X 63 u 6) =
    S M J2 (fun u => (((A u.1.1, D u.1.1), key2 B C u.1), A u.2.1)) :=
  S_eq_of_iff M _ _ _ (fun a b _ _ => by
    rw [joint6_iff]
    simp (config := {decide := true}) [X6, key2]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem S_m22b (M : Nat) : S M J2 (fun u => joint X 22 u 6) = S M J2 (fun u => key2 B C u.1) :=
  S_eq_of_iff M _ _ _ (fun a b _ _ => by
    rw [joint6_iff]
    simp (config := {decide := true}) [X6, key2]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem r2_facts :
    LimNonpos (fun M => evalRow dfz2CopyRow5 (entVec J2 X 6 M)) (J2).pts.length ∧
    LimNonpos (fun M => evalRow dfz2CopyRow6 (entVec J2 X 6 M)) (J2).pts.length ∧
    LimNonpos (fun M => evalRow dfz2CopyRow7 (entVec J2 X 6 M)) (J2).pts.length ∧
    LimNonpos (fun M => evalRow dfz2CopyRow8 (entVec J2 X 6 M)) (J2).pts.length ∧
    LimNonpos (fun M => evalRow dfz2CopyRow9 (entVec J2 X 6 M)) (J2).pts.length ∧
    LimNonpos (fun M => evalRow dfz2CopyRow10 (entVec J2 X 6 M)) (J2).pts.length ∧
    LimNonpos (fun M => evalRow dfz2CopyRow11 (entVec J2 X 6 M)) (J2).pts.length := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M J2 (fun a => joint X 1 a 6) + (-1 * S M J2 (fun a => joint X 32 a 6) + 0) ≤ _
    rw [S_m32 L A B C D M]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show -1 * S M J2 (fun a => joint X 3 a 6) + (1 * S M J2 (fun a => joint X 34 a 6) + 0) ≤ _
    rw [S_m34 L A B C D M]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show -1 * S M J2 (fun a => joint X 5 a 6) + (1 * S M J2 (fun a => joint X 36 a 6) + 0) ≤ _
    rw [S_m36 L A B C D M]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show -1 * S M J2 (fun a => joint X 17 a 6) + (1 * S M J2 (fun a => joint X 48 a 6) + 0) ≤ _
    rw [S_m48 L A B C D M]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show -1 * S M J2 (fun a => joint X 19 a 6) + (1 * S M J2 (fun a => joint X 50 a 6) + 0) ≤ _
    rw [S_m50 L A B C D M]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M J2 (fun a => joint X 23 a 6) + (-1 * S M J2 (fun a => joint X 54 a 6) + 0) ≤ _
    rw [S_m54 L A B C D M]
    omega
  · apply limNonpos_of_band _ 1
    intro M hM
    show -1 * S M J2 (fun a => joint X 22 a 6) + (1 * S M J2 (fun a => joint X 31 a 6) +
      (1 * S M J2 (fun a => joint X 54 a 6) + (-1 * S M J2 (fun a => joint X 63 a 6) + 0))) ≤ _
    rw [S_m22b L A B C D M, S_m31b L A B C D M, S_m54b L A B C D M, S_m63b L A B C D M]
    have h := ci_band M J1 (key2 B C) (fun t => (A t.1, D t.1)) (fun t => A t.1) hM
    rw [Int.natCast_one, Int.one_mul]
    omega

end

theorem dfz2_zero_defect {α : Type} (L : Law α) (A B C D : α → Nat) :
    LimNonpos (fun M => evalRow dfz2Target (entVec L (Yv A B C D) 4 M)) L.pts.length := by
  have h1 := r1_facts L A B C D
  have h2 := r2_facts L A B C D
  have hJ := dfz2_zero_defect_of_two_copies (condJoin (condJoin L (keyAB A B)) (key2 B C)) (X6 A B C D)
    (fun r hr => by
      simp only [dfz2CopyRows, List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2.1
      · exact h1.2.2.2.2
      · exact h2.1
      · exact h2.2.1
      · exact h2.2.2.1
      · exact h2.2.2.2.1
      · exact h2.2.2.2.2.1
      · exact h2.2.2.2.2.2.1
      · exact h2.2.2.2.2.2.2)
  generalize hD1def : prodNat L.pts (fun x => countEq L.pts (keyAB A B) (keyAB A B x)) = D1
  generalize hD2def : prodNat (condJoin L (keyAB A B)).pts
    (fun x => countEq (condJoin L (keyAB A B)).pts (key2 B C) (key2 B C x)) = D2
  have hlen1 : (condJoin L (keyAB A B)).pts.length = L.pts.length * D1 := by
    rw [← hD1def]; exact condJoin_length L (keyAB A B)
  have hlen2 : (condJoin (condJoin L (keyAB A B)) (key2 B C)).pts.length =
      (condJoin L (keyAB A B)).pts.length * D2 := by
    rw [← hD2def]; exact condJoin_length (condJoin L (keyAB A B)) (key2 B C)
  have hD1 : 0 < D1 := by rw [← hD1def]; exact prodNat_pos _ _ (fun x hx => countEq_pos_of_mem hx)
  have hD2 : 0 < D2 := by rw [← hD2def]; exact prodNat_pos _ _ (fun x hx => countEq_pos_of_mem hx)
  intro K hK
  obtain ⟨M0, hM0⟩ := hJ K hK
  refine ⟨M0 + 1, fun M hM => ?_⟩
  have hMpos : 0 < M := by omega
  have h : (K : Int) * evalRow dfz2Target (entVec (condJoin (condJoin L (keyAB A B)) (key2 B C)) (X6 A B C D) 6 M) ≤
      (M : Int) * ((condJoin (condJoin L (keyAB A B)) (key2 B C)).pts.length : Int) := hM0 M (by omega)
  have hrow : evalRow dfz2Target (entVec (condJoin (condJoin L (keyAB A B)) (key2 B C)) (X6 A B C D) 6 M) =
      evalRow dfz2Target (fun i => ((D2 * D1 : Nat) : Int) * entVec L (Yv A B C D) 4 M i) := by
    apply evalRow_congr
    intro t ht
    simp only [dfz2Target, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (show S M _ _ = _ * S M L _
       rw [lift_lt32 L A B C D M _ (by decide) hMpos, hD2def,
         entVec_transfer L A B C D M _ (by decide) hMpos, hD1def, Int.natCast_mul, Int.mul_assoc])
  rw [hrow, evalRow_smul, hlen2, hlen1] at h
  show (K : Int) * evalRow dfz2Target (entVec L (Yv A B C D) 4 M) ≤ (M : Int) * (L.pts.length : Int)
  generalize evalRow dfz2Target (entVec L (Yv A B C D) 4 M) = tv at h ⊢
  have hDi : (0 : Int) < ((D2 * D1 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.mul_pos hD2 hD1)
  have e1 : (K : Int) * (((D2 * D1 : Nat) : Int) * tv) = (K : Int) * tv * ((D2 * D1 : Nat) : Int) := by
    rw [Int.mul_left_comm, Int.mul_comm]
  have e2 : (M : Int) * ((L.pts.length * D1 * D2 : Nat) : Int) =
      (M : Int) * (L.pts.length : Int) * ((D2 * D1 : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2] at h
  exact Int.le_of_mul_le_mul_right h hDi

end DFZ2ConcreteW11
