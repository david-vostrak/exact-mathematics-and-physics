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

namespace ZhangYeungConcreteW11

open EntropyW10 FarkasTransferW10 H21ConcreteW10 LimitOrderW11 FarkasLimitW11 ShannonCompilerW11
open ZhangYeungW11 CopyLemmaW11

def keyAB {α : Type} (A B : α → Nat) (a : α) : Nat × Nat := (A a, B a)

def Yv {α : Type} (A B C D : α → Nat) (i : Nat) (a : α) : Nat :=
  match i with
  | 0 => A a
  | 1 => B a
  | 2 => C a
  | 3 => D a
  | _ => 0

def Xc {α : Type} (A B C D : α → Nat) (i : Nat) (t : α × α) : Nat :=
  match i with
  | 0 => A t.1
  | 1 => B t.1
  | 2 => C t.1
  | 3 => D t.1
  | 4 => C t.2
  | _ => 0

theorem joint5_iff {β : Type} (X : Nat → β → Nat) (m : Nat) (a b : β) :
    joint X m a 5 = joint X m b 5 ↔
      ((m.testBit 0 = true → X 0 a = X 0 b) ∧ (m.testBit 1 = true → X 1 a = X 1 b) ∧
       (m.testBit 2 = true → X 2 a = X 2 b) ∧ (m.testBit 3 = true → X 3 a = X 3 b) ∧
       (m.testBit 4 = true → X 4 a = X 4 b)) := by
  rw [joint_eq_iff]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
  · intro h i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2

theorem key_mem {α : Type} (L : Law α) (A B : α → Nat) {t : α × α}
    (ht : t ∈ (condJoin L (keyAB A B)).pts) : A t.1 = A t.2 ∧ B t.1 = B t.2 := by
  have h := condJoin_key L (keyAB A B) ht
  exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

section

variable {α : Type} (L : Law α) (A B C D : α → Nat) (M : Nat)

local notation "J" => condJoin L (keyAB A B)
local notation "X" => Xc A B C D

theorem S_m4 : S M J (fun t => joint X 4 t 5) = S M J (fun t => C t.1) :=
  S_eq_of_iff M J _ _ (fun a b _ _ => by
    rw [joint5_iff]
    simp (config := {decide := true}) [Xc])

theorem S_m16 : S M J (fun t => joint X 16 t 5) = S M J (fun t => C t.1) := by
  have h1 : S M J (fun t => joint X 16 t 5) = S M J (fun t => C t.2) :=
    S_eq_of_iff M J _ _ (fun a b _ _ => by
      rw [joint5_iff]
      simp (config := {decide := true}) [Xc])
  rw [h1]
  exact S_condJoin_swap M L (keyAB A B) (fun q => C q.1)

theorem S_m5 : S M J (fun t => joint X 5 t 5) = S M J (fun t => (A t.1, C t.1)) :=
  S_eq_of_iff M J _ _ (fun a b _ _ => by
    rw [joint5_iff]
    simp (config := {decide := true}) [Xc])

theorem S_m17 : S M J (fun t => joint X 17 t 5) = S M J (fun t => (A t.1, C t.1)) := by
  have h1 : S M J (fun t => joint X 17 t 5) = S M J (fun t => (A t.2, C t.2)) :=
    S_eq_of_iff M J _ _ (fun a b ha hb => by
      rw [joint5_iff]
      have ka := (key_mem L A B ha).1
      have kb := (key_mem L A B hb).1
      simp (config := {decide := true}) [Xc]
      rw [ka, kb]
      exact fun _ => Iff.rfl)
  rw [h1]
  exact S_condJoin_swap M L (keyAB A B) (fun q => (A q.1, C q.1))

theorem S_m6 : S M J (fun t => joint X 6 t 5) = S M J (fun t => (B t.1, C t.1)) :=
  S_eq_of_iff M J _ _ (fun a b _ _ => by
    rw [joint5_iff]
    simp (config := {decide := true}) [Xc])

theorem S_m18 : S M J (fun t => joint X 18 t 5) = S M J (fun t => (B t.1, C t.1)) := by
  have h1 : S M J (fun t => joint X 18 t 5) = S M J (fun t => (B t.2, C t.2)) :=
    S_eq_of_iff M J _ _ (fun a b ha hb => by
      rw [joint5_iff]
      have ka := (key_mem L A B ha).2
      have kb := (key_mem L A B hb).2
      simp (config := {decide := true}) [Xc]
      rw [ka, kb]
      exact fun _ => Iff.rfl)
  rw [h1]
  exact S_condJoin_swap M L (keyAB A B) (fun q => (B q.1, C q.1))

theorem S_m7 : S M J (fun t => joint X 7 t 5) = S M J (fun t => (A t.1, B t.1, C t.1)) :=
  S_eq_of_iff M J _ _ (fun a b _ _ => by
    rw [joint5_iff]
    simp (config := {decide := true}) [Xc])

theorem S_m19 : S M J (fun t => joint X 19 t 5) = S M J (fun t => (A t.1, B t.1, C t.1)) := by
  have h1 : S M J (fun t => joint X 19 t 5) = S M J (fun t => (A t.2, B t.2, C t.2)) :=
    S_eq_of_iff M J _ _ (fun a b ha hb => by
      rw [joint5_iff]
      have ka := key_mem L A B ha
      have kb := key_mem L A B hb
      simp (config := {decide := true}) [Xc]
      rw [ka.1, kb.1, ka.2, kb.2])
  rw [h1]
  exact S_condJoin_swap M L (keyAB A B) (fun q => (A q.1, B q.1, C q.1))

theorem S_m19b : S M J (fun t => joint X 19 t 5) = S M J (fun p => (C p.2, keyAB A B p.1)) :=
  S_eq_of_iff M J _ _ (fun a b _ _ => by
    rw [joint5_iff]
    simp (config := {decide := true}) [Xc, keyAB]
    constructor
    · intro h; exact ⟨h.2.2, h.1, h.2.1⟩
    · intro h; exact ⟨h.2.1, h.2.2, h.1⟩)

theorem S_m15 : S M J (fun t => joint X 15 t 5) =
    S M J (fun p => ((C p.1, D p.1), keyAB A B p.1)) :=
  S_eq_of_iff M J _ _ (fun a b _ _ => by
    rw [joint5_iff]
    simp (config := {decide := true}) [Xc, keyAB]
    constructor
    · intro h; exact ⟨⟨h.2.2.1, h.2.2.2⟩, h.1, h.2.1⟩
    · intro h; exact ⟨h.2.1, h.2.2, h.1.1, h.1.2⟩)

theorem S_m31 : S M J (fun t => joint X 31 t 5) =
    S M J (fun p => (((C p.1, D p.1), keyAB A B p.1), C p.2)) :=
  S_eq_of_iff M J _ _ (fun a b _ _ => by
    rw [joint5_iff]
    simp (config := {decide := true}) [Xc, keyAB]
    constructor
    · intro h; exact ⟨⟨⟨h.2.2.1, h.2.2.2.1⟩, h.1, h.2.1⟩, h.2.2.2.2⟩
    · intro h; exact ⟨h.1.2.1, h.1.2.2, h.1.1.1, h.1.1.2, h.2⟩)

theorem S_m3 : S M J (fun t => joint X 3 t 5) = S M J (fun p => keyAB A B p.1) :=
  S_eq_of_iff M J _ _ (fun a b _ _ => by
    rw [joint5_iff]
    simp (config := {decide := true}) [Xc, keyAB])

theorem zy_on_copy : LimNonpos (fun M => evalRow zyTarget (entVec J X 5 M)) (J).pts.length := by
  apply zhang_yeung_zero_defect_of_copy
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M J (fun a => joint X 17 a 5) + (-1 * S M J (fun a => joint X 5 a 5) + 0) ≤ _
    rw [S_m17, S_m5]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M J (fun a => joint X 18 a 5) + (-1 * S M J (fun a => joint X 6 a 5) + 0) ≤ _
    rw [S_m18, S_m6]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M J (fun a => joint X 4 a 5) + (-1 * S M J (fun a => joint X 16 a 5) + 0) ≤ _
    rw [S_m4, S_m16]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M J (fun a => joint X 7 a 5) + (-1 * S M J (fun a => joint X 19 a 5) + 0) ≤ _
    rw [S_m7, S_m19]
    omega
  · apply limNonpos_of_band _ 1
    intro M hM
    show 1 * S M J (fun a => joint X 19 a 5) + (1 * S M J (fun a => joint X 15 a 5) +
      (-1 * S M J (fun a => joint X 31 a 5) + (-1 * S M J (fun a => joint X 3 a 5) + 0))) ≤ _
    rw [S_m19b, S_m15, S_m31, S_m3]
    have h : S M J (fun p => (C p.2, keyAB A B p.1)) + S M J (fun p => ((C p.1, D p.1), keyAB A B p.1)) ≤
        S M J (fun p => (((C p.1, D p.1), keyAB A B p.1), C p.2)) + S M J (fun p => keyAB A B p.1) +
          ((J).pts.length : Int) :=
      ci_band M L (keyAB A B) (fun a => (C a, D a)) C hM
    rw [Int.natCast_one, Int.one_mul]
    omega

theorem entVec_transfer (m : Nat) (hm : m.testBit 4 = false) (hM : 0 < M) :
    S M J (fun t => joint X m t 5) =
      (prodNat L.pts (fun x => countEq L.pts (keyAB A B) (keyAB A B x)) : Int) *
        S M L (fun a => joint (Yv A B C D) m a 4) := by
  have e : ∀ t : α × α, joint X m t 5 = 0 :: joint (Yv A B C D) m t.1 4 := by
    intro t
    show cond (m.testBit 4) (X 4 t) 0 :: joint X m t 4 = _
    rw [hm]
    rfl
  have h1 : S M J (fun t => joint X m t 5) = S M J (fun t => (fun a => joint (Yv A B C D) m a 4) t.1) :=
    S_eq_of_iff M J _ _ (fun a b _ _ => by
      rw [e a, e b]
      constructor
      · intro h; exact (List.cons.inj h).2
      · intro h; exact congrArg (List.cons 0) h)
  rw [h1]
  exact S_condJoin_fst M L (keyAB A B) (fun a => joint (Yv A B C D) m a 4) hM

end

theorem evalRow_congr (row : LinRow) (v w : Nat → Int) (h : ∀ t, t ∈ row → v t.idx = w t.idx) :
    evalRow row v = evalRow row w := by
  induction row with
  | nil => rfl
  | cons t rest ih =>
    show t.coeff * v t.idx + evalRow rest v = t.coeff * w t.idx + evalRow rest w
    rw [h t (List.mem_cons_self ..), ih (fun t' ht' => h t' (List.mem_cons_of_mem t ht'))]

theorem zhang_yeung_zero_defect {α : Type} (L : Law α) (A B C D : α → Nat) :
    LimNonpos (fun M => evalRow zyTarget (entVec L (Yv A B C D) 4 M)) L.pts.length := by
  have hJ := zy_on_copy L A B C D
  generalize hDdef : prodNat L.pts (fun x => countEq L.pts (keyAB A B) (keyAB A B x)) = Dk
  have hlen : (condJoin L (keyAB A B)).pts.length = L.pts.length * Dk := by
    rw [← hDdef]; exact condJoin_length L (keyAB A B)
  have hD : 0 < Dk := by
    rw [← hDdef]; exact prodNat_pos L.pts _ (fun x hx => countEq_pos_of_mem hx)
  intro K hK
  obtain ⟨M0, hM0⟩ := hJ K hK
  refine ⟨M0 + 1, fun M hM => ?_⟩
  have hMpos : 0 < M := by omega
  have h : (K : Int) * evalRow zyTarget (entVec (condJoin L (keyAB A B)) (Xc A B C D) 5 M) ≤
      (M : Int) * ((condJoin L (keyAB A B)).pts.length : Int) := hM0 M (by omega)
  have hrow : evalRow zyTarget (entVec (condJoin L (keyAB A B)) (Xc A B C D) 5 M) =
      evalRow zyTarget (fun i => (Dk : Int) * entVec L (Yv A B C D) 4 M i) := by
    apply evalRow_congr
    intro t ht
    simp only [zyTarget, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (show S M _ _ = _ * S M L _
       rw [← hDdef]
       exact entVec_transfer L A B C D M _ (by decide) hMpos)
  rw [hrow, evalRow_smul, hlen] at h
  show (K : Int) * evalRow zyTarget (entVec L (Yv A B C D) 4 M) ≤ (M : Int) * (L.pts.length : Int)
  generalize evalRow zyTarget (entVec L (Yv A B C D) 4 M) = tv at h ⊢
  have hDi : (0 : Int) < (Dk : Int) := Int.ofNat_lt.mpr hD
  have e1 : (K : Int) * ((Dk : Int) * tv) = (K : Int) * tv * (Dk : Int) := by
    rw [Int.mul_left_comm, Int.mul_comm]
  have e2 : (M : Int) * ((L.pts.length * Dk : Nat) : Int) = (M : Int) * (L.pts.length : Int) * (Dk : Int) := by
    rw [Int.natCast_mul, Int.mul_assoc]
  rw [e1, e2] at h
  exact Int.le_of_mul_le_mul_right h hDi

end ZhangYeungConcreteW11
