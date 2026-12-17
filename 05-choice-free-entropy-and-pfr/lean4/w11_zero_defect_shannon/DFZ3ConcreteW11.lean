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
import DFZ2ConcreteW11

namespace DFZ3ConcreteW11

open EntropyW10 FarkasTransferW10 H21ConcreteW10 LimitOrderW11 FarkasLimitW11 ShannonCompilerW11
open ZhangYeungW11 CopyLemmaW11 ZhangYeungConcreteW11 CopyCompilerW11 DFZ2ConcreteW11

def dfz3Target : LinRow :=
  [⟨1, 3⟩, ⟨2, 5⟩, ⟨3, -6⟩, ⟨4, 2⟩, ⟨5, -5⟩, ⟨6, -6⟩, ⟨7, 7⟩, ⟨8, 1⟩, ⟨9, -3⟩, ⟨10, -4⟩, ⟨11, 4⟩, ⟨12, 2⟩]

def dfz3Elems : List (Nat × ElemRow) :=
  [(1, .submod 21 22),
   (1, .submod 37 38),
   (3, .submod 25 26),
   (1, .submod 35 42),
   (1, .submod 15 30),
   (1, .submod 15 46),
   (1, .submod 14 28),
   (1, .submod 3 33),
   (1, .submod 10 40),
   (1, .submod 14 44),
   (1, .submod 20 24),
   (1, .submod 36 40),
   (1, .submod 5 17),
   (1, .submod 6 18),
   (3, .submod 15 27),
   (3, .submod 39 51),
   (1, .submod 5 33),
   (1, .submod 6 34),
   (1, .submod 15 43),
   (3, .submod 10 18),
   (1, .submod 15 23),
   (3, .submod 47 55),
   (1, .submod 15 39),
   (3, .submod 19 35)]

def dfz3CopyRow0 : LinRow := [⟨4, 1⟩, ⟨16, -1⟩]

def dfz3CopyRow1 : LinRow := [⟨5, -1⟩, ⟨17, 1⟩]

def dfz3CopyRow2 : LinRow := [⟨6, -1⟩, ⟨18, 1⟩]

def dfz3CopyRow3 : LinRow := [⟨7, 1⟩, ⟨19, -1⟩]

def dfz3CopyRow4 : LinRow := [⟨3, -1⟩, ⟨15, 1⟩, ⟨19, 1⟩, ⟨31, -1⟩]

def dfz3CopyRow5 : LinRow := [⟨16, 1⟩, ⟨32, -1⟩]

def dfz3CopyRow6 : LinRow := [⟨17, -1⟩, ⟨33, 1⟩]

def dfz3CopyRow7 : LinRow := [⟨24, -1⟩, ⟨40, 1⟩]

def dfz3CopyRow8 : LinRow := [⟨25, 1⟩, ⟨41, -1⟩]

def dfz3CopyRow9 : LinRow := [⟨9, -1⟩, ⟨31, 1⟩, ⟨41, 1⟩, ⟨63, -1⟩]

def dfz3CopyRows : List SlackedUbRow :=
  [⟨2, 0, dfz3CopyRow0⟩,
   ⟨3, 0, dfz3CopyRow1⟩,
   ⟨4, 0, dfz3CopyRow2⟩,
   ⟨5, 0, dfz3CopyRow3⟩,
   ⟨8, 0, dfz3CopyRow4⟩,
   ⟨1, 0, dfz3CopyRow5⟩,
   ⟨2, 0, dfz3CopyRow6⟩,
   ⟨2, 0, dfz3CopyRow7⟩,
   ⟨3, 0, dfz3CopyRow8⟩,
   ⟨3, 0, dfz3CopyRow9⟩]

def dfz3Rows : List SlackedUbRow := dfz3Elems.map (fun p => ⟨(p.1 : Int), 2, p.2.row⟩) ++ dfz3CopyRows

theorem dfz3_cert : verifySlackedFarkas dfz3Target dfz3Rows [] = true := by decide +kernel

def keyAD {α : Type} (A D : α → Nat) (t : α × α) : Nat × Nat := (A t.1, D t.1)

def X6c {α : Type} (A B C D : α → Nat) (i : Nat) (u : (α × α) × (α × α)) : Nat :=
  match i with
  | 0 => A u.1.1
  | 1 => B u.1.1
  | 2 => C u.1.1
  | 3 => D u.1.1
  | 4 => C u.1.2
  | 5 => C u.2.2
  | _ => 0

theorem keyAD_mem {α : Type} (L : Law α) (A B C D : α → Nat) {u : (α × α) × (α × α)}
    (hu : u ∈ (condJoin (condJoin L (keyAB A B)) (keyAD A D)).pts) :
    A u.1.1 = A u.2.1 ∧ D u.1.1 = D u.2.1 := by
  have h := condJoin_key (condJoin L (keyAB A B)) (keyAD A D) hu
  exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

section

variable {α : Type} (L : Law α) (A B C D : α → Nat)

local notation "J1" => condJoin L (keyAB A B)
local notation "J2" => condJoin (condJoin L (keyAB A B)) (keyAD A D)
local notation "X" => X6c A B C D

theorem lift5 (M : Nat) (m : Nat) (hm : m.testBit 5 = false) (hM : 0 < M) :
    S M J2 (fun u => joint X m u 6) =
      (prodNat (J1).pts (fun x => countEq (J1).pts (keyAD A D) (keyAD A D x)) : Int) *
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
  exact S_condJoin_fst M J1 (keyAD A D) (fun t => joint (Xc A B C D) m t 5) hM

theorem lift5_row (r : LinRow) (hr : ∀ t, t ∈ r → t.idx.testBit 5 = false) (M : Nat) (hM : 0 < M) :
    evalRow r (entVec J2 X 6 M) =
      (prodNat (J1).pts (fun x => countEq (J1).pts (keyAD A D) (keyAD A D x)) : Int) *
        evalRow r (entVec J1 (Xc A B C D) 5 M) := by
  rw [← evalRow_smul]
  apply evalRow_congr
  intro t ht
  exact lift5 L A B C D M t.idx (hr t ht) hM

theorem r1_row5 (r r' : LinRow) (hr : ∀ t, t ∈ r → t.idx.testBit 5 = false)
    (hle : ∀ M, evalRow r (entVec J1 (Xc A B C D) 5 M) ≤ evalRow r' (entVec J1 (Xc A B C D) 5 M))
    (h1 : LimNonpos (fun M => evalRow r' (entVec J1 (Xc A B C D) 5 M)) (J1).pts.length) :
    LimNonpos (fun M => evalRow r (entVec J2 X 6 M)) (J2).pts.length := by
  have hD : 0 < prodNat (J1).pts (fun x => countEq (J1).pts (keyAD A D) (keyAD A D x)) :=
    prodNat_pos _ _ (fun x hx => countEq_pos_of_mem hx)
  have hW : (J2).pts.length = (J1).pts.length *
      prodNat (J1).pts (fun x => countEq (J1).pts (keyAD A D) (keyAD A D x)) := condJoin_length J1 (keyAD A D)
  rw [hW]
  exact limNonpos_mono_pos _ _ _ (fun M hM => by rw [lift5_row L A B C D r hr M hM]; exact Int.le_refl _)
    (limNonpos_scale _ _ _ hD (limNonpos_mono _ _ _ hle h1))

theorem T_m32 (M : Nat) : S M J2 (fun u => joint X 32 u 6) = S M J2 (fun u => joint X 16 u 6) := by
  have h1 : S M J2 (fun u => joint X 32 u 6) = S M J2 (fun u => joint X 16 (u.2, u.1) 6) :=
    S_eq_of_iff M _ _ _ (fun a b ha hb => by
      have ka := keyAD_mem L A B C D ha
      have kb := keyAD_mem L A B C D hb
      rw [joint6_iff, joint6_iff]
      simp (config := {decide := true}) [X6c, ka.1, kb.1, ka.2, kb.2]
      try simp only [and_comm, and_left_comm, and_assoc])
  rw [h1]
  exact S_condJoin_swap M J1 (keyAD A D) (fun u => joint X 16 u 6)

theorem T_m33 (M : Nat) : S M J2 (fun u => joint X 33 u 6) = S M J2 (fun u => joint X 17 u 6) := by
  have h1 : S M J2 (fun u => joint X 33 u 6) = S M J2 (fun u => joint X 17 (u.2, u.1) 6) :=
    S_eq_of_iff M _ _ _ (fun a b ha hb => by
      have ka := keyAD_mem L A B C D ha
      have kb := keyAD_mem L A B C D hb
      rw [joint6_iff, joint6_iff]
      simp (config := {decide := true}) [X6c, ka.1, kb.1, ka.2, kb.2]
      try simp only [and_comm, and_left_comm, and_assoc])
  rw [h1]
  exact S_condJoin_swap M J1 (keyAD A D) (fun u => joint X 17 u 6)

theorem T_m40 (M : Nat) : S M J2 (fun u => joint X 40 u 6) = S M J2 (fun u => joint X 24 u 6) := by
  have h1 : S M J2 (fun u => joint X 40 u 6) = S M J2 (fun u => joint X 24 (u.2, u.1) 6) :=
    S_eq_of_iff M _ _ _ (fun a b ha hb => by
      have ka := keyAD_mem L A B C D ha
      have kb := keyAD_mem L A B C D hb
      rw [joint6_iff, joint6_iff]
      simp (config := {decide := true}) [X6c, ka.1, kb.1, ka.2, kb.2]
      try simp only [and_comm, and_left_comm, and_assoc])
  rw [h1]
  exact S_condJoin_swap M J1 (keyAD A D) (fun u => joint X 24 u 6)

theorem T_m41 (M : Nat) : S M J2 (fun u => joint X 41 u 6) = S M J2 (fun u => joint X 25 u 6) := by
  have h1 : S M J2 (fun u => joint X 41 u 6) = S M J2 (fun u => joint X 25 (u.2, u.1) 6) :=
    S_eq_of_iff M _ _ _ (fun a b ha hb => by
      have ka := keyAD_mem L A B C D ha
      have kb := keyAD_mem L A B C D hb
      rw [joint6_iff, joint6_iff]
      simp (config := {decide := true}) [X6c, ka.1, kb.1, ka.2, kb.2]
      try simp only [and_comm, and_left_comm, and_assoc])
  rw [h1]
  exact S_condJoin_swap M J1 (keyAD A D) (fun u => joint X 25 u 6)

theorem T_m41b (M : Nat) : S M J2 (fun u => joint X 41 u 6) = S M J2 (fun u => (C u.2.2, keyAD A D u.1)) :=
  S_eq_of_iff M _ _ _ (fun a b _ _ => by
    rw [joint6_iff]
    simp (config := {decide := true}) [X6c, keyAD]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem T_m31b (M : Nat) : S M J2 (fun u => joint X 31 u 6) = S M J2 (fun u => ((B u.1.1, C u.1.1, C u.1.2), keyAD A D u.1)) :=
  S_eq_of_iff M _ _ _ (fun a b _ _ => by
    rw [joint6_iff]
    simp (config := {decide := true}) [X6c, keyAD]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem T_m63b (M : Nat) : S M J2 (fun u => joint X 63 u 6) = S M J2 (fun u => (((B u.1.1, C u.1.1, C u.1.2), keyAD A D u.1), C u.2.2)) :=
  S_eq_of_iff M _ _ _ (fun a b _ _ => by
    rw [joint6_iff]
    simp (config := {decide := true}) [X6c, keyAD]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem T_m9b (M : Nat) : S M J2 (fun u => joint X 9 u 6) = S M J2 (fun u => keyAD A D u.1) :=
  S_eq_of_iff M _ _ _ (fun a b _ _ => by
    rw [joint6_iff]
    simp (config := {decide := true}) [X6c, keyAD]
    try simp only [and_comm, and_left_comm, and_assoc])

theorem copy5_facts (r : SlackedUbRow) (hr : r ∈ dfz3CopyRows) :
    LimNonpos (fun M => evalRow r.row (entVec J2 X 6 M)) (J2).pts.length := by
  have hc := copy_rows_hold L A B C D
  simp only [dfz3CopyRows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r1_row5 L A B C D dfz3CopyRow0 copyRowNil (by decide)
      (fun M => by show 1 * _ + (-1 * _ + 0) ≤ 1 * _ + (-1 * _ + 0); exact Int.le_refl _) hc.2.2.1
  · exact r1_row5 L A B C D dfz3CopyRow1 copyRowA (by decide)
      (fun M => by show -1 * _ + (1 * _ + 0) ≤ 1 * _ + (-1 * _ + 0); omega) hc.1
  · exact r1_row5 L A B C D dfz3CopyRow2 copyRowB (by decide)
      (fun M => by show -1 * _ + (1 * _ + 0) ≤ 1 * _ + (-1 * _ + 0); omega) hc.2.1
  · exact r1_row5 L A B C D dfz3CopyRow3 copyRowAB (by decide)
      (fun M => by show 1 * _ + (-1 * _ + 0) ≤ 1 * _ + (-1 * _ + 0); exact Int.le_refl _) hc.2.2.2.1
  · exact r1_row5 L A B C D dfz3CopyRow4 ciRow (by decide)
      (fun M => by
        show -1 * _ + (1 * _ + (1 * _ + (-1 * _ + 0))) ≤ 1 * _ + (1 * _ + (-1 * _ + (-1 * _ + 0)))
        omega) hc.2.2.2.2
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M J2 (fun a => joint X 16 a 6) + (-1 * S M J2 (fun a => joint X 32 a 6) + 0) ≤ _
    rw [T_m32 L A B C D M]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show -1 * S M J2 (fun a => joint X 17 a 6) + (1 * S M J2 (fun a => joint X 33 a 6) + 0) ≤ _
    rw [T_m33 L A B C D M]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show -1 * S M J2 (fun a => joint X 24 a 6) + (1 * S M J2 (fun a => joint X 40 a 6) + 0) ≤ _
    rw [T_m40 L A B C D M]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M J2 (fun a => joint X 25 a 6) + (-1 * S M J2 (fun a => joint X 41 a 6) + 0) ≤ _
    rw [T_m41 L A B C D M]
    omega
  · apply limNonpos_of_band _ 1
    intro M hM
    show -1 * S M J2 (fun a => joint X 9 a 6) + (1 * S M J2 (fun a => joint X 31 a 6) +
      (1 * S M J2 (fun a => joint X 41 a 6) + (-1 * S M J2 (fun a => joint X 63 a 6) + 0))) ≤ _
    rw [T_m9b L A B C D M, T_m31b L A B C D M, T_m41b L A B C D M, T_m63b L A B C D M]
    have h : S M J2 (fun p => (C p.2.2, keyAD A D p.1)) + S M J2 (fun p => ((B p.1.1, C p.1.1, C p.1.2), keyAD A D p.1)) ≤
        S M J2 (fun p => (((B p.1.1, C p.1.1, C p.1.2), keyAD A D p.1), C p.2.2)) + S M J2 (fun p => keyAD A D p.1) +
          ((J2).pts.length : Int) :=
      ci_band M J1 (keyAD A D) (fun t => (B t.1, C t.1, C t.2)) (fun t => C t.2) hM
    rw [Int.natCast_one, Int.one_mul]
    omega

end

theorem dfz3_zero_defect {α : Type} (L : Law α) (A B C D : α → Nat) :
    LimNonpos (fun M => evalRow dfz3Target (entVec L (Yv A B C D) 4 M)) L.pts.length := by
  have hJ : LimNonpos (fun M => evalRow dfz3Target
      (entVec (condJoin (condJoin L (keyAB A B)) (keyAD A D)) (X6c A B C D) 6 M))
      (condJoin (condJoin L (keyAB A B)) (keyAD A D)).pts.length := by
    apply farkas_limit_compiler dfz3Target dfz3Rows []
      (fun M => entVec (condJoin (condJoin L (keyAB A B)) (keyAD A D)) (X6c A B C D) 6 M) _ dfz3_cert
    · intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨p, _, rfl⟩
        exact limNonpos_of_band _ 2 _ (fun M hM => elem_band p.2 _ _ 6 M hM)
      · exact copy5_facts L A B C D r h2
    · intro r hr
      cases hr
  generalize hD1def : prodNat L.pts (fun x => countEq L.pts (keyAB A B) (keyAB A B x)) = D1
  generalize hD2def : prodNat (condJoin L (keyAB A B)).pts
    (fun x => countEq (condJoin L (keyAB A B)).pts (keyAD A D) (keyAD A D x)) = D2
  have hlen1 : (condJoin L (keyAB A B)).pts.length = L.pts.length * D1 := by
    rw [← hD1def]; exact condJoin_length L (keyAB A B)
  have hlen2 : (condJoin (condJoin L (keyAB A B)) (keyAD A D)).pts.length =
      (condJoin L (keyAB A B)).pts.length * D2 := by
    rw [← hD2def]; exact condJoin_length (condJoin L (keyAB A B)) (keyAD A D)
  have hD1 : 0 < D1 := by rw [← hD1def]; exact prodNat_pos _ _ (fun x hx => countEq_pos_of_mem hx)
  have hD2 : 0 < D2 := by rw [← hD2def]; exact prodNat_pos _ _ (fun x hx => countEq_pos_of_mem hx)
  intro K hK
  obtain ⟨M0, hM0⟩ := hJ K hK
  refine ⟨M0 + 1, fun M hM => ?_⟩
  have hMpos : 0 < M := by omega
  have h : (K : Int) * evalRow dfz3Target (entVec (condJoin (condJoin L (keyAB A B)) (keyAD A D)) (X6c A B C D) 6 M) ≤
      (M : Int) * ((condJoin (condJoin L (keyAB A B)) (keyAD A D)).pts.length : Int) := hM0 M (by omega)
  have hrow : evalRow dfz3Target (entVec (condJoin (condJoin L (keyAB A B)) (keyAD A D)) (X6c A B C D) 6 M) =
      evalRow dfz3Target (fun i => ((D2 * D1 : Nat) : Int) * entVec L (Yv A B C D) 4 M i) := by
    apply evalRow_congr
    intro t ht
    have h16 : t.idx < 16 :=
      of_decide_eq_true (List.all_eq_true.mp (by decide : dfz3Target.all (fun t => decide (t.idx < 16)) = true) t ht)
    have b5 : t.idx.testBit 5 = false := Nat.testBit_lt_two_pow (by omega)
    have b4 : t.idx.testBit 4 = false := Nat.testBit_lt_two_pow (by omega)
    show S M _ _ = _ * S M L _
    rw [lift5 L A B C D M _ b5 hMpos, hD2def, entVec_transfer L A B C D M _ b4 hMpos, hD1def,
      Int.natCast_mul, Int.mul_assoc]
  rw [hrow, evalRow_smul, hlen2, hlen1] at h
  show (K : Int) * evalRow dfz3Target (entVec L (Yv A B C D) 4 M) ≤ (M : Int) * (L.pts.length : Int)
  generalize evalRow dfz3Target (entVec L (Yv A B C D) 4 M) = tv at h ⊢
  have hDi : (0 : Int) < ((D2 * D1 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.mul_pos hD2 hD1)
  have e1 : (K : Int) * (((D2 * D1 : Nat) : Int) * tv) = (K : Int) * tv * ((D2 * D1 : Nat) : Int) := by
    rw [Int.mul_left_comm, Int.mul_comm]
  have e2 : (M : Int) * ((L.pts.length * D1 * D2 : Nat) : Int) =
      (M : Int) * (L.pts.length : Int) * ((D2 * D1 : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2] at h
  exact Int.le_of_mul_le_mul_right h hDi

end DFZ3ConcreteW11
