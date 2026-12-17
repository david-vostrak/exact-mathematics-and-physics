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

namespace CopyCompilerW11

open EntropyW10 FarkasTransferW10 H21ConcreteW10 LimitOrderW11 FarkasLimitW11 ShannonCompilerW11
open ZhangYeungW11 CopyLemmaW11 ZhangYeungConcreteW11

def copyRowsW (wA wB wN wAB wCI : Nat) : List SlackedUbRow :=
  [⟨wA, 0, copyRowA⟩, ⟨wB, 0, copyRowB⟩, ⟨wN, 0, copyRowNil⟩, ⟨wAB, 0, copyRowAB⟩, ⟨wCI, 0, ciRow⟩]

def oneCopyRows (elems : List (Nat × ElemRow)) (wA wB wN wAB wCI : Nat) : List SlackedUbRow :=
  elems.map (fun p => ⟨(p.1 : Int), 2, p.2.row⟩) ++ copyRowsW wA wB wN wAB wCI

theorem copy_rows_hold {α : Type} (L : Law α) (A B C D : α → Nat) :
    LimNonpos (fun M => evalRow copyRowA (entVec (condJoin L (keyAB A B)) (Xc A B C D) 5 M)) (condJoin L (keyAB A B)).pts.length ∧
    LimNonpos (fun M => evalRow copyRowB (entVec (condJoin L (keyAB A B)) (Xc A B C D) 5 M)) (condJoin L (keyAB A B)).pts.length ∧
    LimNonpos (fun M => evalRow copyRowNil (entVec (condJoin L (keyAB A B)) (Xc A B C D) 5 M)) (condJoin L (keyAB A B)).pts.length ∧
    LimNonpos (fun M => evalRow copyRowAB (entVec (condJoin L (keyAB A B)) (Xc A B C D) 5 M)) (condJoin L (keyAB A B)).pts.length ∧
    LimNonpos (fun M => evalRow ciRow (entVec (condJoin L (keyAB A B)) (Xc A B C D) 5 M)) (condJoin L (keyAB A B)).pts.length := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 17 a 5) + (-1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 5 a 5) + 0) ≤ _
    rw [S_m17 L A B C D M, S_m5 L A B C D M]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 18 a 5) + (-1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 6 a 5) + 0) ≤ _
    rw [S_m18 L A B C D M, S_m6 L A B C D M]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 4 a 5) + (-1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 16 a 5) + 0) ≤ _
    rw [S_m4 L A B C D M, S_m16 L A B C D M]
    omega
  · apply limNonpos_of_band _ 0
    intro M _
    show 1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 7 a 5) + (-1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 19 a 5) + 0) ≤ _
    rw [S_m7 L A B C D M, S_m19 L A B C D M]
    omega
  · apply limNonpos_of_band _ 1
    intro M hM
    show 1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 19 a 5) + (1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 15 a 5) +
      (-1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 31 a 5) + (-1 * S M (condJoin L (keyAB A B)) (fun a => joint (Xc A B C D) 3 a 5) + 0))) ≤ _
    rw [S_m19b L A B C D M, S_m15 L A B C D M, S_m31 L A B C D M, S_m3 L A B C D M]
    have h : S M (condJoin L (keyAB A B)) (fun p => (C p.2, keyAB A B p.1)) + S M (condJoin L (keyAB A B)) (fun p => ((C p.1, D p.1), keyAB A B p.1)) ≤
        S M (condJoin L (keyAB A B)) (fun p => (((C p.1, D p.1), keyAB A B p.1), C p.2)) + S M (condJoin L (keyAB A B)) (fun p => keyAB A B p.1) +
          ((condJoin L (keyAB A B)).pts.length : Int) :=
      ci_band M L (keyAB A B) (fun a => (C a, D a)) C hM
    rw [Int.natCast_one, Int.one_mul]
    omega

theorem one_copy_compiler (target : LinRow) (elems : List (Nat × ElemRow)) (wA wB wN wAB wCI : Nat)
    (hcert : verifySlackedFarkas target (oneCopyRows elems wA wB wN wAB wCI) [] = true)
    (htgt : target.all (fun t => decide (t.idx < 16)) = true)
    {α : Type} (L : Law α) (A B C D : α → Nat) :
    LimNonpos (fun M => evalRow target (entVec L (Yv A B C D) 4 M)) L.pts.length := by
  have hc := copy_rows_hold L A B C D
  have hJ : LimNonpos (fun M => evalRow target (entVec (condJoin L (keyAB A B)) (Xc A B C D) 5 M))
      (condJoin L (keyAB A B)).pts.length := by
    apply farkas_limit_compiler target (oneCopyRows elems wA wB wN wAB wCI) []
      (fun M => entVec (condJoin L (keyAB A B)) (Xc A B C D) 5 M) _ hcert
    · intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨p, _, rfl⟩
        exact limNonpos_of_band _ 2 _ (fun M hM => elem_band p.2 _ _ 5 M hM)
      · simp only [copyRowsW, List.mem_cons, List.mem_nil_iff, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl
        · exact hc.1
        · exact hc.2.1
        · exact hc.2.2.1
        · exact hc.2.2.2.1
        · exact hc.2.2.2.2
    · intro r hr
      cases hr
  generalize hDdef : prodNat L.pts (fun x => countEq L.pts (keyAB A B) (keyAB A B x)) = Dk
  have hlen : (condJoin L (keyAB A B)).pts.length = L.pts.length * Dk := by
    rw [← hDdef]; exact condJoin_length L (keyAB A B)
  have hD : 0 < Dk := by
    rw [← hDdef]; exact prodNat_pos L.pts _ (fun x hx => countEq_pos_of_mem hx)
  have hall : ∀ t, t ∈ target → t.idx < 16 := by
    intro t ht
    have := List.all_eq_true.mp htgt t ht
    exact of_decide_eq_true this
  intro K hK
  obtain ⟨M0, hM0⟩ := hJ K hK
  refine ⟨M0 + 1, fun M hM => ?_⟩
  have hMpos : 0 < M := by omega
  have h : (K : Int) * evalRow target (entVec (condJoin L (keyAB A B)) (Xc A B C D) 5 M) ≤
      (M : Int) * ((condJoin L (keyAB A B)).pts.length : Int) := hM0 M (by omega)
  have hrow : evalRow target (entVec (condJoin L (keyAB A B)) (Xc A B C D) 5 M) =
      evalRow target (fun i => (Dk : Int) * entVec L (Yv A B C D) 4 M i) := by
    apply evalRow_congr
    intro t ht
    have h16 := hall t ht
    show S M _ _ = _ * S M L _
    rw [← hDdef]
    exact entVec_transfer L A B C D M _ (Nat.testBit_lt_two_pow (by omega)) hMpos
  rw [hrow, evalRow_smul, hlen] at h
  show (K : Int) * evalRow target (entVec L (Yv A B C D) 4 M) ≤ (M : Int) * (L.pts.length : Int)
  generalize evalRow target (entVec L (Yv A B C D) 4 M) = tv at h ⊢
  have hDi : (0 : Int) < (Dk : Int) := Int.ofNat_lt.mpr hD
  have e1 : (K : Int) * ((Dk : Int) * tv) = (K : Int) * tv * (Dk : Int) := by
    rw [Int.mul_left_comm, Int.mul_comm]
  have e2 : (M : Int) * ((L.pts.length * Dk : Nat) : Int) = (M : Int) * (L.pts.length : Int) * (Dk : Int) := by
    rw [Int.natCast_mul, Int.mul_assoc]
  rw [e1, e2] at h
  exact Int.le_of_mul_le_mul_right h hDi

def zyElemsW : List (Nat × ElemRow) := zyElems.map (fun e => (1, e))

theorem zy_via_compiler {α : Type} (L : Law α) (A B C D : α → Nat) :
    LimNonpos (fun M => evalRow zyTarget (entVec L (Yv A B C D) 4 M)) L.pts.length :=
  one_copy_compiler zyTarget zyElemsW 2 2 1 3 3 (by decide) (by decide) L A B C D

end CopyCompilerW11
