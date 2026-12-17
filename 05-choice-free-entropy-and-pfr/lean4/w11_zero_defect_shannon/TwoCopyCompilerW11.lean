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
import DFZ2ConcreteW11

namespace TwoCopyCompilerW11

open EntropyW10 FarkasTransferW10 H21ConcreteW10 LimitOrderW11 FarkasLimitW11 ShannonCompilerW11
open ZhangYeungW11 CopyLemmaW11 ZhangYeungConcreteW11 CopyCompilerW11 DFZTwoCopyW11 DFZ2ConcreteW11

def copyRowList : List LinRow :=
  [dfz2CopyRow0, dfz2CopyRow1, dfz2CopyRow2, dfz2CopyRow3, dfz2CopyRow4, dfz2CopyRow5,
   dfz2CopyRow6, dfz2CopyRow7, dfz2CopyRow8, dfz2CopyRow9, dfz2CopyRow10, dfz2CopyRow11]

def twoCopyRows (elems : List (Nat × ElemRow)) (cs : List (Nat × LinRow)) : List SlackedUbRow :=
  elems.map (fun p => ⟨(p.1 : Int), 2, p.2.row⟩) ++ cs.map (fun p => ⟨(p.1 : Int), 0, p.2⟩)

theorem copy_rows_on_J2 {α : Type} (L : Law α) (A B C D : α → Nat) (r : LinRow) (hr : r ∈ copyRowList) :
    LimNonpos (fun M => evalRow r (entVec (condJoin (condJoin L (keyAB A B)) (key2 B C)) (X6 A B C D) 6 M))
      (condJoin (condJoin L (keyAB A B)) (key2 B C)).pts.length := by
  have h1 := r1_facts L A B C D
  have h2 := r2_facts L A B C D
  simp only [copyRowList, List.mem_cons, List.mem_nil_iff, or_false] at hr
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
  · exact h2.2.2.2.2.2.2

theorem two_copy_compiler (target : LinRow) (elems : List (Nat × ElemRow)) (cs : List (Nat × LinRow))
    (hcs : ∀ p, p ∈ cs → p.2 ∈ copyRowList)
    (hcert : verifySlackedFarkas target (twoCopyRows elems cs) [] = true)
    (htgt : target.all (fun t => decide (t.idx < 16)) = true)
    {α : Type} (L : Law α) (A B C D : α → Nat) :
    LimNonpos (fun M => evalRow target (entVec L (Yv A B C D) 4 M)) L.pts.length := by
  have hJ : LimNonpos (fun M => evalRow target
      (entVec (condJoin (condJoin L (keyAB A B)) (key2 B C)) (X6 A B C D) 6 M))
      (condJoin (condJoin L (keyAB A B)) (key2 B C)).pts.length := by
    apply farkas_limit_compiler target (twoCopyRows elems cs) []
      (fun M => entVec (condJoin (condJoin L (keyAB A B)) (key2 B C)) (X6 A B C D) 6 M) _ hcert
    · intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨p, _, rfl⟩
        exact limNonpos_of_band _ 2 _ (fun M hM => elem_band p.2 _ _ 6 M hM)
      · rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
        exact copy_rows_on_J2 L A B C D p.2 (hcs p hp)
    · intro r hr
      cases hr
  have hall : ∀ t, t ∈ target → t.idx < 16 := by
    intro t ht
    exact of_decide_eq_true (List.all_eq_true.mp htgt t ht)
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
  have h : (K : Int) * evalRow target (entVec (condJoin (condJoin L (keyAB A B)) (key2 B C)) (X6 A B C D) 6 M) ≤
      (M : Int) * ((condJoin (condJoin L (keyAB A B)) (key2 B C)).pts.length : Int) := hM0 M (by omega)
  have hrow : evalRow target (entVec (condJoin (condJoin L (keyAB A B)) (key2 B C)) (X6 A B C D) 6 M) =
      evalRow target (fun i => ((D2 * D1 : Nat) : Int) * entVec L (Yv A B C D) 4 M i) := by
    apply evalRow_congr
    intro t ht
    have h16 := hall t ht
    have b5 : t.idx.testBit 5 = false := Nat.testBit_lt_two_pow (by omega)
    have b4 : t.idx.testBit 4 = false := Nat.testBit_lt_two_pow (by omega)
    show S M _ _ = _ * S M L _
    rw [lift_lt32 L A B C D M _ b5 hMpos, hD2def, entVec_transfer L A B C D M _ b4 hMpos, hD1def,
      Int.natCast_mul, Int.mul_assoc]
  rw [hrow, evalRow_smul, hlen2, hlen1] at h
  show (K : Int) * evalRow target (entVec L (Yv A B C D) 4 M) ≤ (M : Int) * (L.pts.length : Int)
  generalize evalRow target (entVec L (Yv A B C D) 4 M) = tv at h ⊢
  have hDi : (0 : Int) < ((D2 * D1 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.mul_pos hD2 hD1)
  have e1 : (K : Int) * (((D2 * D1 : Nat) : Int) * tv) = (K : Int) * tv * ((D2 * D1 : Nat) : Int) := by
    rw [Int.mul_left_comm, Int.mul_comm]
  have e2 : (M : Int) * ((L.pts.length * D1 * D2 : Nat) : Int) =
      (M : Int) * (L.pts.length : Int) * ((D2 * D1 : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2] at h
  exact Int.le_of_mul_le_mul_right h hDi

end TwoCopyCompilerW11
