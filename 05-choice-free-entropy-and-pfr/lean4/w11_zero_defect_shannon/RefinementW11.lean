-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import FarkasLimitW11
import ShannonCompilerW11
import ZhangYeungConcreteW11
import DFZ2ConcreteW11

namespace RefinementW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 FarkasLimitW11 ShannonCompilerW11 ZhangYeungConcreteW11
open DFZ2ConcreteW11

def refine {α β : Type} (L : Law α) (L2 : Law β) : Law (α × β) := L.prod L2

theorem entVec_refine {α β : Type} (L : Law α) (L2 : Law β) (X : Nat → α → Nat) (n M : Nat) (hM : 0 < M)
    (i : Nat) :
    entVec (refine L L2) (fun j p => X j p.1) n M i = (L2.pts.length : Int) * entVec L X n M i := by
  show S M (L.prod L2) (fun p => joint (fun j p => X j p.1) i p n) = _
  have e : ∀ p : α × β, joint (fun j p => X j p.1) i p n = joint X i p.1 n := by
    intro p
    induction n with
    | zero => rfl
    | succ k ih => show _ :: _ = _ :: _; rw [ih]
  have h1 : S M (L.prod L2) (fun p => joint (fun j p => X j p.1) i p n) =
      S M (L.prod L2) (fun p => (fun a => joint X i a n) p.1) :=
    S_eq_of_iff M _ _ _ (fun a b _ _ => by rw [e a, e b])
  rw [h1]
  exact S_prod_fst M L L2 (fun a => joint X i a n) hM

theorem limNonpos_refine_iff {α β : Type} (L : Law α) (L2 : Law β) (X : Nat → α → Nat) (n : Nat)
    (target : LinRow) :
    LimNonpos (fun M => evalRow target (entVec (refine L L2) (fun j p => X j p.1) n M)) (refine L L2).pts.length ↔
      LimNonpos (fun M => evalRow target (entVec L X n M)) L.pts.length := by
  have hk : 0 < L2.pts.length := L2.hpos
  have hlen : (refine L L2).pts.length = L.pts.length * L2.pts.length := Law.prod_length L L2
  have hrow : ∀ M, 0 < M → evalRow target (entVec (refine L L2) (fun j p => X j p.1) n M) =
      (L2.pts.length : Int) * evalRow target (entVec L X n M) := by
    intro M hM
    rw [← evalRow_smul]
    apply evalRow_congr
    intro t _
    exact entVec_refine L L2 X n M hM t.idx
  rw [hlen]
  constructor
  · intro h K hK
    obtain ⟨M0, hM0⟩ := h K hK
    refine ⟨M0 + 1, fun M hM => ?_⟩
    have h1 : (K : Int) * evalRow target (entVec (refine L L2) (fun j p => X j p.1) n M) ≤
        (M : Int) * ((L.pts.length * L2.pts.length : Nat) : Int) := hM0 M (by omega)
    rw [hrow M (by omega)] at h1
    have hki : (0 : Int) < (L2.pts.length : Int) := Int.ofNat_lt.mpr hk
    have e1 : (K : Int) * ((L2.pts.length : Int) * evalRow target (entVec L X n M)) =
        (K : Int) * evalRow target (entVec L X n M) * (L2.pts.length : Int) := by
      rw [Int.mul_left_comm, Int.mul_comm]
    have e2 : (M : Int) * ((L.pts.length * L2.pts.length : Nat) : Int) =
        (M : Int) * (L.pts.length : Int) * (L2.pts.length : Int) := by
      rw [Int.natCast_mul, Int.mul_assoc]
    rw [e1, e2] at h1
    exact Int.le_of_mul_le_mul_right h1 hki
  · intro h
    have hs := limNonpos_scale _ _ _ hk h
    exact limNonpos_mono_pos _ _ _ (fun M hM => by rw [hrow M hM]; exact Int.le_refl _) hs

end RefinementW11
