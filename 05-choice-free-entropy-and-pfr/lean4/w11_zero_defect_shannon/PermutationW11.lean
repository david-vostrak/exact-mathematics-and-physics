-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import GibbsW10
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import ShannonCompilerW11

namespace PermutationW11

open FlogW10 GibbsW10 EntropyW10 FarkasTransferW10 LimitOrderW11 ShannonCompilerW11

theorem sumInt_perm {xs ys : List Int} (h : xs.Perm ys) : sumInt xs = sumInt ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [sumInt_cons, sumInt_cons, ih]
  | swap x y l => rw [sumInt_cons, sumInt_cons, sumInt_cons, sumInt_cons]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem countEq_perm {α β : Type} [DecidableEq β] {xs ys : List α} (h : xs.Perm ys) (f : α → β) (b : β) :
    countEq xs f b = countEq ys f b := by
  unfold countEq
  exact (h.filter _).length_eq

theorem S_perm {α β : Type} [DecidableEq β] (M : Nat) (L L' : Law α) (h : L.pts.Perm L'.pts) (f : α → β) :
    S M L f = S M L' f := by
  unfold S
  have hlen : L.pts.length = L'.pts.length := h.length_eq
  rw [hlen]
  have hc : ∀ a, countEq L.pts f (f a) = countEq L'.pts f (f a) := fun a => countEq_perm h f (f a)
  have e : L.pts.map (fun a => flog M L'.pts.length (countEq L.pts f (f a))) =
      L.pts.map (fun a => flog M L'.pts.length (countEq L'.pts f (f a))) := by
    apply List.map_congr_left
    intro a _
    rw [hc a]
  rw [e]
  exact sumInt_perm (h.map _)

theorem limNonpos_perm_iff {α : Type} (L L' : Law α) (h : L.pts.Perm L'.pts) (X : Nat → α → Nat) (n : Nat)
    (target : LinRow) :
    LimNonpos (fun M => evalRow target (entVec L X n M)) L.pts.length ↔
      LimNonpos (fun M => evalRow target (entVec L' X n M)) L'.pts.length := by
  have e : ∀ M, entVec L X n M = entVec L' X n M := by
    intro M
    funext i
    exact S_perm M L L' h (fun a => joint X i a n)
  have hlen : L.pts.length = L'.pts.length := h.length_eq
  rw [hlen]
  constructor
  · intro hL
    exact limNonpos_mono _ _ _ (fun M => by rw [e M]; exact Int.le_refl _) hL
  · intro hL
    exact limNonpos_mono _ _ _ (fun M => by rw [e M]; exact Int.le_refl _) hL

end PermutationW11
