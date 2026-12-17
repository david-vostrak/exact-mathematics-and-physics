-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import GibbsW10
import EntropyW10
import CopyLemmaW11

namespace ExchangeW11

open FlogW10 GibbsW10 EntropyW10 CopyLemmaW11

theorem sumNat_double_swap {α : Type} (xs : List α) (g : α → α → Nat) :
    sumNat (xs.map (fun a => sumNat (xs.map (fun b => g a b)))) =
    sumNat (xs.map (fun a => sumNat (xs.map (fun b => g b a)))) := by
  have gen : ∀ (ys zs : List α),
      sumNat (ys.map (fun a => sumNat (zs.map (fun b => g a b)))) =
      sumNat (zs.map (fun b => sumNat (ys.map (fun a => g a b)))) := by
    intro ys zs
    induction ys with
    | nil =>
      simp only [List.map_nil, sumNat_nil]
      rw [sumNat_map_congr zs _ (fun _ => 0) (fun _ _ => rfl), sumNat_map_const, Nat.mul_zero]
    | cons y rest ih =>
      simp only [List.map_cons, sumNat_cons, ih, ← sumNat_map_add]
  exact gen xs xs

theorem sumInt_double_swap {α : Type} (xs : List α) (g : α → α → Int) :
    sumInt (xs.map (fun a => sumInt (xs.map (fun b => g a b)))) =
    sumInt (xs.map (fun a => sumInt (xs.map (fun b => g b a)))) := by
  have gen : ∀ (ys zs : List α),
      sumInt (ys.map (fun a => sumInt (zs.map (fun b => g a b)))) =
      sumInt (zs.map (fun b => sumInt (ys.map (fun a => g a b)))) := by
    intro ys zs
    induction ys with
    | nil =>
      simp only [List.map_nil, sumInt_nil]
      rw [sumInt_map_congr zs _ (fun _ => 0) (fun _ _ => rfl), sumInt_map_const, Int.mul_zero]
    | cons y rest ih =>
      simp only [List.map_cons, sumInt_cons, ih, ← sumInt_map_add]
  exact gen xs xs

theorem sumNat_prod_self {α : Type} (L : Law α) (g : α × α → Nat) :
    sumNat ((L.prod L).pts.map g) = sumNat (L.pts.map (fun a => sumNat (L.pts.map (fun b => g (a, b))))) := by
  show sumNat ((L.pts.flatMap (fun a => L.pts.map (fun b => (a, b)))).map g) = _
  have gen : ∀ ys : List α, sumNat ((ys.flatMap (fun a => L.pts.map (fun b => (a, b)))).map g) =
      sumNat (ys.map (fun a => sumNat (L.pts.map (fun b => g (a, b))))) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      simp only [List.flatMap_cons, List.map_append, sumNat_append, List.map_cons, sumNat_cons, ih,
        List.map_map]
      rfl
  exact gen L.pts

theorem sumInt_prod_self {α : Type} (L : Law α) (g : α × α → Int) :
    sumInt ((L.prod L).pts.map g) = sumInt (L.pts.map (fun a => sumInt (L.pts.map (fun b => g (a, b))))) := by
  show sumInt ((L.pts.flatMap (fun a => L.pts.map (fun b => (a, b)))).map g) = _
  have gen : ∀ ys : List α, sumInt ((ys.flatMap (fun a => L.pts.map (fun b => (a, b)))).map g) =
      sumInt (ys.map (fun a => sumInt (L.pts.map (fun b => g (a, b))))) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      simp only [List.flatMap_cons, List.map_append, sumInt_append, List.map_cons, sumInt_cons, ih,
        List.map_map]
      rfl
  exact gen L.pts

theorem countEq_prod_self_swap {α β : Type} [DecidableEq β] (L : Law α) (F : α × α → β) (v : β) :
    countEq (L.prod L).pts (fun p => F (p.2, p.1)) v = countEq (L.prod L).pts F v := by
  rw [countEq_as_sumNat, countEq_as_sumNat, sumNat_prod_self, sumNat_prod_self]
  exact (sumNat_double_swap L.pts (fun a b => if F (a, b) = v then 1 else 0)).symm

theorem S_prod_self_swap {α β : Type} [DecidableEq β] (M : Nat) (L : Law α) (F : α × α → β) :
    S M (L.prod L) (fun p => F (p.2, p.1)) = S M (L.prod L) F := by
  unfold S
  have h1 : ∀ p : α × α, flog M (L.prod L).pts.length
      (countEq (L.prod L).pts (fun p => F (p.2, p.1)) (F (p.2, p.1))) =
      flog M (L.prod L).pts.length (countEq (L.prod L).pts F (F (p.2, p.1))) := by
    intro p
    rw [countEq_prod_self_swap]
  rw [sumInt_map_congr _ _ _ (fun p _ => h1 p), sumInt_prod_self, sumInt_prod_self]
  exact (sumInt_double_swap L.pts
    (fun a b => FlogW10.flog M (L.prod L).pts.length (countEq (L.prod L).pts F (F (a, b))))).symm

end ExchangeW11
