-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import GibbsW10
import EntropyW10
import H21ConcreteW10
import CopyLemmaW11

namespace MarginalW11

open FlogW10 GibbsW10 EntropyW10 H21ConcreteW10 CopyLemmaW11

theorem sumNat_block_fst {α κ : Type} [DecidableEq κ] (Bp : List α) (k : α → κ) (D : Nat) (x : α)
    (h : α → Nat) (hdvd : countEq Bp k (k x) ∣ D) :
    sumNat ((keyFiberBlock Bp k D x).map (fun p => h p.1)) = D * h x := by
  unfold keyFiberBlock
  have hrep : ∀ (m : Nat) (ys : List (α × α)), (∀ p, p ∈ ys → p.1 = x) →
      sumNat (((List.replicate m ()).flatMap (fun _ => ys)).map (fun p => h p.1)) = m * (ys.length * h x) := by
    intro m ys hys
    have hy : sumNat (ys.map (fun p => h p.1)) = ys.length * h x := by
      induction ys with
      | nil => simp [sumNat]
      | cons y rest ih =>
        simp only [List.map_cons, sumNat_cons, List.length_cons]
        rw [hys y (List.mem_cons_self ..), ih (fun p hp => hys p (List.mem_cons_of_mem y hp))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    induction m with
    | zero => simp [sumNat]
    | succ n ih =>
      simp only [List.replicate_succ, List.flatMap_cons, List.map_append, sumNat_append, ih, hy]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [hrep]
  · rw [List.length_map]
    have hlen : (Bp.filter (fun y => decide (k y = k x))).length = countEq Bp k (k x) := rfl
    rw [hlen, ← Nat.mul_assoc, Nat.div_mul_cancel hdvd]
  · intro p hp
    rcases List.mem_map.mp hp with ⟨y, _, rfl⟩
    rfl

theorem sumNat_condJoin_fst {α κ : Type} [DecidableEq κ] (B : Law α) (k : α → κ) (h : α → Nat) :
    sumNat ((condJoin B k).pts.map (fun p => h p.1)) =
      prodNat B.pts (fun x => countEq B.pts k (k x)) * sumNat (B.pts.map h) := by
  show sumNat ((B.pts.flatMap (keyFiberBlock B.pts k (prodNat B.pts (fun x => countEq B.pts k (k x))))).map
    (fun p => h p.1)) = _
  have gen : ∀ xs : List α, (∀ x, x ∈ xs → countEq B.pts k (k x) ∣ prodNat B.pts (fun x => countEq B.pts k (k x))) →
      sumNat ((xs.flatMap (keyFiberBlock B.pts k (prodNat B.pts (fun x => countEq B.pts k (k x))))).map
        (fun p => h p.1)) = prodNat B.pts (fun x => countEq B.pts k (k x)) * sumNat (xs.map h) := by
    intro xs hxs
    induction xs with
    | nil => simp [sumNat]
    | cons x rest ih =>
      simp only [List.flatMap_cons, List.map_append, sumNat_append, List.map_cons, sumNat_cons]
      rw [sumNat_block_fst B.pts k _ x h (hxs x (List.mem_cons_self ..)),
        ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)), Nat.mul_add]
  exact gen B.pts (fun x hx => dvd_prodNat_of_mem hx)

theorem sumNat_prod_left {α β : Type} (L1 : Law α) (L2 : Law β) (g : α × β → Nat) :
    sumNat ((L1.prod L2).pts.map g) = sumNat (L1.pts.map (fun a => sumNat (L2.pts.map (fun b => g (a, b))))) := by
  show sumNat ((L1.pts.flatMap (fun a => L2.pts.map (fun b => (a, b)))).map g) = _
  have gen : ∀ ys : List α, sumNat ((ys.flatMap (fun a => L2.pts.map (fun b => (a, b)))).map g) =
      sumNat (ys.map (fun a => sumNat (L2.pts.map (fun b => g (a, b))))) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      simp only [List.flatMap_cons, List.map_append, sumNat_append, List.map_cons, sumNat_cons, ih,
        List.map_map]
      rfl
  exact gen L1.pts

theorem countEq_condJoin_prod_fst {α κ γ β : Type} [DecidableEq κ] [DecidableEq β]
    (B : Law α) (k : α → κ) (L : Law γ) (g : α × γ → β) (v : β) :
    countEq ((condJoin B k).prod L).pts (fun t => g (t.1.1, t.2)) v =
      prodNat B.pts (fun x => countEq B.pts k (k x)) * countEq (B.prod L).pts g v := by
  rw [countEq_as_sumNat, countEq_as_sumNat, sumNat_prod_left, sumNat_prod_left]
  exact sumNat_condJoin_fst B k (fun a => sumNat (L.pts.map (fun b => if g (a, b) = v then 1 else 0)))

theorem sumInt_block_fst {α κ : Type} [DecidableEq κ] (Bp : List α) (k : α → κ) (D : Nat) (x : α)
    (h : α → Int) (hdvd : countEq Bp k (k x) ∣ D) :
    sumInt ((keyFiberBlock Bp k D x).map (fun p => h p.1)) = (D : Int) * h x := by
  unfold keyFiberBlock
  have hrep : ∀ (m : Nat) (ys : List (α × α)), (∀ p, p ∈ ys → p.1 = x) →
      sumInt (((List.replicate m ()).flatMap (fun _ => ys)).map (fun p => h p.1)) =
        ((m * ys.length : Nat) : Int) * h x := by
    intro m ys hys
    have hy : sumInt (ys.map (fun p => h p.1)) = (ys.length : Int) * h x := by
      induction ys with
      | nil => simp [sumInt]
      | cons y rest ih =>
        simp only [List.map_cons, sumInt_cons, List.length_cons]
        rw [hys y (List.mem_cons_self ..), ih (fun p hp => hys p (List.mem_cons_of_mem y hp))]
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]
    induction m with
    | zero => simp [sumInt]
    | succ n ih =>
      simp only [List.replicate_succ, List.flatMap_cons, List.map_append, sumInt_append, ih, hy]
      rw [Nat.add_mul, Nat.one_mul, Int.natCast_add, Int.add_mul, Int.add_comm]
  rw [hrep]
  · rw [List.length_map]
    have hlen : (Bp.filter (fun y => decide (k y = k x))).length = countEq Bp k (k x) := rfl
    rw [hlen, Nat.div_mul_cancel hdvd]
  · intro p hp
    rcases List.mem_map.mp hp with ⟨y, _, rfl⟩
    rfl

theorem sumInt_condJoin_fst {α κ : Type} [DecidableEq κ] (B : Law α) (k : α → κ) (h : α → Int) :
    sumInt ((condJoin B k).pts.map (fun p => h p.1)) =
      (prodNat B.pts (fun x => countEq B.pts k (k x)) : Int) * sumInt (B.pts.map h) := by
  show sumInt ((B.pts.flatMap (keyFiberBlock B.pts k (prodNat B.pts (fun x => countEq B.pts k (k x))))).map
    (fun p => h p.1)) = _
  have gen : ∀ xs : List α, (∀ x, x ∈ xs → countEq B.pts k (k x) ∣ prodNat B.pts (fun x => countEq B.pts k (k x))) →
      sumInt ((xs.flatMap (keyFiberBlock B.pts k (prodNat B.pts (fun x => countEq B.pts k (k x))))).map
        (fun p => h p.1)) = (prodNat B.pts (fun x => countEq B.pts k (k x)) : Int) * sumInt (xs.map h) := by
    intro xs hxs
    induction xs with
    | nil => simp [sumInt]
    | cons x rest ih =>
      simp only [List.flatMap_cons, List.map_append, sumInt_append, List.map_cons, sumInt_cons]
      rw [sumInt_block_fst B.pts k _ x h (hxs x (List.mem_cons_self ..)),
        ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)), Int.mul_add]
  exact gen B.pts (fun x hx => dvd_prodNat_of_mem hx)

theorem sumInt_prod_left {α β : Type} (L1 : Law α) (L2 : Law β) (g : α × β → Int) :
    sumInt ((L1.prod L2).pts.map g) = sumInt (L1.pts.map (fun a => sumInt (L2.pts.map (fun b => g (a, b))))) := by
  show sumInt ((L1.pts.flatMap (fun a => L2.pts.map (fun b => (a, b)))).map g) = _
  have gen : ∀ ys : List α, sumInt ((ys.flatMap (fun a => L2.pts.map (fun b => (a, b)))).map g) =
      sumInt (ys.map (fun a => sumInt (L2.pts.map (fun b => g (a, b))))) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      simp only [List.flatMap_cons, List.map_append, sumInt_append, List.map_cons, sumInt_cons, ih,
        List.map_map]
      rfl
  exact gen L1.pts

theorem S_condJoin_prod_fst {α κ γ β : Type} [DecidableEq κ] [DecidableEq β]
    (M : Nat) (B : Law α) (k : α → κ) (L : Law γ) (g : α × γ → β) (hM : 0 < M) :
    S M ((condJoin B k).prod L) (fun t => g (t.1.1, t.2)) =
      (prodNat B.pts (fun x => countEq B.pts k (k x)) : Int) * S M (B.prod L) g := by
  have hD : 0 < prodNat B.pts (fun x => countEq B.pts k (k x)) :=
    prodNat_pos B.pts _ (fun x hx => countEq_pos_of_mem hx)
  have hlen : ((condJoin B k).prod L).pts.length =
      prodNat B.pts (fun x => countEq B.pts k (k x)) * (B.prod L).pts.length := by
    rw [Law.prod_length, Law.prod_length, condJoin_length]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  unfold S
  have hpt : ∀ t, t ∈ ((condJoin B k).prod L).pts →
      flog M ((condJoin B k).prod L).pts.length
        (countEq ((condJoin B k).prod L).pts (fun t => g (t.1.1, t.2)) (g (t.1.1, t.2))) =
      (fun q => flog M (B.prod L).pts.length (countEq (B.prod L).pts g (g q))) (t.1.1, t.2) := by
    intro t ht
    have hc : 0 < countEq (B.prod L).pts g (g (t.1.1, t.2)) := by
      rcases List.mem_flatMap.mp ht with ⟨c, hc, ht2⟩
      rcases List.mem_map.mp ht2 with ⟨x, hx, rfl⟩
      have hc1 : c.1 ∈ B.pts := (condJoin_mem_props B k hc).1
      have : (c.1, x) ∈ (B.prod L).pts :=
        List.mem_flatMap.mpr ⟨c.1, hc1, List.mem_map.mpr ⟨x, hx, rfl⟩⟩
      exact countEq_pos_of_mem this
    show flog M _ _ = flog M _ _
    rw [countEq_condJoin_prod_fst, hlen]
    exact flog_scale_eq M _ _ _ hM (B.prod L).hpos hc hD
  rw [sumInt_map_congr _ _ _ hpt]
  show sumInt (((condJoin B k).pts.flatMap (fun c => L.pts.map (fun x => (c, x)))).map
    (fun t => (fun q => flog M (B.prod L).pts.length (countEq (B.prod L).pts g (g q))) (t.1.1, t.2))) = _
  have e1 := sumInt_prod_left (condJoin B k) L
    (fun t => (fun q => flog M (B.prod L).pts.length (countEq (B.prod L).pts g (g q))) (t.1.1, t.2))
  rw [show ((condJoin B k).pts.flatMap (fun c => L.pts.map (fun x => (c, x)))) = ((condJoin B k).prod L).pts from rfl, e1]
  rw [sumInt_condJoin_fst B k (fun a => sumInt (L.pts.map (fun b =>
    (fun q => flog M (B.prod L).pts.length (countEq (B.prod L).pts g (g q))) (a, b))))]
  rw [← sumInt_prod_left B L (fun q => flog M (B.prod L).pts.length (countEq (B.prod L).pts g (g q)))]

end MarginalW11
