-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import H21ConcreteW10
import LimitOrderW11

namespace ShannonLimitW11

open FlogW10 GibbsW10 EntropyW10 FarkasTransferW10 H21ConcreteW10 LimitOrderW11

theorem S_regular {α β : Type} [DecidableEq β] (L : Law α) (f : α → β) :
    Regular (fun M => S M L f) 1 L.pts.length := by
  intro M N hM hN
  have c1 := (cauchy_band N M L f hN hM).1
  have c2 := (cauchy_band M N L f hM hN).2
  rw [Nat.mul_comm N M] at c1
  have e1 : (((M - 1 : Nat) : Int)) = (M : Int) - 1 := by omega
  rw [e1, Int.sub_mul, Int.one_mul] at c2
  have hWN : 0 ≤ (L.pts.length : Int) * (N : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hW : 0 ≤ (L.pts.length : Int) := Int.natCast_nonneg _
  show (N : Int) * S M L f - (M : Int) * S N L f ≤
    ((1 : Nat) : Int) * (L.pts.length : Int) * ((M : Int) + (N : Int))
  rw [Int.natCast_one, Int.one_mul, Int.mul_add, Int.mul_comm (L.pts.length : Int) (M : Int)]
  omega

theorem S_regular_smul {α β : Type} [DecidableEq β] (c : Nat) (L : Law α) (f : α → β) :
    Regular (fun M => (c : Int) * S M L f) c L.pts.length := by
  have r := regular_smul c (fun M => S M L f) 1 L.pts.length (S_regular L f)
  rw [Nat.mul_one] at r
  exact r

theorem S_regular_negsmul {α β : Type} [DecidableEq β] (c : Nat) (L : Law α) (f : α → β) :
    Regular (fun M => - ((c : Int) * S M L f)) c L.pts.length :=
  regular_neg _ c L.pts.length (S_regular_smul c L f)

theorem limit_chain_rule {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (L : Law α) (f : α → β) (g : α → γ) :
    LimEq (fun M => S M L (fun a => (f a, g a))) (fun M => S M L f + Scond M L f g) L.pts.length := by
  constructor
  · apply limLe_of_band _ _ 1
    intro M hM
    have := (chain_band M L f g hM).2
    rw [Int.natCast_one, Int.one_mul]
    exact this
  · apply limLe_of_le
    intro M hM
    exact (chain_band M L f g hM).1

theorem limit_submodularity {α β γ δ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (L : Law α) (f : α → β) (g : α → γ) (h : α → δ) :
    LimLe (fun M => S M L (fun a => (f a, g a, h a)) + S M L g)
      (fun M => S M L (fun a => (f a, g a)) + S M L (fun a => (g a, h a))) L.pts.length := by
  apply limLe_of_band _ _ 2
  intro M hM
  exact submod_band M L f g h hM

theorem limit_subadditivity {α β δ : Type} [DecidableEq β] [DecidableEq δ]
    (L : Law α) (f : α → β) (h : α → δ) :
    LimLe (fun M => S M L (fun a => (f a, h a))) (fun M => S M L f + S M L h) L.pts.length := by
  apply limLe_of_band _ _ 2
  intro M hM
  exact S_subadd_band M L f h hM

theorem limit_nonneg {α β : Type} [DecidableEq β] (L : Law α) (f : α → β) :
    LimLe (fun _ => 0) (fun M => S M L f) L.pts.length := by
  apply limLe_of_le
  intro M hM
  exact S_nonneg M L f hM

theorem limit_data_processing_det {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (L : Law α) (f : α → β) (φ : β → γ) :
    LimLe (fun M => S M L (fun a => φ (f a))) (fun M => S M L f) L.pts.length := by
  apply limLe_of_le
  intro M hM
  have h1 := S_mono_pair M L (fun a => φ (f a)) f hM
  have h2 : S M L (fun a => (φ (f a), f a)) = S M L f :=
    S_eq_of_iff M L _ _ (fun _ _ _ _ =>
      ⟨fun heq => (Prod.mk.inj heq).2, fun heq => Prod.ext (congrArg φ heq) heq⟩)
  rw [h2] at h1
  exact h1

theorem limit_data_processing_mutual {α β γ δ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (L : Law α) (x : α → β) (y : α → γ) (φ : γ → δ) :
    LimLe (fun M => S M L (fun a => (x a, y a)) + S M L (fun a => φ (y a)))
      (fun M => S M L (fun a => (x a, φ (y a))) + S M L y) L.pts.length := by
  apply limLe_of_band _ _ 2
  intro M hM
  have hs := submod_band M L x (fun a => φ (y a)) y hM
  have h1 : S M L (fun a => (x a, φ (y a), y a)) = S M L (fun a => (x a, y a)) :=
    S_eq_of_iff M L _ _ (fun _ _ _ _ =>
      ⟨fun heq => Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).2,
       fun heq => Prod.ext (Prod.mk.inj heq).1
         (Prod.ext (congrArg φ (Prod.mk.inj heq).2) (Prod.mk.inj heq).2)⟩)
  have h2 : S M L (fun a => (φ (y a), y a)) = S M L y :=
    S_eq_of_iff M L _ _ (fun _ _ _ _ =>
      ⟨fun heq => (Prod.mk.inj heq).2, fun heq => Prod.ext (congrArg φ heq) heq⟩)
  rw [h1, h2] at hs
  exact hs

theorem ab_add_left_cancel {G : Type} [grp : AbelianGroup G] {a b c : G}
    (h : grp.add a b = grp.add a c) : b = c := by
  have hn : ∀ x : G, grp.add (grp.neg a) (grp.add a x) = x := by
    intro x
    rw [← grp.add_assoc, grp.add_comm (grp.neg a) a, grp.add_neg, grp.zero_add]
  rw [← hn b, h, hn c]

theorem ab_neg_inj {G : Type} [grp : AbelianGroup G] {a b : G}
    (h : grp.neg a = grp.neg b) : a = b := by
  have h1 : grp.add (grp.neg a) a = grp.add (grp.neg a) b := by
    rw [grp.add_comm (grp.neg a) a, grp.add_neg, h, grp.add_comm (grp.neg b) b, grp.add_neg]
  exact ab_add_left_cancel h1

theorem ab_sub_add_sub {G : Type} [grp : AbelianGroup G] (x y z : G) :
    grp.add (grp.add x (grp.neg y)) (grp.add y (grp.neg z)) = grp.add x (grp.neg z) := by
  rw [grp.add_assoc, ← grp.add_assoc (grp.neg y) y, grp.add_comm (grp.neg y) y, grp.add_neg,
    grp.zero_add]

theorem ruzsa_triangle_band {G : Type} [DecidableEq G] [grp : AbelianGroup G]
    (M : Nat) (Lxz : Law (G × G)) (Ly : Law G) (hM : 0 < M) :
    let J := Lxz.prod Ly
    S M J (fun t => grp.add t.1.1 (grp.neg t.1.2)) + S M J (fun t => t.2) ≤
      S M J (fun t => grp.add t.1.1 (grp.neg t.2)) + S M J (fun t => grp.add t.2 (grp.neg t.1.2)) +
        4 * (J.pts.length : Int) := by
  intro J
  let P : (G × G) × G → G × G := fun t => (grp.add t.1.1 (grp.neg t.2), grp.add t.2 (grp.neg t.1.2))
  let R : (G × G) × G → G := fun t => grp.add t.1.1 (grp.neg t.1.2)
  let Q : (G × G) × G → G × G := fun t => t.1
  have hsub := submod_band M J P R Q hM
  have hPR : S M J (fun t => (P t, R t)) = S M J P :=
    S_eq_of_iff M J _ _ (fun a b _ _ =>
      ⟨fun heq => (Prod.mk.inj heq).1,
       fun heq => by
         refine Prod.ext heq ?_
         have h1 := (Prod.mk.inj heq).1
         have h2 := (Prod.mk.inj heq).2
         show grp.add b.1.1 (grp.neg b.1.2) = grp.add a.1.1 (grp.neg a.1.2)
         rw [← ab_sub_add_sub b.1.1 b.2 b.1.2, ← ab_sub_add_sub a.1.1 a.2 a.1.2]
         rw [h1, h2]⟩)
  have hRQ : S M J (fun t => (R t, Q t)) = S M J Q :=
    S_eq_of_iff M J _ _ (fun a b _ _ =>
      ⟨fun heq => (Prod.mk.inj heq).2,
       fun heq => by
         refine Prod.ext ?_ heq
         show grp.add b.1.1 (grp.neg b.1.2) = grp.add a.1.1 (grp.neg a.1.2)
         have hq : b.1 = a.1 := heq
         rw [hq]⟩)
  have hPRQ : S M J (fun t => (P t, R t, Q t)) = S M J (fun t => (t.1, t.2)) :=
    S_eq_of_iff M J _ _ (fun a b _ _ =>
      ⟨fun heq => by
         have hq : b.1 = a.1 := (Prod.mk.inj (Prod.mk.inj heq).2).2
         have hp := (Prod.mk.inj (Prod.mk.inj heq).1).1
         have hx : b.1.1 = a.1.1 := congrArg Prod.fst hq
         rw [hx] at hp
         have hy : b.2 = a.2 := ab_neg_inj (ab_add_left_cancel hp)
         exact Prod.ext hq hy,
       fun heq => by
         have hq : b.1 = a.1 := (Prod.mk.inj heq).1
         have hy : b.2 = a.2 := (Prod.mk.inj heq).2
         have hb : b = a := Prod.ext hq hy
         rw [hb]⟩)
  rw [hPR, hRQ, hPRQ] at hsub
  have hind := (S_prod_pair_band M Lxz Ly (fun q => q) (fun y => y) hM).1
  change S M J Q + S M J (fun t => t.2) ≤ S M J (fun t => (t.1, t.2)) at hind
  have hP := S_subadd_band M J (fun t => grp.add t.1.1 (grp.neg t.2))
    (fun t => grp.add t.2 (grp.neg t.1.2)) hM
  change S M J P ≤ _ at hP
  change S M J R + S M J (fun t => t.2) ≤ _
  omega

theorem limit_ruzsa_triangle {G : Type} [DecidableEq G] [grp : AbelianGroup G]
    (Lxz : Law (G × G)) (Ly : Law G) :
    LimLe (fun M => S M (Lxz.prod Ly) (fun t => grp.add t.1.1 (grp.neg t.1.2)) +
        S M (Lxz.prod Ly) (fun t => t.2))
      (fun M => S M (Lxz.prod Ly) (fun t => grp.add t.1.1 (grp.neg t.2)) +
        S M (Lxz.prod Ly) (fun t => grp.add t.2 (grp.neg t.1.2)))
      (Lxz.prod Ly).pts.length := by
  apply limLe_of_band _ _ 4
  intro M hM
  exact ruzsa_triangle_band M Lxz Ly hM

theorem limit_ruzsa_distance_triangle {G : Type} [DecidableEq G] [grp : AbelianGroup G]
    (L1 L2 L3 : Law G) :
    let J := (L1.prod L3).prod L2
    LimLe
      (fun M => 2 * S M J (fun t => grp.add t.1.1 (grp.neg t.1.2)) - S M J (fun t => t.1.1) -
        S M J (fun t => t.1.2))
      (fun M => (2 * S M J (fun t => grp.add t.1.1 (grp.neg t.2)) - S M J (fun t => t.1.1) -
          S M J (fun t => t.2)) +
        (2 * S M J (fun t => grp.add t.2 (grp.neg t.1.2)) - S M J (fun t => t.2) -
          S M J (fun t => t.1.2)))
      J.pts.length := by
  intro J
  apply limLe_of_band _ _ 8
  intro M hM
  have h := ruzsa_triangle_band M (L1.prod L3) L2 hM
  change S M J (fun t => grp.add t.1.1 (grp.neg t.1.2)) + S M J (fun t => t.2) ≤
      S M J (fun t => grp.add t.1.1 (grp.neg t.2)) + S M J (fun t => grp.add t.2 (grp.neg t.1.2)) +
        4 * (J.pts.length : Int) at h
  show _ ≤ _ + ((8 : Nat) : Int) * (J.pts.length : Int)
  have e : ((8 : Nat) : Int) = 8 := rfl
  rw [e]
  omega

theorem limit_H2_1 {G H : Type} [DecidableEq G] [DecidableEq H]
    [gG : AbelianGroup G] [gH : AbelianGroup H]
    (π : G → H) (hπ : ∀ a b, π (gG.add a b) = gH.add (π a) (π b)) (L : Law G) :
    LimLe
      (fun M => S M (h21Join L π) (fun t => (gG.add t.1.1 t.1.2, π t.1.1)) -
        S M (h21Join L π) (fun t => t.1.1))
      (fun M => 2 * ((S M (h21Join L π) (fun t => gG.add t.1.1 t.2) - S M (h21Join L π) (fun t => t.1.1)) -
        (S M (h21Join L π) (fun t => π (gG.add t.1.1 t.2)) - S M (h21Join L π) (fun t => π t.1.1))))
      (h21Join L π).pts.length := by
  apply limLe_of_band _ _ 14
  intro M hM
  exact concrete_theorem_H2_1_genuine_on_Law π hπ M L hM

theorem H2_1_band_eight {G H : Type} [DecidableEq G] [DecidableEq H]
    [gG : AbelianGroup G] [gH : AbelianGroup H]
    (π : G → H) (hπ : ∀ a b, π (gG.add a b) = gH.add (π a) (π b)) (L : Law G)
    (M : Nat) (hM : 0 < M) :
    S M (h21Join L π) (fun t => (gG.add t.1.1 t.1.2, π t.1.1)) - S M (h21Join L π) (fun t => t.1.1) ≤
      2 * ((S M (h21Join L π) (fun t => gG.add t.1.1 t.2) - S M (h21Join L π) (fun t => t.1.1)) -
        (S M (h21Join L π) (fun t => π (gG.add t.1.1 t.2)) - S M (h21Join L π) (fun t => π t.1.1))) +
      8 * ((h21Join L π).pts.length : Int) := by
  let J := h21Join L π
  let a : Nat → Int := fun M => S M J (fun t => (gG.add t.1.1 t.1.2, π t.1.1))
  let b : Nat → Int := fun M => S M J (fun t => t.1.1)
  let c : Nat → Int := fun M => S M J (fun t => gG.add t.1.1 t.2)
  let d : Nat → Int := fun M => S M J (fun t => π (gG.add t.1.1 t.2))
  let e : Nat → Int := fun M => S M J (fun t => π t.1.1)
  have hreg : Regular (fun M => (a M + b M) + (- ((2 : Nat) * c M) + ((2 : Nat) * d M + - ((2 : Nat) * e M))))
      ((1 + 1) + (2 + (2 + 2))) J.pts.length :=
    regular_add _ _ _ _ _ (regular_add _ _ _ _ _ (S_regular J _) (S_regular J _))
      (regular_add _ _ _ _ _ (S_regular_negsmul 2 J _)
        (regular_add _ _ _ _ _ (S_regular_smul 2 J _) (S_regular_negsmul 2 J _)))
  have hL : LimNonpos (fun M => (a M + b M) + (- ((2 : Nat) * c M) + ((2 : Nat) * d M + - ((2 : Nat) * e M))))
      J.pts.length :=
    limNonpos_mono _ _ _ (fun M => by
        show (a M + b M) + (- ((2 : Nat) * c M) + ((2 : Nat) * d M + - ((2 : Nat) * e M))) ≤
          (a M - b M) - 2 * ((c M - b M) - (d M - e M))
        have e2 : ((2 : Nat) : Int) = 2 := rfl
        rw [e2]
        omega)
      (limit_H2_1 π hπ L)
  have hb := limNonpos_imp_bishop _ _ _ hreg hL M hM
  change (a M + b M) + (- ((2 : Nat) * c M) + ((2 : Nat) * d M + - ((2 : Nat) * e M))) ≤
    (((1 + 1) + (2 + (2 + 2)) : Nat) : Int) * (J.pts.length : Int) at hb
  have e2 : ((2 : Nat) : Int) = 2 := rfl
  have e8 : (((1 + 1) + (2 + (2 + 2)) : Nat) : Int) = 8 := rfl
  rw [e2, e8] at hb
  show a M - b M ≤ 2 * ((c M - b M) - (d M - e M)) + 8 * (J.pts.length : Int)
  omega

theorem limit_lemma_H2_1 {G : Type} [DecidableEq G] [grp : AbelianGroup G] (LU LV : Law G) :
    LimLe
      (fun M => S M ((LU.prod LU).prod LV) (fun t => grp.add t.1.1 t.1.2) +
        S M ((LU.prod LU).prod LV) (fun t => t.2))
      (fun M => 2 * S M ((LU.prod LU).prod LV) (fun t => grp.add t.1.1 t.2))
      ((LU.prod LU).prod LV).pts.length := by
  apply limLe_of_band _ _ 8
  intro M hM
  exact concrete_lemma_H2_1_on_Law M LU LV hM

theorem limit_C2A_nonabelian {G : Type} [DecidableEq G] [grp : NonAbelianGroup G] (L : Law G) :
    LimLe
      (fun M => S M (condSelfJoin L) (fun r => (grp.mul (grp.inv r.2.1) r.1.1, grp.mul r.1.1 r.1.2)) -
        2 * S M (condSelfJoin L) (fun r => r.1.1))
      (fun M => 2 * (S M (condSelfJoin L) (fun r => grp.mul r.1.1 r.1.2) -
        S M (condSelfJoin L) (fun r => r.1.1)))
      (condSelfJoin L).pts.length := by
  apply limLe_of_band _ _ 9
  intro M hM
  exact concrete_C2A_nonabelian_on_Law M L hM

theorem C2A_band_three {G : Type} [DecidableEq G] [grp : NonAbelianGroup G] (L : Law G)
    (M : Nat) (hM : 0 < M) :
    S M (condSelfJoin L) (fun r => (grp.mul (grp.inv r.2.1) r.1.1, grp.mul r.1.1 r.1.2)) ≤
      2 * S M (condSelfJoin L) (fun r => grp.mul r.1.1 r.1.2) +
      3 * ((condSelfJoin L).pts.length : Int) := by
  let J := condSelfJoin L
  let a : Nat → Int := fun M => S M J (fun r => (grp.mul (grp.inv r.2.1) r.1.1, grp.mul r.1.1 r.1.2))
  let x : Nat → Int := fun M => S M J (fun r => r.1.1)
  let s : Nat → Int := fun M => S M J (fun r => grp.mul r.1.1 r.1.2)
  have hreg : Regular (fun M => a M + - ((2 : Nat) * s M)) (1 + 2) J.pts.length :=
    regular_add _ _ _ _ _ (S_regular J _) (S_regular_negsmul 2 J _)
  have hL : LimNonpos (fun M => a M + - ((2 : Nat) * s M)) J.pts.length :=
    limNonpos_mono _ _ _ (fun M => by
        show a M + - ((2 : Nat) * s M) ≤ (a M - 2 * x M) - 2 * (s M - x M)
        have e2 : ((2 : Nat) : Int) = 2 := rfl
        rw [e2]
        omega)
      (limit_C2A_nonabelian L)
  have hb := limNonpos_imp_bishop _ _ _ hreg hL M hM
  have e2 : ((2 : Nat) : Int) = 2 := rfl
  have e3 : ((1 + 2 : Nat) : Int) = 3 := rfl
  change a M + - (((2 : Nat) : Int) * s M) ≤ ((1 + 2 : Nat) : Int) * (J.pts.length : Int) at hb
  rw [e2, e3] at hb
  show a M ≤ 2 * s M + 3 * (J.pts.length : Int)
  omega

theorem lemma_H2_1_band_four {G : Type} [DecidableEq G] [grp : AbelianGroup G] (LU LV : Law G)
    (M : Nat) (hM : 0 < M) :
    S M ((LU.prod LU).prod LV) (fun t => grp.add t.1.1 t.1.2) +
        S M ((LU.prod LU).prod LV) (fun t => t.2) ≤
      2 * S M ((LU.prod LU).prod LV) (fun t => grp.add t.1.1 t.2) +
        4 * (((LU.prod LU).prod LV).pts.length : Int) := by
  let J := (LU.prod LU).prod LV
  let u : Nat → Int := fun M => S M J (fun t => grp.add t.1.1 t.1.2)
  let v : Nat → Int := fun M => S M J (fun t => t.2)
  let w : Nat → Int := fun M => S M J (fun t => grp.add t.1.1 t.2)
  have hreg : Regular (fun M => (u M + v M) + - ((2 : Nat) * w M)) ((1 + 1) + 2) J.pts.length :=
    regular_add _ _ _ _ _ (regular_add _ _ _ _ _ (S_regular J _) (S_regular J _))
      (S_regular_negsmul 2 J _)
  have hL : LimNonpos (fun M => (u M + v M) + - ((2 : Nat) * w M)) J.pts.length :=
    limNonpos_mono _ _ _ (fun M => by
        show (u M + v M) + - ((2 : Nat) * w M) ≤ (u M + v M) - 2 * w M
        have e2 : ((2 : Nat) : Int) = 2 := rfl
        rw [e2]
        omega)
      (limit_lemma_H2_1 LU LV)
  have hb := limNonpos_imp_bishop _ _ _ hreg hL M hM
  have e2 : ((2 : Nat) : Int) = 2 := rfl
  have e4 : (((1 + 1) + 2 : Nat) : Int) = 4 := rfl
  change (u M + v M) + - (((2 : Nat) : Int) * w M) ≤ (((1 + 1) + 2 : Nat) : Int) * (J.pts.length : Int) at hb
  rw [e2, e4] at hb
  show u M + v M ≤ 2 * w M + 4 * (J.pts.length : Int)
  omega

end ShannonLimitW11
