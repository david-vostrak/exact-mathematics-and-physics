-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import GibbsW10
import EntropyW10
import LimitOrderW11
import ShannonLimitW11

namespace SemanticsW11

open FlogW10 GibbsW10 EntropyW10 LimitOrderW11 ShannonLimitW11

theorem prodNat_pow {α : Type} (xs : List α) (g : α → Nat) (M : Nat) :
    prodNat xs (fun a => g a ^ M) = prodNat xs g ^ M := by
  induction xs with
  | nil => show 1 = 1 ^ M; rw [Nat.one_pow]
  | cons x rest ih =>
    simp only [prodNat, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, Nat.mul_pow]

theorem sandwich_le_list {α : Type} (M W : Nat) (cnt : α → Nat) (xs : List α)
    (hM : 0 < M) (hW : 0 < W) (hc : ∀ a, a ∈ xs → 0 < cnt a) :
    Pow2Le (sumInt (xs.map (fun a => flog M W (cnt a)))) (prodNat xs (fun a => cnt a ^ M))
      (prodNat xs (fun _ => W ^ M)) := by
  induction xs with
  | nil => show 2 ^ 0 * 1 ≤ 1; decide
  | cons x rest ih =>
    have hx := (flog_spec M W (cnt x) hM hW (hc x (List.mem_cons_self ..))).1
    have hr := ih (fun a ha => hc a (List.mem_cons_of_mem x ha))
    have h := pow2Le_mul hx hr
    simp only [List.map_cons, sumInt_cons, prodNat, List.prod_cons] at h ⊢
    exact h

theorem sandwich_gt_list {α : Type} (M W : Nat) (cnt : α → Nat) (x : α) (xs : List α)
    (hM : 0 < M) (hW : 0 < W) (hc : ∀ a, a ∈ x :: xs → 0 < cnt a) :
    Pow2Gt (sumInt ((x :: xs).map (fun a => flog M W (cnt a) + 1))) (prodNat (x :: xs) (fun a => cnt a ^ M))
      (prodNat (x :: xs) (fun _ => W ^ M)) := by
  induction xs generalizing x with
  | nil =>
    have hx := (flog_spec M W (cnt x) hM hW (hc x (List.mem_cons_self ..))).2
    simp only [List.map_cons, List.map_nil, sumInt_cons, sumInt_nil, Int.add_zero, prodNat,
      List.prod_cons, List.prod_nil, Nat.mul_one]
    exact hx
  | cons y rest ih =>
    have hx := (flog_spec M W (cnt x) hM hW (hc x (List.mem_cons_self ..))).2
    have hr := ih y (fun a ha => hc a (List.mem_cons_of_mem x ha))
    have h := pow2Gt_mul hx hr
    simp only [List.map_cons, sumInt_cons, prodNat, List.prod_cons] at h ⊢
    exact h

theorem S_sandwich {α β : Type} [DecidableEq β] (M : Nat) (L : Law α) (f : α → β) (hM : 0 < M) :
    Pow2Le (S M L f) (prodNat L.pts (fun a => countEq L.pts f (f a)) ^ M)
        ((L.pts.length ^ M) ^ L.pts.length) ∧
    Pow2Gt (S M L f + (L.pts.length : Int)) (prodNat L.pts (fun a => countEq L.pts f (f a)) ^ M)
        ((L.pts.length ^ M) ^ L.pts.length) := by
  have hc : ∀ a, a ∈ L.pts → 0 < countEq L.pts f (f a) := fun a ha => countEq_pos_of_mem ha
  have hconst : prodNat L.pts (fun _ => L.pts.length ^ M) = (L.pts.length ^ M) ^ L.pts.length := by
    have : ∀ (ys : List α) (c : Nat), prodNat ys (fun _ => c) = c ^ ys.length := by
      intro ys c
      induction ys with
      | nil => rfl
      | cons y rest ih =>
        simp only [prodNat, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
        rw [ih, Nat.pow_succ, Nat.mul_comm]
    exact this L.pts _
  constructor
  · have h := sandwich_le_list M L.pts.length (fun a => countEq L.pts f (f a)) L.pts hM L.hpos hc
    rw [prodNat_pow, hconst] at h
    exact h
  · obtain ⟨x, xs, hp⟩ : ∃ x xs, L.pts = x :: xs := by
      cases h : L.pts with
      | nil =>
        have h0 := L.hpos
        rw [h] at h0
        exact absurd h0 (Nat.lt_irrefl 0)
      | cons x xs => exact ⟨x, xs, rfl⟩
    have h := sandwich_gt_list M L.pts.length (fun a => countEq L.pts f (f a)) x xs hM L.hpos
      (fun a ha => hc a (by rw [hp]; exact ha))
    rw [← hp, prodNat_pow, hconst] at h
    have hsum : sumInt (L.pts.map (fun a => flog M L.pts.length (countEq L.pts f (f a)) + 1)) =
        S M L f + (L.pts.length : Int) := by
      unfold S
      rw [sumInt_map_add, sumInt_map_const, Int.mul_one]
    rw [hsum] at h
    exact h

theorem S_nat_form {α β : Type} [DecidableEq β] (M : Nat) (L : Law α) (f : α → β) (hM : 0 < M) :
    ∃ s : Nat, S M L f = (s : Int) ∧
      2 ^ s * prodNat L.pts (fun a => countEq L.pts f (f a)) ^ M ≤ (L.pts.length ^ M) ^ L.pts.length ∧
      (L.pts.length ^ M) ^ L.pts.length < 2 ^ (s + L.pts.length) * prodNat L.pts (fun a => countEq L.pts f (f a)) ^ M := by
  have h0 := S_nonneg M L f hM
  refine ⟨(S M L f).toNat, (Int.toNat_of_nonneg h0).symm, ?_, ?_⟩
  · have h := (S_sandwich M L f hM).1
    rw [← Int.toNat_of_nonneg h0] at h
    exact h
  · have h := (S_sandwich M L f hM).2
    have e : S M L f + (L.pts.length : Int) = (((S M L f).toNat + L.pts.length : Nat) : Int) := by
      rw [Int.natCast_add, Int.toNat_of_nonneg h0]
    rw [e] at h
    exact h

theorem bernoulli_aux (C n : Nat) : C ^ n * (C + n) ≤ C * (C + 1) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero, Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl C
  | succ k ih =>
    have h1 : C * (C ^ k * (C + k)) ≤ C * (C * (C + 1) ^ k) := Nat.mul_le_mul_left C ih
    have h2 : C ^ k * C ≤ C * (C + 1) ^ k := by
      have hk : C ^ k ≤ (C + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ C) k
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left C hk
    have eL : C ^ (k + 1) * (C + (k + 1)) = C * (C ^ k * (C + k)) + C ^ k * C := by
      rw [Nat.pow_succ]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      omega
    have eR : C * (C + 1) ^ (k + 1) = C * (C * (C + 1) ^ k) + C * (C + 1) ^ k := by
      rw [Nat.pow_succ]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm]
    rw [eL, eR]
    exact Nat.add_le_add h1 h2

theorem bernoulli_two (C : Nat) (hC : 0 < C) : 2 * C ^ C ≤ (C + 1) ^ C := by
  have h := bernoulli_aux C C
  have e : C ^ C * (C + C) = C * (2 * C ^ C) := by
    rw [← Nat.two_mul C, Nat.mul_comm (C ^ C) (2 * C), Nat.mul_assoc, Nat.mul_left_comm C 2 (C ^ C)]
  rw [e] at h
  exact Nat.le_of_mul_le_mul_left h hC

theorem pow_gap (Cf Cg W : Nat) (hCf : 0 < Cf) (hlt : Cf < Cg) :
    2 ^ (3 * W) * Cf ^ (Cf * (3 * W)) ≤ Cg ^ (Cf * (3 * W)) := by
  have hb := bernoulli_two Cf hCf
  have h1 : (2 * Cf ^ Cf) ^ (3 * W) ≤ ((Cf + 1) ^ Cf) ^ (3 * W) := Nat.pow_le_pow_left hb _
  have h2 : ((Cf + 1) ^ Cf) ^ (3 * W) ≤ (Cg ^ Cf) ^ (3 * W) :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_left hlt Cf) _
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
  exact Nat.le_trans h1 h2

theorem lt_of_mul_lt_mul_right_cf {a b c : Nat} (h : a * c < b * c) : a < b := by
  rcases Nat.lt_or_ge a b with hab | hba
  · exact hab
  · exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right c hba)) (Nat.lt_irrefl _)

theorem lt_of_two_pow_lt_cf {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  rcases Nat.lt_or_ge a b with hab | hba
  · exact hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have h1 : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
    have h2 : 2 ^ b ≤ 2 ^ (b + d) := by
      rw [Nat.pow_add]
      calc 2 ^ b = 2 ^ b * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ b * 2 ^ d := Nat.mul_le_mul_left _ h1
    exact absurd (Nat.lt_of_lt_of_le h h2) (Nat.lt_irrefl _)

theorem limLe_entropy_iff_counts {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (L : Law α) (f : α → β) (g : α → γ) :
    LimLe (fun M => S M L f) (fun M => S M L g) L.pts.length ↔
      prodNat L.pts (fun a => countEq L.pts g (g a)) ≤ prodNat L.pts (fun a => countEq L.pts f (f a)) := by
  have hW := L.hpos
  have hCf : 0 < prodNat L.pts (fun a => countEq L.pts f (f a)) :=
    prodNat_pos L.pts _ (fun a ha => countEq_pos_of_mem ha)
  have hCg : 0 < prodNat L.pts (fun a => countEq L.pts g (g a)) :=
    prodNat_pos L.pts _ (fun a ha => countEq_pos_of_mem ha)
  generalize hCfd : prodNat L.pts (fun a => countEq L.pts f (f a)) = Cf at hCf
  generalize hCgd : prodNat L.pts (fun a => countEq L.pts g (g a)) = Cg at hCg
  constructor
  · intro hL
    rcases Nat.lt_or_ge Cf Cg with hlt | hge
    · exfalso
      have hreg : Regular (fun M => S M L f - S M L g) (1 + 1) L.pts.length := by
        have r := regular_add _ _ 1 1 L.pts.length (S_regular L f) (regular_neg _ 1 L.pts.length (S_regular L g))
        intro M N hM hN
        have := r M N hM hN
        show (N : Int) * (S M L f - S M L g) - (M : Int) * (S N L f - S N L g) ≤ _
        simp only [Int.sub_eq_add_neg] at this ⊢
        exact this
      have hMpos : 0 < Cf * (3 * L.pts.length) := Nat.mul_pos hCf (Nat.mul_pos (by decide) hW)
      apply not_limNonpos_of_witness _ (1 + 1) L.pts.length (Cf * (3 * L.pts.length)) hreg hMpos _ hL
      obtain ⟨sf, hsf, _, hf2⟩ := S_nat_form (Cf * (3 * L.pts.length)) L f hMpos
      obtain ⟨sg, hsg, hg1, _⟩ := S_nat_form (Cf * (3 * L.pts.length)) L g hMpos
      rw [hCfd] at hf2
      rw [hCgd] at hg1
      have hgap := pow_gap Cf Cg L.pts.length hCf hlt
      generalize hV : (L.pts.length ^ (Cf * (3 * L.pts.length))) ^ L.pts.length = V at hf2 hg1
      generalize hPf : Cf ^ (Cf * (3 * L.pts.length)) = Pf at hf2 hgap
      generalize hPg : Cg ^ (Cf * (3 * L.pts.length)) = Pg at hg1 hgap
      have hPfpos : 0 < Pf := by rw [← hPf]; exact Nat.pow_pos hCf
      have k1 : 2 ^ sg * (2 ^ (3 * L.pts.length) * Pf) ≤ 2 ^ sg * Pg := Nat.mul_le_mul_left _ hgap
      have k2 : 2 ^ (sg + 3 * L.pts.length) * Pf < 2 ^ (sf + L.pts.length) * Pf := by
        rw [Nat.pow_add, Nat.mul_assoc]
        exact Nat.lt_of_le_of_lt (Nat.le_trans k1 hg1) hf2
      have k3 : 2 ^ (sg + 3 * L.pts.length) < 2 ^ (sf + L.pts.length) := lt_of_mul_lt_mul_right_cf k2
      have k4 : sg + 3 * L.pts.length < sf + L.pts.length := lt_of_two_pow_lt_cf k3
      show (((1 + 1 : Nat) : Int)) * (L.pts.length : Int) < S _ L f - S _ L g
      rw [hsf, hsg]
      have e2 : ((1 + 1 : Nat) : Int) = 2 := rfl
      rw [e2]
      omega
    · exact hge
  · intro hle
    apply limLe_of_band _ _ 1 L.pts.length
    intro M hM
    obtain ⟨sf, hsf, hf1, _⟩ := S_nat_form M L f hM
    obtain ⟨sg, hsg, _, hg2⟩ := S_nat_form M L g hM
    rw [hCfd] at hf1
    rw [hCgd] at hg2
    have hP : Cg ^ M ≤ Cf ^ M := Nat.pow_le_pow_left hle M
    have k1 : 2 ^ sf * Cf ^ M < 2 ^ (sg + L.pts.length) * Cf ^ M :=
      Nat.lt_of_le_of_lt hf1 (Nat.lt_of_lt_of_le hg2 (Nat.mul_le_mul_left _ hP))
    have k2 : 2 ^ sf < 2 ^ (sg + L.pts.length) := lt_of_mul_lt_mul_right_cf k1
    have k3 : sf < sg + L.pts.length := lt_of_two_pow_lt_cf k2
    rw [hsf, hsg, Int.natCast_one, Int.one_mul]
    omega

instance limLe_entropy_decidable {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (L : Law α) (f : α → β) (g : α → γ) :
    Decidable (LimLe (fun M => S M L f) (fun M => S M L g) L.pts.length) :=
  decidable_of_iff _ (limLe_entropy_iff_counts L f g).symm

def demoLaw : Law Nat := ⟨[0, 1, 2, 2], by decide⟩

theorem demo_parity_le_value : LimLe (fun M => S M demoLaw (fun x => x % 2)) (fun M => S M demoLaw id) 4 :=
  (limLe_entropy_iff_counts demoLaw (fun x => x % 2) id).mpr (by decide)

theorem demo_value_not_le_parity : ¬ LimLe (fun M => S M demoLaw id) (fun M => S M demoLaw (fun x => x % 2)) 4 :=
  fun h => absurd ((limLe_entropy_iff_counts demoLaw id (fun x => x % 2)).mp h) (by decide)

end SemanticsW11
