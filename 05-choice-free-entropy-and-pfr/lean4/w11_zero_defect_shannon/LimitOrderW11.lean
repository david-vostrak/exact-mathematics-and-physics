-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
namespace LimitOrderW11

def LimNonpos (h : Nat → Int) (W : Nat) : Prop :=
  ∀ K : Nat, 0 < K → ∃ M0 : Nat, ∀ M : Nat, M0 ≤ M → (K : Int) * h M ≤ (M : Int) * (W : Int)

def LimLe (f g : Nat → Int) (W : Nat) : Prop :=
  LimNonpos (fun M => f M - g M) W

def LimEq (f g : Nat → Int) (W : Nat) : Prop :=
  LimLe f g W ∧ LimLe g f W

def Regular (h : Nat → Int) (C W : Nat) : Prop :=
  ∀ M N : Nat, 0 < M → 0 < N →
    (N : Int) * h M - (M : Int) * h N ≤ (C : Int) * (W : Int) * ((M : Int) + (N : Int))

theorem limNonpos_of_band (h : Nat → Int) (C W : Nat)
    (hb : ∀ M : Nat, 0 < M → h M ≤ (C : Int) * (W : Int)) : LimNonpos h W := by
  intro K _
  refine ⟨K * C + 1, ?_⟩
  intro M hM
  have hMpos : 0 < M := by omega
  have h1 : (K : Int) * h M ≤ (K : Int) * ((C : Int) * (W : Int)) :=
    Int.mul_le_mul_of_nonneg_left (hb M hMpos) (Int.natCast_nonneg K)
  have h2 : ((K * C : Nat) : Int) ≤ (M : Int) := Int.ofNat_le.mpr (by omega)
  have h3 : ((K * C : Nat) : Int) * (W : Int) ≤ (M : Int) * (W : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg W)
  have h4 : ((K * C : Nat) : Int) * (W : Int) = (K : Int) * ((C : Int) * (W : Int)) := by
    rw [Int.natCast_mul, Int.mul_assoc]
  omega

theorem limLe_of_band (f g : Nat → Int) (C W : Nat)
    (hb : ∀ M : Nat, 0 < M → f M ≤ g M + (C : Int) * (W : Int)) : LimLe f g W :=
  limNonpos_of_band (fun M => f M - g M) C W (fun M hM => by have := hb M hM; omega)

theorem limLe_of_le (f g : Nat → Int) (W : Nat)
    (hb : ∀ M : Nat, 0 < M → f M ≤ g M) : LimLe f g W :=
  limLe_of_band f g 0 W (fun M hM => by
    have := hb M hM
    rw [Int.natCast_zero, Int.zero_mul]
    omega)

theorem limNonpos_mono (h h' : Nat → Int) (W : Nat) (hle : ∀ M, h M ≤ h' M)
    (hL : LimNonpos h' W) : LimNonpos h W := by
  intro K hK
  obtain ⟨M0, hM0⟩ := hL K hK
  refine ⟨M0, fun M hM => ?_⟩
  have := Int.mul_le_mul_of_nonneg_left (hle M) (Int.natCast_nonneg K)
  have := hM0 M hM
  omega

theorem limNonpos_add (h1 h2 : Nat → Int) (W : Nat)
    (hL1 : LimNonpos h1 W) (hL2 : LimNonpos h2 W) : LimNonpos (fun M => h1 M + h2 M) W := by
  intro K hK
  obtain ⟨A, hA⟩ := hL1 (2 * K) (by omega)
  obtain ⟨B, hB⟩ := hL2 (2 * K) (by omega)
  refine ⟨A + B, fun M hM => ?_⟩
  have ha := hA M (by omega)
  have hb := hB M (by omega)
  have e : ((2 * K : Nat) : Int) = 2 * (K : Int) := by rw [Int.natCast_mul]; rfl
  rw [e, Int.mul_assoc] at ha hb
  show (K : Int) * (h1 M + h2 M) ≤ (M : Int) * (W : Int)
  rw [Int.mul_add]
  omega

theorem limNonpos_smul (c : Nat) (h : Nat → Int) (W : Nat)
    (hL : LimNonpos h W) : LimNonpos (fun M => (c : Int) * h M) W := by
  intro K hK
  obtain ⟨M0, hM0⟩ := hL (K * (c + 1)) (Nat.mul_pos hK (Nat.succ_pos c))
  refine ⟨M0, fun M hM => ?_⟩
  have hb := hM0 M hM
  have e : ((K * (c + 1) : Nat) : Int) * h M = (K : Int) * ((c : Int) * h M) + (K : Int) * h M := by
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.mul_assoc, Int.add_mul, Int.one_mul,
      Int.mul_add]
  rw [e] at hb
  show (K : Int) * ((c : Int) * h M) ≤ (M : Int) * (W : Int)
  rcases Int.lt_or_le (h M) 0 with hneg | hnn
  · have h1 : (c : Int) * h M ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) (Int.le_of_lt hneg)
    have h2 : (K : Int) * ((c : Int) * h M) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg K) h1
    have h3 : 0 ≤ (M : Int) * (W : Int) := Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg W)
    omega
  · have h1 : 0 ≤ (K : Int) * h M := Int.mul_nonneg (Int.natCast_nonneg K) hnn
    omega

theorem limLe_refl (f : Nat → Int) (W : Nat) : LimLe f f W :=
  limLe_of_le f f W (fun _ _ => Int.le_refl _)

theorem limLe_trans (f g h : Nat → Int) (W : Nat)
    (h1 : LimLe f g W) (h2 : LimLe g h W) : LimLe f h W :=
  limNonpos_mono _ _ W (fun M => by show f M - h M ≤ (f M - g M) + (g M - h M); omega)
    (limNonpos_add _ _ W h1 h2)

theorem limLe_add (f1 g1 f2 g2 : Nat → Int) (W : Nat)
    (h1 : LimLe f1 g1 W) (h2 : LimLe f2 g2 W) :
    LimLe (fun M => f1 M + f2 M) (fun M => g1 M + g2 M) W :=
  limNonpos_mono _ _ W
    (fun M => by show f1 M + f2 M - (g1 M + g2 M) ≤ (f1 M - g1 M) + (f2 M - g2 M); omega)
    (limNonpos_add _ _ W h1 h2)

theorem limLe_smul (c : Nat) (f g : Nat → Int) (W : Nat) (h : LimLe f g W) :
    LimLe (fun M => (c : Int) * f M) (fun M => (c : Int) * g M) W :=
  limNonpos_mono _ _ W
    (fun M => by
      show (c : Int) * f M - (c : Int) * g M ≤ (c : Int) * (f M - g M)
      rw [Int.mul_sub]
      exact Int.le_refl _)
    (limNonpos_smul c _ W h)

theorem limEq_symm (f g : Nat → Int) (W : Nat) (h : LimEq f g W) : LimEq g f W :=
  ⟨h.2, h.1⟩

theorem regular_add (h1 h2 : Nat → Int) (C1 C2 W : Nat)
    (r1 : Regular h1 C1 W) (r2 : Regular h2 C2 W) :
    Regular (fun M => h1 M + h2 M) (C1 + C2) W := by
  intro M N hM hN
  have a := r1 M N hM hN
  have b := r2 M N hM hN
  show (N : Int) * (h1 M + h2 M) - (M : Int) * (h1 N + h2 N) ≤
    ((C1 + C2 : Nat) : Int) * (W : Int) * ((M : Int) + (N : Int))
  rw [Int.natCast_add, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
  omega

theorem regular_neg (h : Nat → Int) (C W : Nat) (r : Regular h C W) :
    Regular (fun M => - h M) C W := by
  intro M N hM hN
  have a := r N M hN hM
  show (N : Int) * (- h M) - (M : Int) * (- h N) ≤ (C : Int) * (W : Int) * ((M : Int) + (N : Int))
  rw [Int.mul_neg, Int.mul_neg, Int.add_comm (M : Int) (N : Int)]
  omega

theorem regular_smul (c : Nat) (h : Nat → Int) (C W : Nat) (r : Regular h C W) :
    Regular (fun M => (c : Int) * h M) (c * C) W := by
  intro M N hM hN
  have a := Int.mul_le_mul_of_nonneg_left (r M N hM hN) (Int.natCast_nonneg c)
  have e1 : (N : Int) * ((c : Int) * h M) - (M : Int) * ((c : Int) * h N) =
      (c : Int) * ((N : Int) * h M - (M : Int) * h N) := by
    rw [Int.mul_sub, Int.mul_left_comm (N : Int), Int.mul_left_comm (M : Int)]
  have e2 : ((c * C : Nat) : Int) * (W : Int) * ((M : Int) + (N : Int)) =
      (c : Int) * ((C : Int) * (W : Int) * ((M : Int) + (N : Int))) := by
    rw [Int.natCast_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  show (N : Int) * ((c : Int) * h M) - (M : Int) * ((c : Int) * h N) ≤
    ((c * C : Nat) : Int) * (W : Int) * ((M : Int) + (N : Int))
  rw [e1, e2]
  exact a

theorem regular_mono (h : Nat → Int) (C C' W : Nat) (hC : C ≤ C') (r : Regular h C W) :
    Regular h C' W := by
  intro M N hM hN
  have a := r M N hM hN
  have hp : 0 ≤ (W : Int) * ((M : Int) + (N : Int)) :=
    Int.mul_nonneg (Int.natCast_nonneg W) (by omega)
  have hc : (C : Int) ≤ (C' : Int) := Int.ofNat_le.mpr hC
  have := Int.mul_le_mul_of_nonneg_right hc hp
  rw [Int.mul_assoc]
  rw [Int.mul_assoc] at a
  omega

theorem bishop_core (m n w c a b k M0 : Int)
    (hm : 0 ≤ m) (hw : 0 ≤ w) (hc : 0 ≤ c) (hM0 : 0 ≤ M0)
    (hk : k = m * w + 1) (hN : n = M0 + k * c * w * m + 1)
    (F1 : k * b ≤ n * w) (F2 : n * a - m * b ≤ c * w * (m + n)) (F3 : c * w < a) : False := by
  have hk0 : 0 ≤ k := by
    rw [hk]; have := Int.mul_nonneg hm hw; omega
  have hkcwm : 0 ≤ k * c * w * m :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hk0 hc) hw) hm
  have hn0 : 0 ≤ n := by omega
  have e1 := Int.mul_le_mul_of_nonneg_left F2 hk0
  have e2 := Int.mul_le_mul_of_nonneg_left F1 hm
  have e3 := Int.mul_le_mul_of_nonneg_left (show c * w + 1 ≤ a by omega) (Int.mul_nonneg hk0 hn0)
  have e4 : k * n = m * w * n + n := by rw [hk, Int.add_mul, Int.one_mul]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at e1 e2 e3 e4 hN
  omega

theorem limNonpos_imp_bishop (h : Nat → Int) (C W : Nat) (hreg : Regular h C W)
    (hL : LimNonpos h W) (M : Nat) (hM : 0 < M) : h M ≤ (C : Int) * (W : Int) := by
  rcases Int.lt_or_le ((C : Int) * (W : Int)) (h M) with hlt | hle
  · exfalso
    obtain ⟨M0, hM0⟩ := hL (M * W + 1) (Nat.succ_pos _)
    have hNpos : 0 < M0 + (M * W + 1) * C * W * M + 1 := Nat.succ_pos _
    have F1 := hM0 (M0 + (M * W + 1) * C * W * M + 1) (by omega)
    have F2 := hreg M (M0 + (M * W + 1) * C * W * M + 1) hM hNpos
    exact bishop_core (M : Int) ((M0 + (M * W + 1) * C * W * M + 1 : Nat) : Int) (W : Int) (C : Int)
      (h M) (h (M0 + (M * W + 1) * C * W * M + 1)) ((M * W + 1 : Nat) : Int) (M0 : Int)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by rw [Int.natCast_add, Int.natCast_mul, Int.natCast_one])
      (by simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one])
      F1 F2 hlt
  · exact hle

theorem limNonpos_iff_bishop (h : Nat → Int) (C W : Nat) (hreg : Regular h C W) :
    LimNonpos h W ↔ ∀ M : Nat, 0 < M → h M ≤ (C : Int) * (W : Int) :=
  ⟨fun hL M hM => limNonpos_imp_bishop h C W hreg hL M hM, fun hb => limNonpos_of_band h C W hb⟩

theorem not_limNonpos_of_witness (h : Nat → Int) (C W M : Nat) (hreg : Regular h C W)
    (hM : 0 < M) (hw : (C : Int) * (W : Int) < h M) : ¬ LimNonpos h W := by
  intro hL
  have := limNonpos_imp_bishop h C W hreg hL M hM
  omega

theorem regular_linear (a : Int) (W : Nat) : Regular (fun M => a * (M : Int) * (W : Int)) 0 W := by
  intro M N _ _
  have e : (N : Int) * (a * (M : Int) * (W : Int)) - (M : Int) * (a * (N : Int) * (W : Int)) = 0 := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.sub_self]
  show (N : Int) * (a * (M : Int) * (W : Int)) - (M : Int) * (a * (N : Int) * (W : Int)) ≤
    ((0 : Nat) : Int) * (W : Int) * ((M : Int) + (N : Int))
  rw [e, Int.natCast_zero, Int.zero_mul, Int.zero_mul]
  exact Int.le_refl 0

theorem limLe_linear_iff (a b : Int) (W : Nat) (hW : 0 < W) :
    LimLe (fun M => a * (M : Int) * (W : Int)) (fun M => b * (M : Int) * (W : Int)) W ↔ a ≤ b := by
  have hreg : Regular (fun M => (a - b) * (M : Int) * (W : Int)) 0 W := regular_linear (a - b) W
  have e : (fun M : Nat => a * (M : Int) * (W : Int) - b * (M : Int) * (W : Int)) =
      (fun M : Nat => (a - b) * (M : Int) * (W : Int)) := by
    funext M
    rw [Int.sub_mul, Int.sub_mul]
  unfold LimLe
  rw [e, limNonpos_iff_bishop _ 0 W hreg]
  have hWi : (0 : Int) < (W : Int) := Int.ofNat_lt.mpr hW
  constructor
  · intro hb
    have h1 := hb 1 (by decide)
    rw [Int.natCast_zero, Int.zero_mul, Int.natCast_one, Int.mul_one] at h1
    rcases Int.lt_or_le b a with hlt | hle
    · have : 0 < (a - b) * (W : Int) := Int.mul_pos (by omega) hWi
      omega
    · exact hle
  · intro hab M _
    rw [Int.natCast_zero, Int.zero_mul]
    exact Int.mul_nonpos_of_nonpos_of_nonneg
      (Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg M)) (Int.natCast_nonneg W)

theorem limLe_not_trivial (W : Nat) (hW : 0 < W) :
    ¬ LimLe (fun M => 1 * (M : Int) * (W : Int)) (fun M => 0 * (M : Int) * (W : Int)) W := by
  rw [limLe_linear_iff 1 0 W hW]
  decide

end LimitOrderW11
