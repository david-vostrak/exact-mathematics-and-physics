-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import LimitOrderW11
import Sub5FarkasSlot
import AbelianTowerCore

namespace TowerLimitW11

open LimitOrderW11 Sub5FarkasSlot AbelianTowerCore

structure PosW where
  val : Nat
  pos : 0 < val

abbrev LimSeq (_ : PosW) : Type := Nat → Int

theorem limLe_congr (f g f' g' : Nat → Int) (W : Nat) (hf : ∀ M, f' M = f M) (hg : ∀ M, g' M = g M)
    (h : LimLe f g W) : LimLe f' g' W :=
  limNonpos_mono _ _ W (fun M => by show f' M - g' M ≤ f M - g M; rw [hf M, hg M]; exact Int.le_refl _) h

theorem one_not_le_zero (W : PosW) :
    ¬ LimLe (fun M => (M : Int) * (W.val : Int)) (fun _ => 0) W.val := by
  intro h
  apply limLe_not_trivial W.val W.pos
  exact limLe_congr _ _ _ _ W.val (fun M => by rw [Int.one_mul]) (fun M => by rw [Int.zero_mul, Int.zero_mul]) h

instance limSeqOrd (W : PosW) : OrdAddGroupUnit (LimSeq W) where
  zero := fun _ => 0
  one := fun M => (M : Int) * (W.val : Int)
  add := fun f g M => f M + g M
  neg := fun f M => - f M
  le := fun f g => LimLe f g W.val
  add_comm := fun a b => funext (fun M => Int.add_comm (a M) (b M))
  add_assoc := fun a b c => funext (fun M => Int.add_assoc (a M) (b M) (c M))
  zero_add := fun a => funext (fun M => Int.zero_add (a M))
  add_left_neg := fun a => funext (fun M => Int.add_left_neg (a M))
  le_refl := fun a => limLe_refl a W.val
  le_trans := fun h1 h2 => limLe_trans _ _ _ W.val h1 h2
  add_le_add_left := fun c h => limLe_add _ _ _ _ W.val (limLe_refl c W.val) h
  zero_le_one := limLe_of_le _ _ W.val (fun M _ => Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg W.val))
  not_one_le_zero := one_not_le_zero W

theorem nsmul_apply (W : PosW) (n : Nat) (f : LimSeq W) (M : Nat) :
    (nsmul (G := limSeqOrd W) n f) M = (n : Int) * f M := by
  induction n with
  | zero => show (0 : Int) = ((0 : Nat) : Int) * f M; rw [Int.natCast_zero, Int.zero_mul]
  | succ k ih =>
    show (nsmul (G := limSeqOrd W) k f) M + f M = ((k + 1 : Nat) : Int) * f M
    rw [ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

theorem gsub_apply (W : PosW) (a b : LimSeq W) (M : Nat) :
    (gsub (G := limSeqOrd W) a b) M = a M - b M := by
  show a M + - b M = a M - b M
  rw [Int.sub_eq_add_neg]

theorem limit_k_copy_tower (W : PosW) (hS hYdS hAux : Nat → Nat → Int)
    (hA1 : ∀ k, 3 ≤ k →
      LimLe (fun M => hS k M + hYdS (k - 1) M) (fun M => hS (k - 1) M + hYdS k M) W.val)
    (hA2 : ∀ k, 3 ≤ k →
      LimLe (fun M => hS k M + hAux k M) (fun M => 2 * hS (k - 1) M + 2 * hS 1 M) W.val)
    (hA3 : ∀ k, 3 ≤ k →
      LimLe (fun M => hYdS k M + (hS (k - 2) M + 4 * hS 1 M)) (fun M => hS 2 M + 2 * hAux k M) W.val) :
    ∀ n : Nat,
      LimLe
        (fun M => ((2 * 3 ^ n : Nat) : Int) * (hS (n + 2) M - hS (n + 1) M) +
          ((3 ^ n - 1 : Nat) : Int) * (hYdS 2 M - 2 * hS 1 M))
        (fun M => ((2 * 3 ^ n : Nat) : Int) * (hS 2 M - hS 1 M)) W.val := by
  intro n
  have h := infinite_k_copy_shannon_tower (G := limSeqOrd W) hS hYdS hAux
    (fun k hk => hA1 k hk)
    (fun k hk => limLe_congr _ _ _ _ W.val (fun _ => rfl)
      (fun M => by
        show nsmul (G := limSeqOrd W) 2 (hS (k - 1)) M + nsmul (G := limSeqOrd W) 2 (hS 1) M =
          2 * hS (k - 1) M + 2 * hS 1 M
        rw [nsmul_apply, nsmul_apply]; rfl) (hA2 k hk))
    (fun k hk => limLe_congr _ _ _ _ W.val
      (fun M => by
        show hYdS k M + (hS (k - 2) M + nsmul (G := limSeqOrd W) 4 (hS 1) M) =
          hYdS k M + (hS (k - 2) M + 4 * hS 1 M)
        rw [nsmul_apply]; rfl)
      (fun M => by
        show hS 2 M + nsmul (G := limSeqOrd W) 2 (hAux k) M = hS 2 M + 2 * hAux k M
        rw [nsmul_apply]; rfl) (hA3 k hk)) n
  refine limLe_congr _ _ _ _ W.val (fun M => ?_) (fun M => ?_) h
  · show _ = nsmul (G := limSeqOrd W) (2 * 3 ^ n) (gsub (G := limSeqOrd W) (hS (n + 1 + 1)) (hS (n + 1))) M +
      nsmul (G := limSeqOrd W) (3 ^ n - 1) (gsub (G := limSeqOrd W) (hYdS 2) (nsmul (G := limSeqOrd W) 2 (hS 1))) M
    rw [nsmul_apply, nsmul_apply, gsub_apply, gsub_apply, nsmul_apply]
    rfl
  · show _ = nsmul (G := limSeqOrd W) (2 * 3 ^ n) (gsub (G := limSeqOrd W) (hS (0 + 1 + 1)) (hS (0 + 1))) M
    rw [nsmul_apply, gsub_apply]

theorem limit_C2A_from_tower (W : PosW) (hS hYdS hAux : Nat → Nat → Int)
    (hA1 : ∀ k, 3 ≤ k →
      LimLe (fun M => hS k M + hYdS (k - 1) M) (fun M => hS (k - 1) M + hYdS k M) W.val)
    (hA2 : ∀ k, 3 ≤ k →
      LimLe (fun M => hS k M + hAux k M) (fun M => 2 * hS (k - 1) M + 2 * hS 1 M) W.val)
    (hA3 : ∀ k, 3 ≤ k →
      LimLe (fun M => hYdS k M + (hS (k - 2) M + 4 * hS 1 M)) (fun M => hS 2 M + 2 * hAux k M) W.val)
    (hMono : ∀ m, 1 ≤ m → LimLe (fun M => hS m M) (fun M => hS (m + 1) M) W.val) :
    ∀ n : Nat,
      LimLe (fun M => ((3 ^ n - 1 : Nat) : Int) * (hYdS 2 M - 2 * hS 1 M))
        (fun M => ((2 * 3 ^ n : Nat) : Int) * (hS 2 M - hS 1 M)) W.val := by
  intro n
  have ht := limit_k_copy_tower W hS hYdS hAux hA1 hA2 hA3 n
  have hm : LimLe (fun M => ((2 * 3 ^ n : Nat) : Int) * hS (n + 1) M)
      (fun M => ((2 * 3 ^ n : Nat) : Int) * hS (n + 2) M) W.val :=
    limLe_smul (2 * 3 ^ n) _ _ W.val (hMono (n + 1) (by omega))
  refine limNonpos_mono _ _ W.val (fun M => ?_) (limNonpos_add _ _ W.val ht hm)
  show ((3 ^ n - 1 : Nat) : Int) * (hYdS 2 M - 2 * hS 1 M) - ((2 * 3 ^ n : Nat) : Int) * (hS 2 M - hS 1 M) ≤
    (((2 * 3 ^ n : Nat) : Int) * (hS (n + 2) M - hS (n + 1) M) +
        ((3 ^ n - 1 : Nat) : Int) * (hYdS 2 M - 2 * hS 1 M) -
      ((2 * 3 ^ n : Nat) : Int) * (hS 2 M - hS 1 M)) +
    (((2 * 3 ^ n : Nat) : Int) * hS (n + 1) M - ((2 * 3 ^ n : Nat) : Int) * hS (n + 2) M)
  generalize ((2 * 3 ^ n : Nat) : Int) = d
  generalize ((3 ^ n - 1 : Nat) : Int) = c
  rw [Int.mul_sub d (hS (n + 2) M)]
  omega

end TowerLimitW11
