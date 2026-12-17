-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import ShannonLimitW11

namespace RuzsaCalculusW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 ShannonLimitW11

theorem ab_sub_add {G : Type} [grp : AbelianGroup G] (x y : G) :
    grp.add (grp.add x (grp.neg y)) y = x := by
  rw [grp.add_assoc, grp.add_comm (grp.neg y) y, grp.add_neg, grp.add_comm, grp.zero_add]

theorem diff_ge_left_band {G : Type} [DecidableEq G] [grp : AbelianGroup G]
    (M : Nat) (L1 L2 : Law G) (hM : 0 < M) :
    S M (L1.prod L2) (fun p => p.1) ≤
      S M (L1.prod L2) (fun p => grp.add p.1 (grp.neg p.2)) + 2 * ((L1.prod L2).pts.length : Int) := by
  have hind := (S_prod_pair_band M L1 L2 (fun x => x) (fun y => y) hM).1
  have hbij : S M (L1.prod L2) (fun p => (p.1, p.2)) =
      S M (L1.prod L2) (fun p => (grp.add p.1 (grp.neg p.2), p.2)) :=
    S_eq_of_iff M _ _ _ (fun a b _ _ =>
      ⟨fun h => by
         have h1 : b.1 = a.1 := (Prod.mk.inj h).1
         have h2 : b.2 = a.2 := (Prod.mk.inj h).2
         show (grp.add b.1 (grp.neg b.2), b.2) = (grp.add a.1 (grp.neg a.2), a.2)
         rw [h1, h2],
       fun h => by
         have h1 := (Prod.mk.inj h).1
         have h2 : b.2 = a.2 := (Prod.mk.inj h).2
         show (b.1, b.2) = (a.1, a.2)
         rw [← ab_sub_add b.1 b.2, ← ab_sub_add a.1 a.2, h1, h2]⟩)
  have hsub := S_subadd_band M (L1.prod L2) (fun p => grp.add p.1 (grp.neg p.2)) (fun p => p.2) hM
  change S M (L1.prod L2) (fun p => p.1) + S M (L1.prod L2) (fun p => p.2) ≤
    S M (L1.prod L2) (fun p => (p.1, p.2)) at hind
  rw [hbij] at hind
  omega

theorem diff_ge_right_band {G : Type} [DecidableEq G] [grp : AbelianGroup G]
    (M : Nat) (L1 L2 : Law G) (hM : 0 < M) :
    S M (L1.prod L2) (fun p => p.2) ≤
      S M (L1.prod L2) (fun p => grp.add p.1 (grp.neg p.2)) + 2 * ((L1.prod L2).pts.length : Int) := by
  have hind := (S_prod_pair_band M L1 L2 (fun x => x) (fun y => y) hM).1
  have hbij : S M (L1.prod L2) (fun p => (p.1, p.2)) =
      S M (L1.prod L2) (fun p => (grp.add p.1 (grp.neg p.2), p.1)) :=
    S_eq_of_iff M _ _ _ (fun a b _ _ =>
      ⟨fun h => by
         have h1 : b.1 = a.1 := (Prod.mk.inj h).1
         have h2 : b.2 = a.2 := (Prod.mk.inj h).2
         show (grp.add b.1 (grp.neg b.2), b.1) = (grp.add a.1 (grp.neg a.2), a.1)
         rw [h1, h2],
       fun h => by
         have h1 := (Prod.mk.inj h).1
         have h2 : b.1 = a.1 := (Prod.mk.inj h).2
         show (b.1, b.2) = (a.1, a.2)
         rw [h2] at h1
         have h3 : b.2 = a.2 := ab_neg_inj (ab_add_left_cancel h1)
         rw [h2, h3]⟩)
  have hsub := S_subadd_band M (L1.prod L2) (fun p => grp.add p.1 (grp.neg p.2)) (fun p => p.1) hM
  change S M (L1.prod L2) (fun p => p.1) + S M (L1.prod L2) (fun p => p.2) ≤
    S M (L1.prod L2) (fun p => (p.1, p.2)) at hind
  rw [hbij] at hind
  omega

theorem limit_ruzsa_distance_nonneg {G : Type} [DecidableEq G] [grp : AbelianGroup G] (L1 L2 : Law G) :
    LimLe (fun M => S M (L1.prod L2) (fun p => p.1) + S M (L1.prod L2) (fun p => p.2))
      (fun M => 2 * S M (L1.prod L2) (fun p => grp.add p.1 (grp.neg p.2))) (L1.prod L2).pts.length := by
  apply limLe_of_band _ _ 4
  intro M hM
  have h1 := diff_ge_left_band M L1 L2 hM
  have h2 := diff_ge_right_band M L1 L2 hM
  show _ ≤ _ + ((4 : Nat) : Int) * _
  have e : ((4 : Nat) : Int) = 4 := rfl
  rw [e]
  omega

theorem limit_entropy_le_difference {G : Type} [DecidableEq G] [grp : AbelianGroup G] (L1 L2 : Law G) :
    LimLe (fun M => S M (L1.prod L2) (fun p => p.1))
      (fun M => S M (L1.prod L2) (fun p => grp.add p.1 (grp.neg p.2))) (L1.prod L2).pts.length :=
  limLe_of_band _ _ 2 _ (fun M hM => by
    have := diff_ge_left_band M L1 L2 hM
    show _ ≤ _ + ((2 : Nat) : Int) * _
    have e : ((2 : Nat) : Int) = 2 := rfl
    rw [e]
    exact this)

theorem limit_entropy_gap_le_two_distance {G : Type} [DecidableEq G] [grp : AbelianGroup G] (L1 L2 : Law G) :
    LimLe (fun M => S M (L1.prod L2) (fun p => p.1) - S M (L1.prod L2) (fun p => p.2))
      (fun M => 2 * S M (L1.prod L2) (fun p => grp.add p.1 (grp.neg p.2)) -
        S M (L1.prod L2) (fun p => p.1) - S M (L1.prod L2) (fun p => p.2)) (L1.prod L2).pts.length := by
  apply limLe_of_band _ _ 4
  intro M hM
  have h1 := diff_ge_left_band M L1 L2 hM
  show _ ≤ _ + ((4 : Nat) : Int) * _
  have e : ((4 : Nat) : Int) = 4 := rfl
  rw [e]
  have hW : 0 ≤ ((L1.prod L2).pts.length : Int) := Int.natCast_nonneg _
  omega

end RuzsaCalculusW11
