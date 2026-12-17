-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import ShannonLimitW11

namespace KaimanovichVershikW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 ShannonLimitW11

theorem kv_band {G : Type} [DecidableEq G] [grp : AbelianGroup G] (L1 L2 L3 : Law G) (M : Nat) (hM : 0 < M) :
    S M ((L1.prod L2).prod L3) (fun t => grp.add (grp.add t.1.1 t.1.2) t.2) +
      S M ((L1.prod L2).prod L3) (fun t => t.1.2) ≤
    S M ((L1.prod L2).prod L3) (fun t => grp.add t.1.1 t.1.2) +
      S M ((L1.prod L2).prod L3) (fun t => grp.add t.1.2 t.2) + 6 * (((L1.prod L2).prod L3).pts.length : Int) := by
  let J := (L1.prod L2).prod L3
  let P : (G × G) × G → G × G := fun t => (grp.add t.1.1 t.1.2, t.2)
  let R : (G × G) × G → G := fun t => grp.add (grp.add t.1.1 t.1.2) t.2
  let Q : (G × G) × G → G × G := fun t => (t.1.1, grp.add t.1.2 t.2)
  have hsub := submod_band M J P R Q hM
  have hPR : S M J (fun t => (P t, R t)) = S M J P :=
    S_eq_of_iff M J _ _ (fun a b _ _ =>
      ⟨fun heq => (Prod.mk.inj heq).1,
       fun heq => by
         refine Prod.ext heq ?_
         have h1 := (Prod.mk.inj heq).1
         have h2 := (Prod.mk.inj heq).2
         show grp.add (grp.add b.1.1 b.1.2) b.2 = grp.add (grp.add a.1.1 a.1.2) a.2
         rw [h1, h2]⟩)
  have hRQ : S M J (fun t => (R t, Q t)) = S M J Q :=
    S_eq_of_iff M J _ _ (fun a b _ _ =>
      ⟨fun heq => (Prod.mk.inj heq).2,
       fun heq => by
         refine Prod.ext ?_ heq
         have h1 := (Prod.mk.inj heq).1
         have h2 := (Prod.mk.inj heq).2
         show grp.add (grp.add b.1.1 b.1.2) b.2 = grp.add (grp.add a.1.1 a.1.2) a.2
         rw [grp.add_assoc, grp.add_assoc, h1, h2]⟩)
  have hPRQ : S M J (fun t => (P t, R t, Q t)) = S M J (fun t => (t.1, t.2)) :=
    S_eq_of_iff M J _ _ (fun a b _ _ =>
      ⟨fun heq => by
         have hp := (Prod.mk.inj heq).1
         have hq := (Prod.mk.inj (Prod.mk.inj heq).2).2
         have hxy := (Prod.mk.inj hp).1
         have hz := (Prod.mk.inj hp).2
         have hx := (Prod.mk.inj hq).1
         rw [hx] at hxy
         have hy : b.1.2 = a.1.2 := ab_add_left_cancel hxy
         exact Prod.ext (Prod.ext hx hy) hz,
       fun heq => by
         have hb : b = a := heq
         rw [hb]⟩)
  rw [hPR, hRQ, hPRQ] at hsub
  have hP := S_subadd_band M J (fun t => grp.add t.1.1 t.1.2) (fun t => t.2) hM
  change S M J P ≤ _ at hP
  have hQ := S_subadd_band M J (fun t => t.1.1) (fun t => grp.add t.1.2 t.2) hM
  change S M J Q ≤ _ at hQ
  have hind := (S_prod_pair_band M (L1.prod L2) L3 (fun q => q) (fun z => z) hM).1
  change S M J (fun t => t.1) + S M J (fun t => t.2) ≤ S M J (fun t => (t.1, t.2)) at hind
  have hind12 := (S_prod_pair_band M L1 L2 (fun x => x) (fun y => y) hM).1
  have hF1 : S M J (fun t => t.1) = (L3.pts.length : Int) * S M (L1.prod L2) (fun q => q) :=
    S_prod_fst M (L1.prod L2) L3 (fun q => q) hM
  have hF2 : S M J (fun t => t.1.1) = (L3.pts.length : Int) * S M (L1.prod L2) (fun q => q.1) :=
    S_prod_fst M (L1.prod L2) L3 (fun q => q.1) hM
  have hF3 : S M J (fun t => t.1.2) = (L3.pts.length : Int) * S M (L1.prod L2) (fun q => q.2) :=
    S_prod_fst M (L1.prod L2) L3 (fun q => q.2) hM
  have hpair : S M (L1.prod L2) (fun q => (q.1, q.2)) = S M (L1.prod L2) (fun q => q) :=
    S_eq_of_iff M _ _ _ (fun a b _ _ => ⟨fun h => h, fun h => h⟩)
  have k1 : (L3.pts.length : Int) * (S M (L1.prod L2) (fun q => q.1) + S M (L1.prod L2) (fun q => q.2)) ≤
      (L3.pts.length : Int) * S M (L1.prod L2) (fun q => q) := by
    apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    rw [← hpair]
    exact hind12
  rw [Int.mul_add] at k1
  rw [← hF1, ← hF2, ← hF3] at k1
  change S M J (fun t => grp.add (grp.add t.1.1 t.1.2) t.2) + S M J (fun t => t.1.2) ≤ _
  change S M J R + S M J (fun t => t.1.2) ≤
    S M J (fun t => grp.add t.1.1 t.1.2) + S M J (fun t => grp.add t.1.2 t.2) + 6 * (J.pts.length : Int)
  omega

theorem limit_kaimanovich_vershik {G : Type} [DecidableEq G] [grp : AbelianGroup G] (L1 L2 L3 : Law G) :
    LimLe
      (fun M => S M ((L1.prod L2).prod L3) (fun t => grp.add (grp.add t.1.1 t.1.2) t.2) +
        S M ((L1.prod L2).prod L3) (fun t => t.1.2))
      (fun M => S M ((L1.prod L2).prod L3) (fun t => grp.add t.1.1 t.1.2) +
        S M ((L1.prod L2).prod L3) (fun t => grp.add t.1.2 t.2))
      ((L1.prod L2).prod L3).pts.length := by
  apply limLe_of_band _ _ 6
  intro M hM
  exact kv_band L1 L2 L3 M hM

end KaimanovichVershikW11
