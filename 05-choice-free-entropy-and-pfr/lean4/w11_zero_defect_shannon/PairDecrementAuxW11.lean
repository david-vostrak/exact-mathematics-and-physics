-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import ShannonLimitW11
import PairDecrementCoreW11
import KaimanovichVershikW11

namespace PairDecrementAuxW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 ShannonLimitW11 PairDecrementCoreW11 KaimanovichVershikW11

theorem pres_swap_pair {α : Type} (L : Law α) :
    Pres (L.prod L) (fun p => (p.2, p.1)) :=
  ⟨fun g => sumNat_swap_self L g, fun g => sumInt_swap_self L g⟩

theorem cplus_band {G α : Type} [DecidableEq G] [DecidableEq α] [grp : AbelianGroup G]
    (L0 : Law G) (LYZ : Law (G × α)) (M : Nat) (hM : 0 < M) :
    let J := L0.prod LYZ
    2 * (S M J (fun t => (grp.add t.1 t.2.1, t.2.2)) - S M J (fun t => t.2.2)) -
      S M J (fun t => t.1) - (S M J (fun t => (t.2.1, t.2.2)) - S M J (fun t => t.2.2)) ≤
    (2 * S M J (fun t => grp.add t.1 t.2.1) - S M J (fun t => t.1) - S M J (fun t => t.2.1)) +
      (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))) +
      4 * (J.pts.length : Int) := by
  intro J
  have hsub := S_subadd_band M J (fun t => grp.add t.1 t.2.1) (fun t => t.2.2) hM
  omega

theorem limit_cplus {G α : Type} [DecidableEq G] [DecidableEq α] [grp : AbelianGroup G]
    (L0 : Law G) (LYZ : Law (G × α)) :
    let J := L0.prod LYZ
    LimLe
      (fun M => 2 * (S M J (fun t => (grp.add t.1 t.2.1, t.2.2)) - S M J (fun t => t.2.2)) -
        S M J (fun t => t.1) - (S M J (fun t => (t.2.1, t.2.2)) - S M J (fun t => t.2.2)))
      (fun M => (2 * S M J (fun t => grp.add t.1 t.2.1) - S M J (fun t => t.1) - S M J (fun t => t.2.1)) +
        (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))))
      J.pts.length := by
  intro J
  apply limLe_of_band _ _ 4
  intro M hM
  have h := cplus_band L0 LYZ M hM
  show _ ≤ _ + ((4 : Nat) : Int) * (J.pts.length : Int)
  have e : ((4 : Nat) : Int) = 4 := rfl
  rw [e]
  exact h

theorem cplus_scond_band {G α : Type} [DecidableEq G] [DecidableEq α] [grp : AbelianGroup G]
    (L0 : Law G) (LYZ : Law (G × α)) (M : Nat) (hM : 0 < M) :
    let J := L0.prod LYZ
    2 * Scond M J (fun t => t.2.2) (fun t => grp.add t.1 t.2.1) -
      S M J (fun t => t.1) - Scond M J (fun t => t.2.2) (fun t => t.2.1) ≤
    (2 * S M J (fun t => grp.add t.1 t.2.1) - S M J (fun t => t.1) - S M J (fun t => t.2.1)) +
      (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))) +
      5 * (J.pts.length : Int) := by
  intro J
  have hc1 := (chain_band M J (fun t => t.2.2) (fun t => grp.add t.1 t.2.1) hM).1
  have hc2 := (chain_band M J (fun t => t.2.2) (fun t => t.2.1) hM).2
  have hsw1 : S M J (fun t => (t.2.2, grp.add t.1 t.2.1)) = S M J (fun t => (grp.add t.1 t.2.1, t.2.2)) :=
    S_eq_of_iff M J _ _ (fun a b _ _ =>
      ⟨fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1,
       fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1⟩)
  have hsw2 : S M J (fun t => (t.2.2, t.2.1)) = S M J (fun t => (t.2.1, t.2.2)) :=
    S_eq_of_iff M J _ _ (fun a b _ _ =>
      ⟨fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1,
       fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1⟩)
  rw [hsw1] at hc1
  rw [hsw2] at hc2
  have hsub := S_subadd_band M J (fun t => grp.add t.1 t.2.1) (fun t => t.2.2) hM
  omega

theorem limit_cplus_scond {G α : Type} [DecidableEq G] [DecidableEq α] [grp : AbelianGroup G]
    (L0 : Law G) (LYZ : Law (G × α)) :
    let J := L0.prod LYZ
    LimLe
      (fun M => 2 * Scond M J (fun t => t.2.2) (fun t => grp.add t.1 t.2.1) -
        S M J (fun t => t.1) - Scond M J (fun t => t.2.2) (fun t => t.2.1))
      (fun M => (2 * S M J (fun t => grp.add t.1 t.2.1) - S M J (fun t => t.1) - S M J (fun t => t.2.1)) +
        (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))))
      J.pts.length := by
  intro J
  apply limLe_of_band _ _ 5
  intro M hM
  have h := cplus_scond_band L0 LYZ M hM
  show _ ≤ _ + ((5 : Nat) : Int) * (J.pts.length : Int)
  have e : ((5 : Nat) : Int) = 5 := rfl
  rw [e]
  exact h

theorem cond_band {G β γ : Type} [DecidableEq G] [DecidableEq β] [DecidableEq γ] [grp : AbelianGroup G]
    (LAS : Law (G × β)) (LBS : Law (G × γ)) (M : Nat) (hM : 0 < M) :
    let J := LAS.prod LBS
    2 * (S M J (fun t => (grp.add t.1.1 t.2.1, (t.1.2, t.2.2))) - S M J (fun t => (t.1.2, t.2.2))) -
      (S M J (fun t => (t.1.1, t.1.2)) - S M J (fun t => t.1.2)) -
      (S M J (fun t => (t.2.1, t.2.2)) - S M J (fun t => t.2.2)) ≤
    (2 * S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1) - S M J (fun t => t.2.1)) +
      (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))) +
      (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))) +
      4 * (J.pts.length : Int) := by
  intro J
  have hsub := S_subadd_band M J (fun t => grp.add t.1.1 t.2.1) (fun t => (t.1.2, t.2.2)) hM
  omega

theorem limit_cond {G β γ : Type} [DecidableEq G] [DecidableEq β] [DecidableEq γ] [grp : AbelianGroup G]
    (LAS : Law (G × β)) (LBS : Law (G × γ)) :
    let J := LAS.prod LBS
    LimLe
      (fun M => 2 * (S M J (fun t => (grp.add t.1.1 t.2.1, (t.1.2, t.2.2))) - S M J (fun t => (t.1.2, t.2.2))) -
        (S M J (fun t => (t.1.1, t.1.2)) - S M J (fun t => t.1.2)) -
        (S M J (fun t => (t.2.1, t.2.2)) - S M J (fun t => t.2.2)))
      (fun M => (2 * S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1) - S M J (fun t => t.2.1)) +
        (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))) +
        (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))))
      J.pts.length := by
  intro J
  apply limLe_of_band _ _ 4
  intro M hM
  have h := cond_band LAS LBS M hM
  show _ ≤ _ + ((4 : Nat) : Int) * (J.pts.length : Int)
  have e : ((4 : Nat) : Int) = 4 := rfl
  rw [e]
  exact h

theorem cond_separated_band {G β γ : Type} [DecidableEq G] [DecidableEq β] [DecidableEq γ] [grp : AbelianGroup G]
    (LAS : Law (G × β)) (LBS : Law (G × γ)) (M : Nat) (hM : 0 < M) :
    let J := LAS.prod LBS
    2 * (S M J (fun t => (grp.add t.1.1 t.2.1, (t.1.2, t.2.2))) - S M J (fun t => t.1.2) - S M J (fun t => t.2.2)) -
      (S M J (fun t => (t.1.1, t.1.2)) - S M J (fun t => t.1.2)) -
      (S M J (fun t => (t.2.1, t.2.2)) - S M J (fun t => t.2.2)) ≤
    (2 * S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1) - S M J (fun t => t.2.1)) +
      (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))) +
      (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))) +
      6 * (J.pts.length : Int) := by
  intro J
  have hsub := S_subadd_band M J (fun t => grp.add t.1.1 t.2.1) (fun t => (t.1.2, t.2.2)) hM
  have hind := (S_prod_pair_band M LAS LBS Prod.snd Prod.snd hM).2
  change S M J (fun t => (t.1.2, t.2.2)) ≤ S M J (fun t => t.1.2) + S M J (fun t => t.2.2) + (J.pts.length : Int) at hind
  omega

theorem limit_cond_separated {G β γ : Type} [DecidableEq G] [DecidableEq β] [DecidableEq γ] [grp : AbelianGroup G]
    (LAS : Law (G × β)) (LBS : Law (G × γ)) :
    let J := LAS.prod LBS
    LimLe
      (fun M => 2 * (S M J (fun t => (grp.add t.1.1 t.2.1, (t.1.2, t.2.2))) - S M J (fun t => t.1.2) - S M J (fun t => t.2.2)) -
        (S M J (fun t => (t.1.1, t.1.2)) - S M J (fun t => t.1.2)) -
        (S M J (fun t => (t.2.1, t.2.2)) - S M J (fun t => t.2.2)))
      (fun M => (2 * S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1) - S M J (fun t => t.2.1)) +
        (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))) +
        (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))))
      J.pts.length := by
  intro J
  apply limLe_of_band _ _ 6
  intro M hM
  have h := cond_separated_band LAS LBS M hM
  show _ ≤ _ + ((6 : Nat) : Int) * (J.pts.length : Int)
  have e : ((6 : Nat) : Int) = 6 := rfl
  rw [e]
  exact h

theorem cond_scond_band {G β γ : Type} [DecidableEq G] [DecidableEq β] [DecidableEq γ] [grp : AbelianGroup G]
    (LAS : Law (G × β)) (LBS : Law (G × γ)) (M : Nat) (hM : 0 < M) :
    let J := LAS.prod LBS
    2 * Scond M J (fun t => (t.1.2, t.2.2)) (fun t => grp.add t.1.1 t.2.1) -
      Scond M J (fun t => t.1.2) (fun t => t.1.1) -
      Scond M J (fun t => t.2.2) (fun t => t.2.1) ≤
    (2 * S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1) - S M J (fun t => t.2.1)) +
      (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))) +
      (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))) +
      6 * (J.pts.length : Int) := by
  intro J
  have hc0 := (chain_band M J (fun t => (t.1.2, t.2.2)) (fun t => grp.add t.1.1 t.2.1) hM).1
  have hc1 := (chain_band M J (fun t => t.1.2) (fun t => t.1.1) hM).2
  have hc2 := (chain_band M J (fun t => t.2.2) (fun t => t.2.1) hM).2
  have hsw0 : S M J (fun t => ((t.1.2, t.2.2), grp.add t.1.1 t.2.1)) =
      S M J (fun t => (grp.add t.1.1 t.2.1, (t.1.2, t.2.2))) :=
    S_eq_of_iff M J _ _ (fun a b _ _ =>
      ⟨fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1,
       fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1⟩)
  have hsw1 : S M J (fun t => (t.1.2, t.1.1)) = S M J (fun t => (t.1.1, t.1.2)) :=
    S_eq_of_iff M J _ _ (fun a b _ _ =>
      ⟨fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1,
       fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1⟩)
  have hsw2 : S M J (fun t => (t.2.2, t.2.1)) = S M J (fun t => (t.2.1, t.2.2)) :=
    S_eq_of_iff M J _ _ (fun a b _ _ =>
      ⟨fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1,
       fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1⟩)
  rw [hsw0] at hc0
  rw [hsw1] at hc1
  rw [hsw2] at hc2
  have hsub := S_subadd_band M J (fun t => grp.add t.1.1 t.2.1) (fun t => (t.1.2, t.2.2)) hM
  omega

theorem limit_cond_scond {G β γ : Type} [DecidableEq G] [DecidableEq β] [DecidableEq γ] [grp : AbelianGroup G]
    (LAS : Law (G × β)) (LBS : Law (G × γ)) :
    let J := LAS.prod LBS
    LimLe
      (fun M => 2 * Scond M J (fun t => (t.1.2, t.2.2)) (fun t => grp.add t.1.1 t.2.1) -
        Scond M J (fun t => t.1.2) (fun t => t.1.1) -
        Scond M J (fun t => t.2.2) (fun t => t.2.1))
      (fun M => (2 * S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1) - S M J (fun t => t.2.1)) +
        (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))) +
        (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))))
      J.pts.length := by
  intro J
  apply limLe_of_band _ _ 6
  intro M hM
  have h := cond_scond_band LAS LBS M hM
  show _ ≤ _ + ((6 : Nat) : Int) * (J.pts.length : Int)
  have e : ((6 : Nat) : Int) = 6 := rfl
  rw [e]
  exact h

theorem cond_eqlaw_band {G β : Type} [DecidableEq G] [DecidableEq β] [grp : AbelianGroup G]
    (LAS : Law (G × β)) (M : Nat) (hM : 0 < M) :
    let J := LAS.prod LAS
    2 * (S M J (fun t => (grp.add t.1.1 t.2.1, (t.1.2, t.2.2))) - S M J (fun t => (t.1.2, t.2.2))) -
      2 * (S M J (fun t => (t.1.1, t.1.2)) - S M J (fun t => t.1.2)) ≤
    2 * (S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1)) +
      2 * (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))) +
      4 * (J.pts.length : Int) := by
  intro J
  have h := cond_band LAS LAS M hM
  have hp := pres_swap_pair LAS
  have hA : S M J (fun t => t.2.1) = S M J (fun t => t.1.1) :=
    S_pres M J _ hp (fun t => t.1.1)
  have hS : S M J (fun t => t.2.2) = S M J (fun t => t.1.2) :=
    S_pres M J _ hp (fun t => t.1.2)
  have hAS : S M J (fun t => (t.2.1, t.2.2)) = S M J (fun t => (t.1.1, t.1.2)) :=
    S_pres M J _ hp (fun t => (t.1.1, t.1.2))
  change 2 * (S M J (fun t => (grp.add t.1.1 t.2.1, (t.1.2, t.2.2))) - S M J (fun t => (t.1.2, t.2.2))) -
      (S M J (fun t => (t.1.1, t.1.2)) - S M J (fun t => t.1.2)) -
      (S M J (fun t => (t.2.1, t.2.2)) - S M J (fun t => t.2.2)) ≤
    (2 * S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1) - S M J (fun t => t.2.1)) +
      (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))) +
      (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))) +
      4 * (J.pts.length : Int) at h
  rw [hA, hS, hAS] at h
  omega

theorem limit_cond_eqlaw {G β : Type} [DecidableEq G] [DecidableEq β] [grp : AbelianGroup G]
    (LAS : Law (G × β)) :
    let J := LAS.prod LAS
    LimLe
      (fun M => 2 * (S M J (fun t => (grp.add t.1.1 t.2.1, (t.1.2, t.2.2))) - S M J (fun t => (t.1.2, t.2.2))) -
        2 * (S M J (fun t => (t.1.1, t.1.2)) - S M J (fun t => t.1.2)))
      (fun M => 2 * (S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1)) +
        2 * (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))))
      J.pts.length := by
  intro J
  apply limLe_of_band _ _ 4
  intro M hM
  have h := cond_eqlaw_band LAS M hM
  show _ ≤ _ + ((4 : Nat) : Int) * (J.pts.length : Int)
  have e : ((4 : Nat) : Int) = 4 := rfl
  rw [e]
  exact h

theorem cond_eqlaw_separated_band {G β : Type} [DecidableEq G] [DecidableEq β] [grp : AbelianGroup G]
    (LAS : Law (G × β)) (M : Nat) (hM : 0 < M) :
    let J := LAS.prod LAS
    2 * (S M J (fun t => (grp.add t.1.1 t.2.1, (t.1.2, t.2.2))) - 2 * S M J (fun t => t.1.2)) -
      2 * (S M J (fun t => (t.1.1, t.1.2)) - S M J (fun t => t.1.2)) ≤
    2 * (S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1)) +
      2 * (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))) +
      6 * (J.pts.length : Int) := by
  intro J
  have h := cond_separated_band LAS LAS M hM
  have hp := pres_swap_pair LAS
  have hA : S M J (fun t => t.2.1) = S M J (fun t => t.1.1) :=
    S_pres M J _ hp (fun t => t.1.1)
  have hS : S M J (fun t => t.2.2) = S M J (fun t => t.1.2) :=
    S_pres M J _ hp (fun t => t.1.2)
  have hAS : S M J (fun t => (t.2.1, t.2.2)) = S M J (fun t => (t.1.1, t.1.2)) :=
    S_pres M J _ hp (fun t => (t.1.1, t.1.2))
  change 2 * (S M J (fun t => (grp.add t.1.1 t.2.1, (t.1.2, t.2.2))) - S M J (fun t => t.1.2) - S M J (fun t => t.2.2)) -
      (S M J (fun t => (t.1.1, t.1.2)) - S M J (fun t => t.1.2)) -
      (S M J (fun t => (t.2.1, t.2.2)) - S M J (fun t => t.2.2)) ≤
    (2 * S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1) - S M J (fun t => t.2.1)) +
      (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))) +
      (S M J (fun t => t.2.1) + S M J (fun t => t.2.2) - S M J (fun t => (t.2.1, t.2.2))) +
      6 * (J.pts.length : Int) at h
  rw [hA, hS, hAS] at h
  omega

theorem limit_cond_eqlaw_separated {G β : Type} [DecidableEq G] [DecidableEq β] [grp : AbelianGroup G]
    (LAS : Law (G × β)) :
    let J := LAS.prod LAS
    LimLe
      (fun M => 2 * (S M J (fun t => (grp.add t.1.1 t.2.1, (t.1.2, t.2.2))) - 2 * S M J (fun t => t.1.2)) -
        2 * (S M J (fun t => (t.1.1, t.1.2)) - S M J (fun t => t.1.2)))
      (fun M => 2 * (S M J (fun t => grp.add t.1.1 t.2.1) - S M J (fun t => t.1.1)) +
        2 * (S M J (fun t => t.1.1) + S M J (fun t => t.1.2) - S M J (fun t => (t.1.1, t.1.2))))
      J.pts.length := by
  intro J
  apply limLe_of_band _ _ 6
  intro M hM
  have h := cond_eqlaw_separated_band LAS M hM
  show _ ≤ _ + ((6 : Nat) : Int) * (J.pts.length : Int)
  have e : ((6 : Nat) : Int) = 6 := rfl
  rw [e]
  exact h

theorem conv_plus_band {G : Type} [DecidableEq G] [grp : AbelianGroup G]
    (L0 LY LZ : Law G) (M : Nat) (hM : 0 < M) :
    let J := (L0.prod LY).prod LZ
    (2 * S M J (fun t => grp.add (grp.add t.1.1 t.1.2) t.2) - S M J (fun t => t.1.1) -
        S M J (fun t => grp.add t.1.2 t.2)) -
      (2 * S M J (fun t => grp.add t.1.1 t.1.2) - S M J (fun t => t.1.1) - S M J (fun t => t.1.2)) ≤
    (S M J (fun t => grp.add t.1.2 t.2) - S M J (fun t => t.1.2)) + 12 * (J.pts.length : Int) := by
  intro J
  have hkv := kv_band L0 LY LZ M hM
  change S M J (fun t => grp.add (grp.add t.1.1 t.1.2) t.2) + S M J (fun t => t.1.2) ≤
    S M J (fun t => grp.add t.1.1 t.1.2) + S M J (fun t => grp.add t.1.2 t.2) + 6 * (J.pts.length : Int) at hkv
  omega

theorem limit_conv_plus {G : Type} [DecidableEq G] [grp : AbelianGroup G]
    (L0 LY LZ : Law G) :
    let J := (L0.prod LY).prod LZ
    LimLe
      (fun M => (2 * S M J (fun t => grp.add (grp.add t.1.1 t.1.2) t.2) - S M J (fun t => t.1.1) -
          S M J (fun t => grp.add t.1.2 t.2)) -
        (2 * S M J (fun t => grp.add t.1.1 t.1.2) - S M J (fun t => t.1.1) - S M J (fun t => t.1.2)))
      (fun M => S M J (fun t => grp.add t.1.2 t.2) - S M J (fun t => t.1.2))
      J.pts.length := by
  intro J
  apply limLe_of_band _ _ 12
  intro M hM
  have h := conv_plus_band L0 LY LZ M hM
  show _ ≤ _ + ((12 : Nat) : Int) * (J.pts.length : Int)
  have e : ((12 : Nat) : Int) = 12 := rfl
  rw [e]
  exact h

end PairDecrementAuxW11
