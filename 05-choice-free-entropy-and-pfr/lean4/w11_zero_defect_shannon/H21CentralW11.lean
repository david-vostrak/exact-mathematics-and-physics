-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import GibbsW10
import EntropyW10
import FarkasTransferW10
import H21ConcreteW10
import LimitOrderW11

namespace H21CentralW11

open FlogW10 GibbsW10 EntropyW10 FarkasTransferW10 H21ConcreteW10 LimitOrderW11

theorem inv_mul_cancel_left_na {G : Type} [grp : NonAbelianGroup G] (a b : G) :
    grp.mul (grp.inv a) (grp.mul a b) = b := by
  rw [← grp.mul_assoc, grp.inv_mul, grp.one_mul]

theorem mul_inv_cancel_right_na {G : Type} [grp : NonAbelianGroup G] (a b : G) :
    grp.mul (grp.mul a b) (grp.inv b) = a := by
  rw [grp.mul_assoc, grp.mul_inv, grp.mul_one]

theorem tri_conj {G : Type} [grp : NonAbelianGroup G] (x y z : G) :
    grp.mul (grp.mul x y) z = grp.mul (grp.mul x z) (grp.mul (grp.inv z) (grp.mul y z)) := by
  rw [grp.mul_assoc x z, na_inv_mul_cancel_left, grp.mul_assoc]

theorem concrete_theorem_H2_1_central_on_Law {G H : Type} [DecidableEq G] [DecidableEq H]
    [gG : NonAbelianGroup G] [gH : NonAbelianGroup H]
    (π : G → H) (hπ : ∀ a b, π (gG.mul a b) = gH.mul (π a) (π b))
    (hconj : ∀ x x' y : G, π x = π x' → gG.mul (gG.inv x) (gG.mul y x) = gG.mul (gG.inv x') (gG.mul y x'))
    (M : Nat) (L : Law G) (hM : 0 < M) :
    let J := h21Join L π
    let X1 : (G × G) × G → G := fun t => t.1.1
    let Y1 : (G × G) × G → G := fun t => t.1.2
    let X2 : (G × G) × G → G := fun t => t.2
    let Q1 : (G × G) × G → H := fun t => π (X1 t)
    let S12 : (G × G) × G → G := fun t => gG.mul (X1 t) (X2 t)
    let R1 : (G × G) × G → G := fun t => gG.mul (X1 t) (Y1 t)
    (S M J (fun t => (R1 t, Q1 t)) - S M J X1) ≤
      2 * ((S M J S12 - S M J X1) - (S M J (fun t => π (S12 t)) - S M J Q1)) +
      14 * (J.pts.length : Int) := by
  intro J X1 Y1 X2 Q1 S12 R1
  let Q2  : (G × G) × G → H := fun t => π (X2 t)
  let QS  : (G × G) × G → H := fun t => π (S12 t)
  let Sy2 : (G × G) × G → G := fun t => gG.mul (Y1 t) (X2 t)
  let T   : (G × G) × G → G := fun t => gG.mul (R1 t) (X2 t)
  have hQ_eq : S M J Q2 = S M J Q1 := (S_h21Join_eq_X1_X2 M L π π hM).symm
  have hX_eq12 : S M J X2 = S M J X1 := (S_h21Join_eq_X1_X2 M L π id hM).symm
  have hX_eq1Y : S M J Y1 = S M J X1 := (S_h21Join_eq_X1_Y1 M L π id).symm
  let v : Nat → Int := fun i =>
    match i with
    | 0 => S M J X1
    | 1 => S M J Q1
    | 2 => S M J S12
    | 3 => S M J QS
    | 4 => S M J (fun t => (S12 t, Q1 t, Q2 t))
    | 5 => S M J (fun t => (R1 t, Q1 t))
    | 6 => S M J (fun t => (T t, Q1 t, Q2 t))
    | _ => 0
  have hT6 := farkas_transfer_concrete_entropy M J h2GenuineTarget h2GenuineUbRows [] v
    h2Genuine_farkas_cert.1 ?_ (fun _ h => by cases h)
  · rw [h2Genuine_farkas_cert.2] at hT6
    change 1 * S M J (fun t => (R1 t, Q1 t)) +
      (1 * S M J X1 + (-2 * S M J S12 + (2 * S M J (fun t => π (S12 t)) + (-2 * S M J Q1 + 0)))) ≤
      14 * (J.pts.length : Int) at hT6
    omega
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    ·
      have hsub := submod_band M J S12 QS (fun t => (Q1 t, Q2 t)) hM
      have h1 : S M J (fun t => (S12 t, QS t)) = S M J S12 :=
        S_det_add M J S12 π
      have h2 : S M J (fun t => (QS t, (Q1 t, Q2 t))) = S M J (fun t => (Q1 t, Q2 t)) :=
        S_eq_of_iff M J _ _ (fun a b _ _ => by
          constructor
          · intro h; exact (Prod.mk.inj h).2
          · intro h
            have hq1 := (Prod.mk.inj h).1; have hq2 := (Prod.mk.inj h).2
            refine Prod.ext ?_ h
            dsimp only [QS, S12, Q1, Q2] at *
            rw [hπ, hπ, hq1, hq2])
      have h3 : S M J (fun t => (S12 t, QS t, (Q1 t, Q2 t))) = S M J (fun t => (S12 t, Q1 t, Q2 t)) :=
        S_eq_of_iff M J _ _ (fun a b _ _ => by
          constructor
          · intro h
            exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
          · intro h
            have hs := (Prod.mk.inj h).1; have hq := (Prod.mk.inj h).2
            exact Prod.ext hs (Prod.ext (by dsimp only [QS]; rw [hs]) hq))
      rw [h1, h2, h3] at hsub
      have hQ12 := (S_prod_pair_band M (condJoin L π) L (fun p => π p.1) π hM).2
      change S M J (fun t => (Q1 t, Q2 t)) ≤ S M J Q1 + S M J Q2 + (J.pts.length : Int) at hQ12
      rw [hQ_eq] at hQ12
      change 1 * S M J (fun t => (S12 t, Q1 t, Q2 t)) +
        (1 * S M J QS + (-1 * S M J S12 + (-2 * S M J Q1 + 0))) ≤ 3 * (J.pts.length : Int)
      omega
    · rcases List.mem_cons.mp hr with rfl | hr
      ·
        have hsub := submod_band M J (fun t => (S12 t, Y1 t)) (fun t => (T t, Q1 t, Q2 t))
          (fun t => (Sy2 t, X1 t)) hM
        have hfg : S M J (fun t => ((S12 t, Y1 t), (T t, Q1 t, Q2 t))) =
            S M J (fun t => ((S12 t, Q1 t, Q2 t), Y1 t)) :=
          S_eq_of_iff M J _ _ (fun a b _ _ => by
            constructor
            · intro h
              have hS := (Prod.mk.inj (Prod.mk.inj h).1).1
              have hY := (Prod.mk.inj (Prod.mk.inj h).1).2
              have hQ := (Prod.mk.inj (Prod.mk.inj h).2).2
              exact Prod.ext (Prod.ext hS hQ) hY
            · intro h
              have hS := (Prod.mk.inj (Prod.mk.inj h).1).1
              have hQ := (Prod.mk.inj (Prod.mk.inj h).1).2
              have hY := (Prod.mk.inj h).2
              refine Prod.ext (Prod.ext hS hY) (Prod.ext ?_ hQ)
              have hQ2 : π (X2 b) = π (X2 a) := (Prod.mk.inj hQ).2
              dsimp only [T, R1, S12] at *
              calc gG.mul (gG.mul (X1 b) (Y1 b)) (X2 b)
                  = gG.mul (gG.mul (X1 b) (X2 b)) (gG.mul (gG.inv (X2 b)) (gG.mul (Y1 b) (X2 b))) := tri_conj _ _ _
                _ = gG.mul (gG.mul (X1 a) (X2 a)) (gG.mul (gG.inv (X2 b)) (gG.mul (Y1 a) (X2 b))) := by rw [hS, hY]
                _ = gG.mul (gG.mul (X1 a) (X2 a)) (gG.mul (gG.inv (X2 a)) (gG.mul (Y1 a) (X2 a))) := by
                      rw [hconj (X2 b) (X2 a) (Y1 a) hQ2]
                _ = gG.mul (gG.mul (X1 a) (Y1 a)) (X2 a) := (tri_conj _ _ _).symm)
        have hgh : S M J (fun t => ((T t, Q1 t, Q2 t), (Sy2 t, X1 t))) =
            S M J (fun t => ((Sy2 t, Q1 t, Q2 t), X1 t)) :=
          S_eq_of_iff M J _ _ (fun a b _ _ => by
            constructor
            · intro h
              have hQ := (Prod.mk.inj (Prod.mk.inj h).1).2
              have hSy := (Prod.mk.inj (Prod.mk.inj h).2).1
              have hX := (Prod.mk.inj (Prod.mk.inj h).2).2
              exact Prod.ext (Prod.ext hSy hQ) hX
            · intro h
              have hSy := (Prod.mk.inj (Prod.mk.inj h).1).1
              have hQ  := (Prod.mk.inj (Prod.mk.inj h).1).2
              have hX  := (Prod.mk.inj h).2
              refine Prod.ext (Prod.ext ?_ hQ) (Prod.ext hSy hX)
              dsimp only [T, R1, Sy2] at *
              calc gG.mul (gG.mul (X1 b) (Y1 b)) (X2 b)
                  = gG.mul (X1 b) (gG.mul (Y1 b) (X2 b)) := gG.mul_assoc _ _ _
                _ = gG.mul (X1 a) (gG.mul (Y1 a) (X2 a)) := by rw [hX, hSy]
                _ = gG.mul (gG.mul (X1 a) (Y1 a)) (X2 a) := (gG.mul_assoc _ _ _).symm)
        have hfgh : S M J (fun t => ((S12 t, Y1 t), (T t, Q1 t, Q2 t), (Sy2 t, X1 t))) = S M J id :=
          S_eq_of_iff M J _ _ (fun a b _ _ => by
            constructor
            · intro h
              have hS := (Prod.mk.inj (Prod.mk.inj h).1).1
              have hY := (Prod.mk.inj (Prod.mk.inj h).1).2
              have hX := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
              have hX2 : X2 b = X2 a := by
                have hc := congrArg (fun z => gG.mul (gG.inv (X1 b)) z) hS
                dsimp only [S12] at hc
                rw [inv_mul_cancel_left_na, hX, inv_mul_cancel_left_na] at hc
                exact hc
              exact Prod.ext (Prod.ext hX hY) hX2
            · intro h
              have hba : b = a := h
              rw [hba])
        rw [hfg, hgh, hfgh] at hsub
        have hsym : S M J (fun t => ((Sy2 t, Q1 t, Q2 t), X1 t)) =
            S M J (fun t => ((S12 t, Q1 t, Q2 t), Y1 t)) := by
          have hpi_eq : S M J (fun t => ((Sy2 t, Q1 t, Q2 t), X1 t)) =
              S M J (fun t => ((gG.mul t.1.2 t.2, π t.1.2, π t.2), t.1.1)) :=
            S_eq_of_iff M J _ _ (fun a b ha hb => by
              have hpa := (h21Join_mem_props L π ha).2.2.2
              have hpb := (h21Join_mem_props L π hb).2.2.2
              dsimp only [Sy2, Q1, Q2, X1, Y1, X2]
              rw [hpa, hpb])
          rw [hpi_eq]
          exact S_h21Join_swap_X1_Y1 M L π (fun t => ((S12 t, Q1 t, Q2 t), Y1 t))
        rw [hsym] at hsub
        have hchA := (chain_band M J (fun t => ((S12 t, Q2 t), Q1 t)) Y1 hM).2
        have hperm1 : S M J (fun t => (((S12 t, Q2 t), Q1 t), Y1 t)) =
            S M J (fun t => ((S12 t, Q1 t, Q2 t), Y1 t)) :=
          S_eq_of_iff M J _ _ (fun a b _ _ => by
            constructor
            · intro h
              have h1 := (Prod.mk.inj h).1; have hY := (Prod.mk.inj h).2
              have hS := (Prod.mk.inj (Prod.mk.inj h1).1).1
              have hQ2 := (Prod.mk.inj (Prod.mk.inj h1).1).2
              have hQ1 := (Prod.mk.inj h1).2
              exact Prod.ext (Prod.ext hS (Prod.ext hQ1 hQ2)) hY
            · intro h
              have h1 := (Prod.mk.inj h).1; have hY := (Prod.mk.inj h).2
              have hS := (Prod.mk.inj h1).1
              have hQ1 := (Prod.mk.inj (Prod.mk.inj h1).2).1
              have hQ2 := (Prod.mk.inj (Prod.mk.inj h1).2).2
              exact Prod.ext (Prod.ext (Prod.ext hS hQ2) hQ1) hY)
        have hperm2 : S M J (fun t => ((S12 t, Q2 t), Q1 t)) = S M J (fun t => (S12 t, Q1 t, Q2 t)) :=
          S_eq_of_iff M J _ _ (fun a b _ _ => by
            constructor
            · intro h
              exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1
                (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj (Prod.mk.inj h).1).2)
            · intro h
              exact Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
                (Prod.mk.inj (Prod.mk.inj h).2).1)
        have hJ2 := Scond_h21Join_cond_indep M L π (fun p => (gG.mul p.1 p.2, π p.2)) id hM
        have hchQ := (chain_band M J Q1 Y1 hM).1
        have hQY : S M J (fun t => (Q1 t, Y1 t)) = S M J Y1 :=
          S_eq_of_iff M J _ _ (fun a b ha hb => by
            have hpa := (h21Join_mem_props L π ha).2.2.2
            have hpb := (h21Join_mem_props L π hb).2.2.2
            constructor
            · intro h; exact (Prod.mk.inj h).2
            · intro h
              refine Prod.ext ?_ h
              dsimp only [Q1, X1, Y1] at *
              rw [hpa, hpb, h])
        rw [hQY, hX_eq1Y] at hchQ
        rw [hperm1, hperm2] at hchA
        change Scond M J (fun t => ((S12 t, Q2 t), Q1 t)) Y1 = Scond M J Q1 Y1 at hJ2
        rw [hJ2] at hchA
        have hJ1_id := (S_prod_pair_band M (condJoin L π) L id id hM).1
        change S M J Prod.fst + S M J X2 ≤ S M J id at hJ1_id
        have hXY_lb : S M J X1 + S M J Y1 ≤ S M J Prod.fst + S M J Q1 + (J.pts.length : Int) := by
          have h1W : (J.pts.length : Int) = sumInt (J.pts.map (fun _ => (1 : Int))) := by
            rw [sumInt_map_const, Int.mul_one]
          unfold S
          rw [h1W, ← sumInt_map_add, ← sumInt_map_add, ← sumInt_map_add]
          apply sumInt_map_le
          intro t ht
          have ht1 : t.1.1 ∈ L.pts := (h21Join_mem_props L π ht).1
          have hdvd : countEq L.pts π (π t.1.1) ∣ prodNat L.pts (fun x => countEq L.pts π (π x)) :=
            dvd_prodNat_of_mem ht1
          have hind := countEq_h21Join_cond_indep L π (fun p => p.1) id t.1.1 (π t.1.1) t.1.2 hdvd
          change countEq J.pts (fun r => ((r.1.1, π r.1.1), r.1.2)) ((t.1.1, π t.1.1), t.1.2) *
              countEq J.pts Q1 (Q1 t) =
            countEq J.pts (fun r => (r.1.1, π r.1.1)) (t.1.1, π t.1.1) *
              countEq J.pts (fun r => (π r.1.1, r.1.2)) (π t.1.1, t.1.2) at hind
          have hc_eq1 : countEq J.pts (fun r => ((r.1.1, π r.1.1), r.1.2)) ((t.1.1, π t.1.1), t.1.2) =
              countEq J.pts Prod.fst t.1 :=
            countEq_eq_of_iff J.pts _ _ _ _ (fun r _ => by
              constructor
              · intro h; exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2
              · intro h
                have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
                exact Prod.ext (Prod.ext h1 (congrArg π h1)) h2)
          have hc_eq2 : countEq J.pts (fun r => (r.1.1, π r.1.1)) (t.1.1, π t.1.1) =
              countEq J.pts X1 t.1.1 :=
            countEq_eq_of_iff J.pts _ _ _ _ (fun r _ =>
              ⟨fun h => (Prod.mk.inj h).1, fun h => Prod.ext h (congrArg π h)⟩)
          have hc_eq3 : countEq J.pts (fun r => (π r.1.1, r.1.2)) (π t.1.1, t.1.2) =
              countEq J.pts Y1 t.1.2 :=
            countEq_eq_of_iff J.pts _ _ _ _ (fun r hr => by
              have hpt := (h21Join_mem_props L π ht).2.2.2
              have hpr := (h21Join_mem_props L π hr).2.2.2
              constructor
              · intro h; exact (Prod.mk.inj h).2
              · intro h; dsimp only [Y1] at h; exact Prod.ext (by rw [hpr, hpt, h]) h)
          rw [hc_eq1, hc_eq2, hc_eq3] at hind
          have hL4 := flog_mul_ge M J.pts.length (countEq J.pts X1 t.1.1)
            J.pts.length (countEq J.pts Y1 t.1.2)
            hM J.hpos (countEq_pos_of_mem ht) J.hpos (countEq_pos_of_mem ht)
          have hL5 := flog_mul_le M J.pts.length (countEq J.pts Prod.fst t.1)
            J.pts.length (countEq J.pts Q1 (Q1 t))
            hM J.hpos (countEq_pos_of_mem ht) J.hpos (countEq_pos_of_mem ht)
          change countEq J.pts Prod.fst t.1 * countEq J.pts Q1 (Q1 t) =
            countEq J.pts X1 t.1.1 * countEq J.pts Y1 t.1.2 at hind
          rw [← hind] at hL4
          exact Int.le_trans hL4 hL5
        change 1 * S M J (fun t => (T t, Q1 t, Q2 t)) +
          (1 * S M J X1 + (1 * S M J Q1 + (-2 * S M J (fun t => (S12 t, Q1 t, Q2 t)) + 0))) ≤
          5 * (J.pts.length : Int)
        omega
      · rcases List.mem_cons.mp hr with rfl | hr
        ·
          have hsub := submod_band M J T (fun t => (Q1 t, Q2 t)) X2 hM
          have hfg : S M J (fun t => (T t, (Q1 t, Q2 t))) = S M J (fun t => (T t, Q1 t, Q2 t)) := rfl
          have hgh : S M J (fun t => ((Q1 t, Q2 t), X2 t)) = S M J (fun t => (Q1 t, X2 t)) :=
            S_eq_of_iff M J _ _ (fun a b _ _ => by
              constructor
              · intro h; exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2
              · intro h
                have hq1 := (Prod.mk.inj h).1; have hx2 := (Prod.mk.inj h).2
                exact Prod.ext (Prod.ext hq1 (by dsimp only [Q2]; rw [hx2])) hx2)
          have hfgh : S M J (fun t => (T t, (Q1 t, Q2 t), X2 t)) = S M J (fun t => ((R1 t, Q1 t), X2 t)) :=
            S_eq_of_iff M J _ _ (fun a b _ _ => by
              constructor
              · intro h
                have hT := (Prod.mk.inj h).1
                have hq1 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1
                have hx2 := (Prod.mk.inj (Prod.mk.inj h).2).2
                have hR1 : R1 b = R1 a := by
                  have hc := congrArg (fun z => gG.mul z (gG.inv (X2 b))) hT
                  dsimp only [T] at hc
                  rw [mul_inv_cancel_right_na, hx2, mul_inv_cancel_right_na] at hc
                  exact hc
                exact Prod.ext (Prod.ext hR1 hq1) hx2
              · intro h
                have hR1 := (Prod.mk.inj (Prod.mk.inj h).1).1
                have hq1 := (Prod.mk.inj (Prod.mk.inj h).1).2
                have hx2 := (Prod.mk.inj h).2
                exact Prod.ext (by dsimp only [T]; rw [hR1, hx2])
                  (Prod.ext (Prod.ext hq1 (by dsimp only [Q2]; rw [hx2])) hx2))
          rw [hfg, hgh, hfgh] at hsub
          have hind_RQ_X2 := (S_prod_pair_band M (condJoin L π) L (fun p => (gG.mul p.1 p.2, π p.1)) id hM).1
          change S M J (fun t => (R1 t, Q1 t)) + S M J X2 ≤ S M J (fun t => ((R1 t, Q1 t), X2 t)) at hind_RQ_X2
          have hind_Q1_Q2 := (S_prod_pair_band M (condJoin L π) L (fun p => π p.1) π hM).1
          change S M J Q1 + S M J Q2 ≤ S M J (fun t => (Q1 t, Q2 t)) at hind_Q1_Q2
          have hind_Q1_X2 := (S_prod_pair_band M (condJoin L π) L (fun p => π p.1) id hM).2
          change S M J (fun t => (Q1 t, X2 t)) ≤ S M J Q1 + S M J X2 + (J.pts.length : Int) at hind_Q1_X2
          change 1 * S M J (fun t => (R1 t, Q1 t)) +
            (1 * S M J Q1 + (-1 * S M J (fun t => (T t, Q1 t, Q2 t)) + 0)) ≤
            3 * (J.pts.length : Int)
          omega
        · cases hr

theorem limit_H2_1_central {G H : Type} [DecidableEq G] [DecidableEq H]
    [gG : NonAbelianGroup G] [gH : NonAbelianGroup H]
    (π : G → H) (hπ : ∀ a b, π (gG.mul a b) = gH.mul (π a) (π b))
    (hconj : ∀ x x' y : G, π x = π x' → gG.mul (gG.inv x) (gG.mul y x) = gG.mul (gG.inv x') (gG.mul y x'))
    (L : Law G) :
    LimLe
      (fun M => S M (h21Join L π) (fun t => (gG.mul t.1.1 t.1.2, π t.1.1)) -
        S M (h21Join L π) (fun t => t.1.1))
      (fun M => 2 * ((S M (h21Join L π) (fun t => gG.mul t.1.1 t.2) - S M (h21Join L π) (fun t => t.1.1)) -
        (S M (h21Join L π) (fun t => π (gG.mul t.1.1 t.2)) - S M (h21Join L π) (fun t => π t.1.1))))
      (h21Join L π).pts.length := by
  apply limLe_of_band _ _ 14
  intro M hM
  exact concrete_theorem_H2_1_central_on_Law π hπ hconj M L hM

theorem eq_inv_of_mul_eq_one {G : Type} [grp : NonAbelianGroup G] (a b : G) (h : grp.mul a b = grp.one) :
    a = grp.inv b := by
  calc a = grp.mul a grp.one := (grp.mul_one a).symm
    _ = grp.mul a (grp.mul b (grp.inv b)) := by rw [grp.mul_inv]
    _ = grp.mul (grp.mul a b) (grp.inv b) := (grp.mul_assoc _ _ _).symm
    _ = grp.inv b := by rw [h, grp.one_mul]

theorem inv_mul_rev {G : Type} [grp : NonAbelianGroup G] (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv b) (grp.inv a) := by
  have h : grp.mul (grp.mul (grp.inv b) (grp.inv a)) (grp.mul a b) = grp.one := by
    rw [grp.mul_assoc, ← grp.mul_assoc (grp.inv a) a b, grp.inv_mul, grp.one_mul, grp.inv_mul]
  exact (eq_inv_of_mul_eq_one _ _ h).symm

theorem hom_one {G H : Type} [gG : NonAbelianGroup G] [gH : NonAbelianGroup H] (π : G → H)
    (hπ : ∀ a b, π (gG.mul a b) = gH.mul (π a) (π b)) : π gG.one = gH.one := by
  have h := hπ gG.one gG.one
  rw [gG.one_mul] at h
  have h2 := congrArg (gH.mul (gH.inv (π gG.one))) h
  rw [gH.inv_mul, inv_mul_cancel_left_na] at h2
  exact h2.symm

theorem hom_inv {G H : Type} [gG : NonAbelianGroup G] [gH : NonAbelianGroup H] (π : G → H)
    (hπ : ∀ a b, π (gG.mul a b) = gH.mul (π a) (π b)) (x : G) : π (gG.inv x) = gH.inv (π x) := by
  apply eq_inv_of_mul_eq_one
  rw [← hπ, gG.inv_mul, hom_one π hπ]

theorem conj_coset_of_central {G H : Type} [gG : NonAbelianGroup G] [gH : NonAbelianGroup H] (π : G → H)
    (hπ : ∀ a b, π (gG.mul a b) = gH.mul (π a) (π b))
    (hcen : ∀ n g : G, π n = gH.one → gG.mul g n = gG.mul n g) :
    ∀ x x' y : G, π x = π x' → gG.mul (gG.inv x) (gG.mul y x) = gG.mul (gG.inv x') (gG.mul y x') := by
  intro x x' y hxx
  let n := gG.mul (gG.inv x) x'
  have hn : π n = gH.one := by
    show π (gG.mul (gG.inv x) x') = gH.one
    rw [hπ, hom_inv π hπ, ← hxx, gH.inv_mul]
  have hx' : gG.mul x n = x' := na_inv_mul_cancel_left x x'
  let c := gG.mul (gG.inv x) (gG.mul y x)
  have hcn : gG.mul c n = gG.mul (gG.inv x) (gG.mul y (gG.mul x n)) := by
    show gG.mul (gG.mul (gG.inv x) (gG.mul y x)) n = _
    rw [gG.mul_assoc, gG.mul_assoc]
  calc c = gG.mul (gG.inv n) (gG.mul n c) := (inv_mul_cancel_left_na n c).symm
    _ = gG.mul (gG.inv n) (gG.mul c n) := by rw [hcen n c hn]
    _ = gG.mul (gG.inv n) (gG.mul (gG.inv x) (gG.mul y (gG.mul x n))) := by rw [hcn]
    _ = gG.mul (gG.mul (gG.inv n) (gG.inv x)) (gG.mul y (gG.mul x n)) := (gG.mul_assoc _ _ _).symm
    _ = gG.mul (gG.inv (gG.mul x n)) (gG.mul y (gG.mul x n)) := by rw [inv_mul_rev x n]
    _ = gG.mul (gG.inv x') (gG.mul y x') := by rw [hx']

theorem limit_H2_1_central_kernel {G H : Type} [DecidableEq G] [DecidableEq H]
    [gG : NonAbelianGroup G] [gH : NonAbelianGroup H]
    (π : G → H) (hπ : ∀ a b, π (gG.mul a b) = gH.mul (π a) (π b))
    (hcen : ∀ n g : G, π n = gH.one → gG.mul g n = gG.mul n g) (L : Law G) :
    LimLe
      (fun M => S M (h21Join L π) (fun t => (gG.mul t.1.1 t.1.2, π t.1.1)) -
        S M (h21Join L π) (fun t => t.1.1))
      (fun M => 2 * ((S M (h21Join L π) (fun t => gG.mul t.1.1 t.2) - S M (h21Join L π) (fun t => t.1.1)) -
        (S M (h21Join L π) (fun t => π (gG.mul t.1.1 t.2)) - S M (h21Join L π) (fun t => π t.1.1))))
      (h21Join L π).pts.length :=
  limit_H2_1_central π hπ (conj_coset_of_central π hπ hcen) L

end H21CentralW11
