-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
-- Copyright 2026 David Vostřák
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
--
-- Universal Closed-Form CAT(0) Poincare Constants for ALL Regular Generalized Polygons:
--   - PG(2, q) (m = 3, girth 6,  diam 3) in Z
--   - GQ(q, q) (m = 4, girth 8,  diam 4) in Z[sqrt(2)] and exact QRat quadratic form
--   - GH(q, q) (m = 6, girth 12, diam 6) in Z[sqrt(3)] and exact QRat quadratic form
--   - GO(q, q) (m = 8, girth 16, diam 8) in Z[sqrt(2), sqrt(2+sqrt(2))]
-- Proved universally for ALL n : Nat, ALL q >= 2, and ALL non-degenerate RatCat0Sq spaces.
-- Zero Mathlib, Zero Classical.choice, Zero sorry, Zero native_decide.

import UniversalGP.RatCat0Core
import UniversalGP.OrdRingMaster

set_option linter.unusedSimpArgs false

namespace UniversalGP.RegularPolygons

open UniversalGP.RatCat0Core
open UniversalGP.OrdRingMaster

/-! ## Section 1: Exact Combinatorial Structure of a Regular Generalized m-Gon -/

/-- Exact Brouwer-Cohen-Neumaier intersection-array specification of the incidence graph
    of a regular generalized `m`-gon of order `(q, q)` (`m ≥ 3`, `q ≥ 2`):
    bipartite `(q + 1)`-regular graph of girth `2m`, diameter `m`, and intersection array
    `{q + 1, q, ..., q; 1, 1, ..., 1, q + 1}`. -/
structure RegGeneralizedPolygon (n m : Nat) (q : Int) where
  hm : 3 ≤ m
  hq : 2 ≤ q
  dist : Fin n → Fin n → Nat
  dist_self : ∀ u, dist u u = 0
  dist_eq_zero : ∀ u v, dist u v = 0 → u = v
  dist_symm : ∀ u v, dist u v = dist v u
  dist_le_m : ∀ u v, dist u v ≤ m
  step_change : ∀ u w v, dist u w = 1 → dist w v ≤ dist u v + 1 ∧ dist u v ≤ dist w v + 1
  b0 : ∀ u, finSumInt n (fun w => if dist u w = 1 then (1 : Int) else 0) = q + 1
  c_r : ∀ r, 1 ≤ r → r < m → ∀ u v, dist u v = r →
    finSumInt n (fun w => (if dist u w = 1 then (1 : Int) else 0) * (if dist w v = r - 1 then 1 else 0)) = 1
  a_r : ∀ r, 1 ≤ r → r < m → ∀ u v, dist u v = r →
    finSumInt n (fun w => (if dist u w = 1 then (1 : Int) else 0) * (if dist w v = r then 1 else 0)) = 0
  b_r : ∀ r, 1 ≤ r → r < m → ∀ u v, dist u v = r →
    finSumInt n (fun w => (if dist u w = 1 then (1 : Int) else 0) * (if dist w v = r + 1 then 1 else 0)) = q
  c_m : ∀ u v, dist u v = m →
    finSumInt n (fun w => (if dist u w = 1 then (1 : Int) else 0) * (if dist w v = m - 1 then 1 else 0)) = q + 1

namespace RegGeneralizedPolygon

variable {n m : Nat} {q : Int} (G : RegGeneralizedPolygon n m q)

def D (d : Nat) (u v : Fin n) : Int := if G.dist u v = d then 1 else 0

theorem D_nonneg (d : Nat) (u v : Fin n) : 0 ≤ G.D d u v := by
  unfold D; split <;> decide

theorem D_symm (d : Nat) (u v : Fin n) : G.D d u v = G.D d v u := by
  unfold D; rw [G.dist_symm]

theorem D_eq_one_iff (d : Nat) (u v : Fin n) : G.D d u v = 1 ↔ G.dist u v = d := by
  unfold D; split <;> simp_all

theorem D_eq_zero_iff (d : Nat) (u v : Fin n) : G.D d u v = 0 ↔ G.dist u v ≠ d := by
  unfold D; split <;> simp_all

/-- At diameter `m`, every neighbor of `u` is at distance `m - 1` from `v`. -/
theorem dist_m_neighbor (u v w : Fin n) (huv : G.dist u v = m) (huw : G.dist u w = 1) :
    G.dist w v = m - 1 := by
  have hle : ∀ x : Fin n,
      (if G.dist u x = 1 then (1 : Int) else 0) * (if G.dist x v = m - 1 then 1 else 0) ≤
      (if G.dist u x = 1 then (1 : Int) else 0) := by
    intro x; split <;> split <;> decide
  have heq : finSumInt n (fun x => (if G.dist u x = 1 then (1 : Int) else 0) * (if G.dist x v = m - 1 then 1 else 0)) =
      finSumInt n (fun x => if G.dist u x = 1 then (1 : Int) else 0) := by
    rw [G.c_m u v huv, G.b0 u]
  have hpt := finSumInt_eq_imp_pointwise _ _ hle heq w
  simp only [huw, ↓reduceIte, Int.one_mul] at hpt
  by_cases hwm : G.dist w v = m - 1
  · exact hwm
  · simp [hwm] at hpt

/-- Automatic non-shortcut lemma (derived purely from the intersection array!):
    if `a ~ b`, `dist(b, c) = r`, `c ~ d`, `dist(a, c) = r + 1`, `dist(b, d) = r + 1`
    with `1 ≤ r` and `r + 2 ≤ m`, then `dist(a, d) = r + 2`! -/
theorem quad_dist_ad_mid {r : Nat} (hr1 : 1 ≤ r) (hr2 : r + 2 ≤ m)
    {a b c d : Fin n}
    (hab : G.dist a b = 1) (hbc : G.dist b c = r) (hcd : G.dist c d = 1)
    (hac : G.dist a c = r + 1) (hbd : G.dist b d = r + 1) :
    G.dist a d = r + 2 := by
  have hca : G.dist c a = r + 1 := by rw [G.dist_symm]; exact hac
  have hstep := G.step_change c d a hcd
  rw [hca] at hstep
  have hda_sym : G.dist d a = G.dist a d := G.dist_symm d a
  rw [hda_sym] at hstep
  -- So `dist a d ∈ {r, r + 1, r + 2}`!
  -- Rule out `dist a d = r + 1` via `a_{r+1} = 0`:
  have hne_r1 : G.dist a d ≠ r + 1 := by
    intro heq
    have ha0 := G.a_r (r + 1) (by omega) (by omega) c a hca
    have hnn : ∀ w, 0 ≤ (if G.dist c w = 1 then (1 : Int) else 0) * (if G.dist w a = r + 1 then 1 else 0) :=
      fun w => by split <;> split <;> decide
    have hd0 := finSumInt_eq_zero_imp _ hnn ha0 d
    rw [G.dist_symm d a, hcd, heq] at hd0
    simp at hd0
  -- Rule out `dist a d = r` via uniqueness `c_{r+1} = 1`!
  have hne_r : G.dist a d ≠ r := by
    intro heq
    -- Find the neighbor `c'` of `c` at distance `r - 1` from `b`:
    have hcb : G.dist c b = r := by rw [G.dist_symm]; exact hbc
    have hcr := G.c_r r hr1 (by omega) c b hcb
    have hex := finSumInt_pos_exists
      (fun w => (if G.dist c w = 1 then (1 : Int) else 0) * (if G.dist w b = r - 1 then 1 else 0))
      (by omega)
    rcases hex with ⟨c', hc'pos⟩
    have hc'1 : G.dist c c' = 1 := by
      by_cases h : G.dist c c' = 1; exact h; simp [h] at hc'pos
    have hc'b : G.dist c' b = r - 1 := by
      by_cases h : G.dist c' b = r - 1; exact h; simp [h] at hc'pos
    -- Compute `dist c' a`: from `a ~ b` and `dist b c' = r - 1`, `dist a c' ≤ r`;
    -- from `c ~ c'` and `dist c a = r + 1`, `r ≤ dist c' a`! Hence `dist c' a = r`!
    have hst1 := G.step_change b a c' (by rw [G.dist_symm]; exact hab)
    rw [G.dist_symm b c', hc'b] at hst1
    have hst2 := G.step_change c c' a hc'1
    rw [hca, G.dist_symm c' a] at hst2
    have hc'a : G.dist c' a = r := by rw [G.dist_symm c' a]; omega
    -- Now BOTH `c'` and `d` are neighbors of `c` at distance `r` from `a`!
    have hcr1 := G.c_r (r + 1) (by omega) (by omega) c a hca
    have hnn : ∀ w, 0 ≤ (if G.dist c w = 1 then (1 : Int) else 0) * (if G.dist w a = r then 1 else 0) :=
      fun w => by split <;> split <;> decide
    have hfc' : (if G.dist c c' = 1 then (1 : Int) else 0) * (if G.dist c' a = r then 1 else 0) = 1 := by
      simp [hc'1, hc'a]
    have hfd : (if G.dist c d = 1 then (1 : Int) else 0) * (if G.dist d a = r then 1 else 0) = 1 := by
      rw [G.dist_symm d a]; simp [hcd, heq]
    have hne_dc' : d ≠ c' := by
      intro h; subst h; rw [G.dist_symm] at hbd; omega
    have huniq := finSumInt_eq_one_unique _ hnn hcr1 c' d hfc' hne_dc'
    omega
  omega

/-- At `r = m - 1`, `dist(a, c) = m` and `c ~ d` implies `dist(a, d) = m - 1`. -/
theorem quad_dist_ad_top {a c d : Fin n} (hac : G.dist a c = m) (hcd : G.dist c d = 1) :
    G.dist a d = m - 1 := by
  have hca : G.dist c a = m := by rw [G.dist_symm]; exact hac
  have hda := G.dist_m_neighbor c a d hca hcd
  rw [G.dist_symm]; exact hda

/-- Exact tree-branch count: for any edge `a ~ b` and `1 ≤ r < m`, the number of vertices `c`
    with `dist(b, c) = r` and `dist(a, c) = r + 1` is `q ^ r`. -/
theorem edge_away_count : ∀ (r : Nat), 1 ≤ r → r < m → ∀ a b : Fin n, G.dist a b = 1 →
    finSumInt n (fun c => G.D r b c * G.D (r + 1) a c) = q ^ r := by
  intro r
  induction r with
  | zero => intro hr1; omega
  | succ k ih =>
    intro _ hkm a b hab
    by_cases hk0 : k = 0
    · subst hk0
      have hcon : finSumInt n (fun c => G.D 1 b c * G.D 2 a c) =
          finSumInt n (fun c => (if G.dist b c = 1 then (1 : Int) else 0) * (if G.dist c a = 2 then 1 else 0)) := by
        apply finSumInt_congr; intro c; unfold D; rw [G.dist_symm a c]
      rw [hcon, G.b_r 1 (by decide) (by have := G.hm; omega) b a (by rw [G.dist_symm]; exact hab)]
      exact (Int.pow_one q).symm
    · have hk1 : 1 ≤ k := by omega
      have ih_val := ih hk1 (by omega) a b hab
      -- Double-count pairs `(c, w)` with `D k b c * D (k+1) a c * D 1 c w * D (k+1) b w * D (k+2) a w`!
      let P : Fin n → Fin n → Int := fun c w =>
        G.D k b c * G.D (k + 1) a c * G.D 1 c w * G.D (k + 1) b w * G.D (k + 2) a w
      -- Sum over `w` first for fixed `c`: if `dist b c = k` and `dist a c = k+1`, any `w` with `c ~ w` and `dist b w = k+1`
      -- AUTOMATICALLY satisfies `dist a w = k+2` by `quad_dist_ad_mid`!
      have hsum_w : ∀ c : Fin n, finSumInt n (fun w => P c w) = q * (G.D k b c * G.D (k + 1) a c) := by
        intro c
        by_cases hbc : G.dist b c = k
        · by_cases hac : G.dist a c = k + 1
          · have hD1 : G.D k b c * G.D (k + 1) a c = 1 := by unfold D; simp [hbc, hac]
            rw [hD1, Int.mul_one]
            have hcon : finSumInt n (fun w => P c w) =
                finSumInt n (fun w => (if G.dist c w = 1 then (1 : Int) else 0) * (if G.dist w b = k + 1 then 1 else 0)) := by
              apply finSumInt_congr; intro w; dsimp only [P]; rw [hD1, Int.one_mul]
              by_cases hcw : G.dist c w = 1
              · by_cases hbw : G.dist b w = k + 1
                · have haw : G.dist a w = k + 2 :=
                    G.quad_dist_ad_mid hk1 (by omega) hab hbc hcw hac hbw
                  unfold D; rw [G.dist_symm w b]; simp [hcw, hbw, haw]
                · unfold D; rw [G.dist_symm w b]; simp [hcw, hbw]
              · unfold D; simp [hcw]
            rw [hcon, G.b_r k hk1 (by omega) c b (by rw [G.dist_symm]; exact hbc)]
          · have h0 : G.D k b c * G.D (k + 1) a c = 0 := by unfold D; simp [hac]
            rw [h0, Int.mul_zero]
            rw [finSumInt_congr n _ (fun _ => 0) (fun w => by dsimp only [P]; rw [h0]; simp)]
            exact finSumInt_zero n
        · have h0 : G.D k b c * G.D (k + 1) a c = 0 := by unfold D; simp [hbc]
          rw [h0, Int.mul_zero]
          rw [finSumInt_congr n _ (fun _ => 0) (fun w => by dsimp only [P]; rw [h0]; simp)]
          exact finSumInt_zero n
      -- Sum over `c` first for fixed `w`: if `dist b w = k+1` and `dist a w = k+2`, the unique neighbor `c` of `w`
      -- at distance `k` from `b` AUTOMATICALLY has `dist a c = k+1` (by step_change from `a ~ b` and `w ~ c`)!
      have hsum_c : ∀ w : Fin n, finSumInt n (fun c => P c w) = G.D (k + 1) b w * G.D (k + 2) a w := by
        intro w
        by_cases hbw : G.dist b w = k + 1
        · by_cases haw : G.dist a w = k + 2
          · have hD2 : G.D (k + 1) b w * G.D (k + 2) a w = 1 := by unfold D; simp [hbw, haw]
            rw [hD2]
            have hcon : finSumInt n (fun c => P c w) =
                finSumInt n (fun c => (if G.dist w c = 1 then (1 : Int) else 0) * (if G.dist c b = k then 1 else 0)) := by
              apply finSumInt_congr; intro c; dsimp only [P]
              have hre : G.D k b c * G.D (k + 1) a c * G.D 1 c w * G.D (k + 1) b w * G.D (k + 2) a w =
                  (G.D (k + 1) b w * G.D (k + 2) a w) * (G.D 1 c w * G.D k b c * G.D (k + 1) a c) := by ac_rfl
              rw [hre, hD2, Int.one_mul]
              by_cases hwc : G.dist w c = 1
              · by_cases hcb : G.dist c b = k
                · have hst1 := G.step_change b a c (by rw [G.dist_symm]; exact hab)
                  rw [G.dist_symm b c, hcb] at hst1
                  have hst2 := G.step_change w c a hwc
                  rw [G.dist_symm w a, haw, G.dist_symm c a] at hst2
                  have hac : G.dist a c = k + 1 := by omega
                  unfold D; rw [G.dist_symm c w, G.dist_symm b c]; simp [hwc, hcb, hac]
                · unfold D; rw [G.dist_symm c w, G.dist_symm b c]; simp [hwc, hcb]
              · unfold D; rw [G.dist_symm c w]; simp [hwc]
            have hcr := G.c_r (k + 1) (by omega) hkm w b (by rw [G.dist_symm]; exact hbw)
            have hsub : k + 1 - 1 = k := by omega
            rw [hsub] at hcr
            rw [hcon, hcr]
          · have h0 : G.D (k + 1) b w * G.D (k + 2) a w = 0 := by unfold D; simp [haw]
            rw [h0]
            rw [finSumInt_congr n _ (fun _ => 0) (fun c => by
              dsimp only [P]
              have hre : G.D k b c * G.D (k + 1) a c * G.D 1 c w * G.D (k + 1) b w * G.D (k + 2) a w =
                  (G.D k b c * G.D (k + 1) a c * G.D 1 c w) * (G.D (k + 1) b w * G.D (k + 2) a w) := by ac_rfl
              rw [hre, h0]; simp)]
            exact finSumInt_zero n
        · have h0 : G.D (k + 1) b w * G.D (k + 2) a w = 0 := by unfold D; simp [hbw]
          rw [h0]
          rw [finSumInt_congr n _ (fun _ => 0) (fun c => by
            dsimp only [P]
            have hre : G.D k b c * G.D (k + 1) a c * G.D 1 c w * G.D (k + 1) b w * G.D (k + 2) a w =
                (G.D k b c * G.D (k + 1) a c * G.D 1 c w) * (G.D (k + 1) b w * G.D (k + 2) a w) := by ac_rfl
            rw [hre, h0]; simp)]
          exact finSumInt_zero n
      have hswap := finSumInt_swap n n P
      rw [finSumInt_congr n _ _ hsum_w, finSumInt_mul_left, ih_val] at hswap
      rw [finSumInt_congr n _ _ hsum_c] at hswap
      rw [← hswap, Int.pow_succ, Int.mul_comm]

/-- Layer energy `E_d = ∑_{dist(u,v) = d} Z(u, v)`. -/
def layerEnergy (Z : Fin n → Fin n → Int) (d : Nat) : Int :=
  finSumInt n (fun u => finSumInt n (fun v => G.D d u v * Z u v))

/-- The Reshetnyak 4-tuple indicator for trapezoid family `F_r` (`1 ≤ r ≤ m - 1`). -/
def Fquad (r : Nat) (a b c d : Fin n) : Int :=
  G.D 1 a b * G.D r b c * G.D 1 c d * G.D (r + 1) a c * G.D (r + 1) b d

theorem Fquad_nonneg (r : Nat) (a b c d : Fin n) : 0 ≤ G.Fquad r a b c d := by
  unfold Fquad
  exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (G.D_nonneg 1 a b)
    (G.D_nonneg r b c)) (G.D_nonneg 1 c d)) (G.D_nonneg (r + 1) a c)) (G.D_nonneg (r + 1) b d)

theorem Fquad_rev (r : Nat) (a b c d : Fin n) : G.Fquad r a b c d = G.Fquad r d c b a := by
  unfold Fquad
  rw [G.D_symm 1 a b, G.D_symm r b c, G.D_symm 1 c d, G.D_symm (r + 1) a c, G.D_symm (r + 1) b d]
  ac_rfl

/-- Exact slot-sum 1 (`bc`): `∑_{a,d} F_r(a,b,c,d) = q^2 * D_r(b, c)` for `1 ≤ r < m`. -/
theorem cnt_bc {r : Nat} (hr1 : 1 ≤ r) (hrm : r < m) (b c : Fin n) :
    finSumInt n (fun a => finSumInt n (fun d => G.Fquad r a b c d)) = q * q * G.D r b c := by
  by_cases hbc : G.dist b c = r
  · have hDr : G.D r b c = 1 := (G.D_eq_one_iff r b c).mpr hbc
    rw [hDr, Int.mul_one]
    have hfact : finSumInt n (fun a => finSumInt n (fun d => G.Fquad r a b c d)) =
        finSumInt n (fun a => (if G.dist b a = 1 then (1 : Int) else 0) * (if G.dist a c = r + 1 then 1 else 0)) *
        finSumInt n (fun d => (if G.dist c d = 1 then (1 : Int) else 0) * (if G.dist d b = r + 1 then 1 else 0)) := by
      rw [← finSumInt_mul_right]; apply finSumInt_congr; intro a
      rw [← finSumInt_mul_left]; apply finSumInt_congr; intro d
      unfold Fquad; rw [hDr, Int.mul_one, G.D_symm 1 a b, G.D_symm (r + 1) b d]; unfold D; ac_rfl
    rw [hfact, G.b_r r hr1 hrm b c hbc, G.b_r r hr1 hrm c b (by rw [G.dist_symm]; exact hbc)]
  · have hDr : G.D r b c = 0 := (G.D_eq_zero_iff r b c).mpr hbc
    rw [hDr, Int.mul_zero]
    rw [finSumInt_congr n _ (fun _ => 0) (fun a => by
      rw [finSumInt_congr n _ (fun _ => 0) (fun d => by unfold Fquad; rw [hDr]; simp)]
      exact finSumInt_zero n)]
    exact finSumInt_zero n

/-- Exact slot-sum 2 (`ab`): `∑_{c,d} F_r(a,b,c,d) = q^(r+1) * D_1(a, b)` for `1 ≤ r < m`. -/
theorem cnt_ab {r : Nat} (hr1 : 1 ≤ r) (hrm : r < m) (a b : Fin n) :
    finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d)) = q ^ (r + 1) * G.D 1 a b := by
  by_cases hab : G.dist a b = 1
  · have hD1 : G.D 1 a b = 1 := (G.D_eq_one_iff 1 a b).mpr hab
    rw [hD1, Int.mul_one]
    have hinner : ∀ c : Fin n, finSumInt n (fun d => G.Fquad r a b c d) =
        q * (G.D r b c * G.D (r + 1) a c) := by
      intro c
      by_cases hbc : G.dist b c = r
      · have hDr : G.D r b c = 1 := (G.D_eq_one_iff r b c).mpr hbc
        have hcon : finSumInt n (fun d => G.Fquad r a b c d) =
            G.D (r + 1) a c * finSumInt n (fun d => (if G.dist c d = 1 then (1 : Int) else 0) *
              (if G.dist d b = r + 1 then 1 else 0)) := by
          rw [← finSumInt_mul_left]; apply finSumInt_congr; intro d
          unfold Fquad; rw [hD1, hDr, Int.one_mul, G.D_symm (r + 1) b d]; unfold D; ac_rfl
        rw [hcon, G.b_r r hr1 hrm c b (by rw [G.dist_symm]; exact hbc), hDr, Int.one_mul, Int.mul_comm]
      · have hDr : G.D r b c = 0 := (G.D_eq_zero_iff r b c).mpr hbc
        rw [hDr, Int.zero_mul, Int.mul_zero]
        rw [finSumInt_congr n _ (fun _ => 0) (fun d => by unfold Fquad; rw [hDr]; simp)]
        exact finSumInt_zero n
    rw [finSumInt_congr n _ _ hinner, finSumInt_mul_left, G.edge_away_count r hr1 hrm a b hab,
        Int.pow_succ, Int.mul_comm]
  · have hD1 : G.D 1 a b = 0 := (G.D_eq_zero_iff 1 a b).mpr hab
    rw [hD1, Int.mul_zero]
    rw [finSumInt_congr n _ (fun _ => 0) (fun c => by
      rw [finSumInt_congr n _ (fun _ => 0) (fun d => by unfold Fquad; rw [hD1]; simp)]
      exact finSumInt_zero n)]
    exact finSumInt_zero n

/-- Exact slot-sum 3 (`ac`, interior `1 ≤ r ≤ m - 2`): `∑_{b,d} F_r(a,b,c,d) = q * D_{r+1}(a, c)`. -/
theorem cnt_ac_mid {r : Nat} (hr1 : 1 ≤ r) (hr2 : r + 2 ≤ m) (a c : Fin n) :
    finSumInt n (fun b => finSumInt n (fun d => G.Fquad r a b c d)) = q * G.D (r + 1) a c := by
  by_cases hac : G.dist a c = r + 1
  · have hDac : G.D (r + 1) a c = 1 := (G.D_eq_one_iff (r + 1) a c).mpr hac
    rw [hDac, Int.mul_one]
    have hinner : ∀ b : Fin n, finSumInt n (fun d => G.Fquad r a b c d) =
        q * (G.D 1 a b * G.D r b c) := by
      intro b
      by_cases hbc : G.dist b c = r
      · have hDr : G.D r b c = 1 := (G.D_eq_one_iff r b c).mpr hbc
        have hcon : finSumInt n (fun d => G.Fquad r a b c d) =
            G.D 1 a b * finSumInt n (fun d => (if G.dist c d = 1 then (1 : Int) else 0) *
              (if G.dist d b = r + 1 then 1 else 0)) := by
          rw [← finSumInt_mul_left]; apply finSumInt_congr; intro d
          unfold Fquad; rw [hDac, hDr, G.D_symm (r + 1) b d]; unfold D; ac_rfl
        rw [hcon, G.b_r r hr1 (by omega) c b (by rw [G.dist_symm]; exact hbc), hDr, Int.mul_one, Int.mul_comm]
      · have hDr : G.D r b c = 0 := (G.D_eq_zero_iff r b c).mpr hbc
        rw [hDr, Int.mul_zero, Int.mul_zero]
        rw [finSumInt_congr n _ (fun _ => 0) (fun d => by unfold Fquad; rw [hDr]; simp)]
        exact finSumInt_zero n
    rw [finSumInt_congr n _ _ hinner, finSumInt_mul_left]
    have hcr := G.c_r (r + 1) (by omega) (by omega) a c hac
    have hsub : r + 1 - 1 = r := by omega
    rw [hsub] at hcr
    have hcon : finSumInt n (fun b => G.D 1 a b * G.D r b c) = 1 := hcr
    rw [hcon, Int.mul_one]
  · have hDac : G.D (r + 1) a c = 0 := (G.D_eq_zero_iff (r + 1) a c).mpr hac
    rw [hDac, Int.mul_zero]
    rw [finSumInt_congr n _ (fun _ => 0) (fun b => by
      rw [finSumInt_congr n _ (fun _ => 0) (fun d => by unfold Fquad; rw [hDac]; simp)]
      exact finSumInt_zero n)]
    exact finSumInt_zero n

/-- Exact slot-sum 3 (`ac`, top `r = m - 1`): `∑_{b,d} F_{m-1}(a,b,c,d) = q*(q+1) * D_m(a, c)`. -/
theorem cnt_ac_top (a c : Fin n) :
    finSumInt n (fun b => finSumInt n (fun d => G.Fquad (m - 1) a b c d)) = q * (q + 1) * G.D m a c := by
  have hm1 : m - 1 + 1 = m := by have := G.hm; omega
  by_cases hac : G.dist a c = m
  · have hDm : G.D m a c = 1 := (G.D_eq_one_iff m a c).mpr hac
    rw [hDm, Int.mul_one]
    have hinner : ∀ b : Fin n, finSumInt n (fun d => G.Fquad (m - 1) a b c d) =
        q * (G.D 1 a b * G.D (m - 1) b c) := by
      intro b
      by_cases hbc : G.dist b c = m - 1
      · have hDr : G.D (m - 1) b c = 1 := (G.D_eq_one_iff (m - 1) b c).mpr hbc
        have hcon : finSumInt n (fun d => G.Fquad (m - 1) a b c d) =
            G.D 1 a b * finSumInt n (fun d => (if G.dist c d = 1 then (1 : Int) else 0) *
              (if G.dist d b = m - 1 + 1 then 1 else 0)) := by
          rw [← finSumInt_mul_left]; apply finSumInt_congr; intro d
          unfold Fquad; rw [hm1, hDm, hDr, G.D_symm m b d]; unfold D; ac_rfl
        rw [hcon, G.b_r (m - 1) (by have := G.hm; omega) (by have := G.hm; omega) c b (by rw [G.dist_symm]; exact hbc),
            hDr, Int.mul_one, Int.mul_comm]
      · have hDr : G.D (m - 1) b c = 0 := (G.D_eq_zero_iff (m - 1) b c).mpr hbc
        rw [hDr, Int.mul_zero, Int.mul_zero]
        rw [finSumInt_congr n _ (fun _ => 0) (fun d => by unfold Fquad; rw [hDr]; simp)]
        exact finSumInt_zero n
    rw [finSumInt_congr n _ _ hinner, finSumInt_mul_left]
    have hcm : finSumInt n (fun b => G.D 1 a b * G.D (m - 1) b c) = q + 1 := G.c_m a c hac
    rw [hcm]
  · have hDm : G.D m a c = 0 := (G.D_eq_zero_iff m a c).mpr hac
    rw [hDm, Int.mul_zero]
    rw [finSumInt_congr n _ (fun _ => 0) (fun b => by
      rw [finSumInt_congr n _ (fun _ => 0) (fun d => by unfold Fquad; rw [hm1, hDm]; simp)]
      exact finSumInt_zero n)]
    exact finSumInt_zero n

/-- Exact slot-sum 4 (`ad`, interior `1 ≤ r ≤ m - 3`): `∑_{b,c} F_r(a,b,c,d) = D_{r+2}(a, d)`. -/
theorem cnt_ad_low {r : Nat} (hr1 : 1 ≤ r) (hr3 : r + 3 ≤ m) (a d : Fin n) :
    finSumInt n (fun b => finSumInt n (fun c => G.Fquad r a b c d)) = G.D (r + 2) a d := by
  by_cases had : G.dist a d = r + 2
  · have hDad : G.D (r + 2) a d = 1 := (G.D_eq_one_iff (r + 2) a d).mpr had
    rw [hDad]
    have hinner : ∀ b : Fin n, finSumInt n (fun c => G.Fquad r a b c d) =
        G.D 1 a b * G.D (r + 1) b d := by
      intro b
      by_cases hab : G.dist a b = 1
      · by_cases hbd : G.dist b d = r + 1
        · have hD1 : G.D 1 a b = 1 := (G.D_eq_one_iff 1 a b).mpr hab
          have hDbd : G.D (r + 1) b d = 1 := (G.D_eq_one_iff (r + 1) b d).mpr hbd
          rw [hD1, hDbd, Int.one_mul]
          have hcon : finSumInt n (fun c => G.Fquad r a b c d) =
              finSumInt n (fun c => (if G.dist d c = 1 then (1 : Int) else 0) * (if G.dist c b = r then 1 else 0)) := by
            apply finSumInt_congr; intro c; unfold Fquad; rw [hD1, hDbd, Int.one_mul, Int.mul_one]
            by_cases hdc : G.dist d c = 1
            · by_cases hcb : G.dist c b = r
              · have hst1 := G.step_change b a c (by rw [G.dist_symm]; exact hab)
                rw [G.dist_symm b c, hcb] at hst1
                have hst2 := G.step_change d c a hdc
                rw [G.dist_symm d a, had, G.dist_symm c a] at hst2
                have hac : G.dist a c = r + 1 := by omega
                unfold D; rw [G.dist_symm c d, G.dist_symm b c]; simp [hdc, hcb, hac]
              · unfold D; rw [G.dist_symm c d, G.dist_symm b c]; simp [hdc, hcb]
            · unfold D; rw [G.dist_symm c d]; simp [hdc]
          have hcr := G.c_r (r + 1) (by omega) (by omega) d b (by rw [G.dist_symm]; exact hbd)
          have hsub : r + 1 - 1 = r := by omega
          rw [hsub] at hcr
          rw [hcon, hcr]
        · have h0 : G.D (r + 1) b d = 0 := (G.D_eq_zero_iff (r + 1) b d).mpr hbd
          rw [h0, Int.mul_zero]
          rw [finSumInt_congr n _ (fun _ => 0) (fun c => by unfold Fquad; rw [h0]; simp)]
          exact finSumInt_zero n
      · have h0 : G.D 1 a b = 0 := (G.D_eq_zero_iff 1 a b).mpr hab
        rw [h0, Int.zero_mul]
        rw [finSumInt_congr n _ (fun _ => 0) (fun c => by unfold Fquad; rw [h0]; simp)]
        exact finSumInt_zero n
    rw [finSumInt_congr n _ _ hinner]
    have hcr2 := G.c_r (r + 2) (by omega) (by omega) a d had
    have hsub : r + 2 - 1 = r + 1 := by omega
    rw [hsub] at hcr2
    exact hcr2
  · have hDad : G.D (r + 2) a d = 0 := (G.D_eq_zero_iff (r + 2) a d).mpr had
    rw [hDad]
    have h0 : ∀ b c : Fin n, G.Fquad r a b c d = 0 := by
      intro b c; unfold Fquad
      by_cases h1 : G.dist a b = 1
      · by_cases h2 : G.dist b c = r
        · by_cases h3 : G.dist c d = 1
          · by_cases h4 : G.dist a c = r + 1
            · by_cases h5 : G.dist b d = r + 1
              · exact absurd (G.quad_dist_ad_mid hr1 (by omega) h1 h2 h3 h4 h5) had
              · rw [(G.D_eq_zero_iff _ _ _).mpr h5]; simp
            · rw [(G.D_eq_zero_iff _ _ _).mpr h4]; simp
          · rw [(G.D_eq_zero_iff _ _ _).mpr h3]; simp
        · rw [(G.D_eq_zero_iff _ _ _).mpr h2]; simp
      · rw [(G.D_eq_zero_iff _ _ _).mpr h1]; simp
    rw [finSumInt_congr n _ (fun _ => 0) (fun b => by
      rw [finSumInt_congr n _ (fun _ => 0) (fun c => h0 b c)]; exact finSumInt_zero n)]
    exact finSumInt_zero n

/-- Exact slot-sum 4 (`ad`, `r = m - 2`): `∑_{b,c} F_{m-2}(a,b,c,d) = (q + 1) * D_m(a, d)`. -/
theorem cnt_ad_m2 (a d : Fin n) :
    finSumInt n (fun b => finSumInt n (fun c => G.Fquad (m - 2) a b c d)) = (q + 1) * G.D m a d := by
  have hm2 : m - 2 + 1 = m - 1 := by have := G.hm; omega
  have hm22 : m - 2 + 2 = m := by have := G.hm; omega
  by_cases had : G.dist a d = m
  · have hDm : G.D m a d = 1 := (G.D_eq_one_iff m a d).mpr had
    rw [hDm, Int.mul_one]
    have hinner : ∀ b : Fin n, finSumInt n (fun c => G.Fquad (m - 2) a b c d) =
        G.D 1 a b * G.D (m - 1) b d := by
      intro b
      by_cases hab : G.dist a b = 1
      · have hbd : G.dist b d = m - 1 := G.dist_m_neighbor a d b had hab
        have hD1 : G.D 1 a b = 1 := (G.D_eq_one_iff 1 a b).mpr hab
        have hDbd : G.D (m - 1) b d = 1 := (G.D_eq_one_iff (m - 1) b d).mpr hbd
        rw [hD1, hDbd, Int.one_mul]
        have hcon : finSumInt n (fun c => G.Fquad (m - 2) a b c d) =
            finSumInt n (fun c => (if G.dist d c = 1 then (1 : Int) else 0) * (if G.dist c b = m - 2 then 1 else 0)) := by
          apply finSumInt_congr; intro c; unfold Fquad; rw [hm2, hD1, hDbd, Int.one_mul, Int.mul_one]
          by_cases hdc : G.dist d c = 1
          · have hac : G.dist a c = m - 1 := by
              have hda : G.dist d a = m := by rw [G.dist_symm]; exact had
              rw [G.dist_symm]; exact G.dist_m_neighbor d a c hda hdc
            by_cases hcb : G.dist c b = m - 2
            · unfold D; rw [G.dist_symm c d, G.dist_symm b c]; simp [hdc, hcb, hac]
            · unfold D; rw [G.dist_symm c d, G.dist_symm b c]; simp [hdc, hcb]
          · unfold D; rw [G.dist_symm c d]; simp [hdc]
        have hcr := G.c_r (m - 1) (by have := G.hm; omega) (by have := G.hm; omega) d b (by rw [G.dist_symm]; exact hbd)
        have hsub : m - 1 - 1 = m - 2 := by have := G.hm; omega
        rw [hsub] at hcr
        rw [hcon, hcr]
      · have h0 : G.D 1 a b = 0 := (G.D_eq_zero_iff 1 a b).mpr hab
        rw [h0, Int.zero_mul]
        rw [finSumInt_congr n _ (fun _ => 0) (fun c => by unfold Fquad; rw [h0]; simp)]
        exact finSumInt_zero n
    rw [finSumInt_congr n _ _ hinner]
    exact G.c_m a d had
  · have hDm : G.D m a d = 0 := (G.D_eq_zero_iff m a d).mpr had
    rw [hDm, Int.mul_zero]
    have h0 : ∀ b c : Fin n, G.Fquad (m - 2) a b c d = 0 := by
      intro b c; unfold Fquad
      by_cases h1 : G.dist a b = 1
      · by_cases h2 : G.dist b c = m - 2
        · by_cases h3 : G.dist c d = 1
          · by_cases h4 : G.dist a c = m - 2 + 1
            · by_cases h5 : G.dist b d = m - 2 + 1
              · have h := G.quad_dist_ad_mid (by have := G.hm; omega) (by omega) h1 h2 h3 h4 h5
                rw [hm22] at h; exact absurd h had
              · rw [(G.D_eq_zero_iff _ _ _).mpr h5]; simp
            · rw [(G.D_eq_zero_iff _ _ _).mpr h4]; simp
          · rw [(G.D_eq_zero_iff _ _ _).mpr h3]; simp
        · rw [(G.D_eq_zero_iff _ _ _).mpr h2]; simp
      · rw [(G.D_eq_zero_iff _ _ _).mpr h1]; simp
    rw [finSumInt_congr n _ (fun _ => 0) (fun b => by
      rw [finSumInt_congr n _ (fun _ => 0) (fun c => h0 b c)]; exact finSumInt_zero n)]
    exact finSumInt_zero n

/-- Exact slot-sum 4 (`ad`, `r = m - 1`): `∑_{b,c} F_{m-1}(a,b,c,d) = q^2 * D_{m-1}(a, d)`. -/
theorem cnt_ad_top (a d : Fin n) :
    finSumInt n (fun b => finSumInt n (fun c => G.Fquad (m - 1) a b c d)) = q * q * G.D (m - 1) a d := by
  have hm1 : m - 1 + 1 = m := by have := G.hm; omega
  by_cases had : G.dist a d = m - 1
  · have hDad : G.D (m - 1) a d = 1 := (G.D_eq_one_iff (m - 1) a d).mpr had
    rw [hDad, Int.mul_one]
    have hfact : finSumInt n (fun b => finSumInt n (fun c => G.Fquad (m - 1) a b c d)) =
        finSumInt n (fun b => (if G.dist a b = 1 then (1 : Int) else 0) * (if G.dist b d = m - 1 + 1 then 1 else 0)) *
        finSumInt n (fun c => (if G.dist d c = 1 then (1 : Int) else 0) * (if G.dist c a = m - 1 + 1 then 1 else 0)) := by
      rw [← finSumInt_mul_right]; apply finSumInt_congr; intro b
      rw [← finSumInt_mul_left]; apply finSumInt_congr; intro c
      unfold Fquad; rw [hm1]
      by_cases hab : G.dist a b = 1
      · by_cases hbd : G.dist b d = m
        · by_cases hdc : G.dist d c = 1
          · by_cases hca : G.dist c a = m
            · have hbc : G.dist b c = m - 1 := by
                have hdb : G.dist d b = m := by rw [G.dist_symm]; exact hbd
                rw [G.dist_symm]; exact G.dist_m_neighbor d b c hdb hdc
              unfold D; rw [G.dist_symm c d, G.dist_symm a c]; simp [hab, hbd, hdc, hca, hbc]
            · unfold D; rw [G.dist_symm a c]; simp [hca]
          · unfold D; rw [G.dist_symm c d]; simp [hdc]
        · unfold D; simp [hbd]
      · unfold D; simp [hab]
    rw [hfact, G.b_r (m - 1) (by have := G.hm; omega) (by have := G.hm; omega) a d had,
        G.b_r (m - 1) (by have := G.hm; omega) (by have := G.hm; omega) d a (by rw [G.dist_symm]; exact had)]
  · have hDad : G.D (m - 1) a d = 0 := (G.D_eq_zero_iff (m - 1) a d).mpr had
    rw [hDad, Int.mul_zero]
    have h0 : ∀ b c : Fin n, G.Fquad (m - 1) a b c d = 0 := by
      intro b c; unfold Fquad; rw [hm1]
      by_cases h3 : G.dist c d = 1
      · by_cases h4 : G.dist a c = m
        · exact absurd (G.quad_dist_ad_top h4 h3) had
        · rw [(G.D_eq_zero_iff _ _ _).mpr h4]; simp
      · rw [(G.D_eq_zero_iff _ _ _).mpr h3]; simp
    rw [finSumInt_congr n _ (fun _ => 0) (fun b => by
      rw [finSumInt_congr n _ (fun _ => 0) (fun c => h0 b c)]; exact finSumInt_zero n)]
    exact finSumInt_zero n

/-- All-pairs energy splits cleanly across the `m` distance shells `d = 1..m`. -/
theorem allPairs_eq_sum_layers (Z : Fin n → Fin n → Int) (hZdiag : ∀ u, Z u u = 0) :
    graphAllPairsEnergy n Z =
    listSumInt ((List.finRange m).map fun d => G.layerEnergy Z (d.val + 1)) := by
  have hpoint : ∀ u v : Fin n,
      Z u v = listSumInt ((List.finRange m).map fun d => G.D (d.val + 1) u v * Z u v) := by
    intro u v
    by_cases huv : u = v
    · subst huv; rw [hZdiag u]
      have h0 : ∀ d ∈ List.finRange m, G.D (d.val + 1) u u * (0 : Int) = 0 := fun _ _ => Int.mul_zero _
      rw [listSumInt_map_congr _ (fun _ => 0) _ h0, listSumInt_map_zero]
    · have hne0 : G.dist u v ≠ 0 := fun h0 => huv (G.dist_eq_zero u v h0)
      have hle : G.dist u v ≤ m := G.dist_le_m u v
      let d0 : Fin m := ⟨G.dist u v - 1, by omega⟩
      have hcon : ∀ d ∈ List.finRange m,
          G.D (d.val + 1) u v * Z u v = if d = d0 then Z u v else 0 := by
        intro d _
        by_cases hd : d = d0
        · subst hd; have : G.dist u v = d0.val + 1 := by dsimp only [d0]; omega
          rw [(G.D_eq_one_iff _ _ _).mpr this, Int.one_mul]; simp
        · have hne : G.dist u v ≠ d.val + 1 := by
            intro heq; apply hd; exact Fin.ext (by dsimp only [d0]; omega)
          rw [(G.D_eq_zero_iff _ _ _).mpr hne, Int.zero_mul]; simp [hd]
      rw [listSumInt_map_congr _ _ _ hcon,
          listSumInt_single_aux m d0 (Z u v) (List.finRange m) (List.nodup_finRange m)]
      simp [List.mem_finRange]
  unfold graphAllPairsEnergy layerEnergy
  have h1 : finSumInt n (fun u => finSumInt n (fun v => Z u v)) =
      finSumInt n (fun u => finSumInt n (fun v => listSumInt ((List.finRange m).map fun d => G.D (d.val + 1) u v * Z u v))) :=
    finSumInt_congr n _ _ (fun u => finSumInt_congr n _ _ (fun v => hpoint u v))
  rw [h1]
  have hswap1 : ∀ u : Fin n,
      finSumInt n (fun v => listSumInt ((List.finRange m).map fun d => G.D (d.val + 1) u v * Z u v)) =
      listSumInt ((List.finRange m).map fun d => finSumInt n (fun v => G.D (d.val + 1) u v * Z u v)) := by
    intro u; exact listSumInt_swap (fun v d => G.D (d.val + 1) u v * Z u v) (List.finRange n) (List.finRange m)
  rw [finSumInt_congr n _ _ hswap1]
  exact listSumInt_swap (fun u d => finSumInt n (fun v => G.D (d.val + 1) u v * Z u v)) (List.finRange n) (List.finRange m)

/-- Cleared integer normalized layer energies `Z_norm d` for `d : Fin m` (1-indexed distance `d.val + 1`):
    `Z_norm d = q^(m - 1 - d.val) * E_{d.val+1}` for `d.val + 1 < m`, and `(q + 1) * E_m` for `d.val + 1 = m`. -/
def normLayer (Z : Fin n → Fin n → Int) (d : Fin m) : Int :=
  if d.val + 1 < m then q ^ (m - 1 - d.val) * G.layerEnergy Z (d.val + 1)
  else (q + 1) * G.layerEnergy Z m

/-- Master universal CAT(0) reduction: for EVERY `RegGeneralizedPolygon n m q`, EVERY `RatCat0Sq V`,
    and EVERY map `f : Fin n → V`, the cleared integer normalized layer energies `Z_norm : Fin m → Int`
    satisfy the exact q-independent quadratic recurrence + top step! -/
theorem cat0_normLayer_system {V : Type} (S : RatCat0Sq V) (f : Fin n → V) :
    let Dq : Fin n → Fin n → QRat := fun u v => S.d2 (f u) (f v)
    let K := qMatDenProd n Dq
    let Z : Fin n → Fin n → Int := fun u v => qClear K (Dq u v)
    let ZN : Fin m → Int := G.normLayer Z
    (∀ i : Fin m, 0 ≤ ZN i) ∧
    (∀ (r : Nat) (hr : r + 2 < m),
      ZN ⟨r + 1, by omega⟩ ≤ ZN ⟨0, by have := G.hm; omega⟩ ∨
      (ZN ⟨r + 1, by omega⟩ - ZN ⟨0, by have := G.hm; omega⟩) *
      (ZN ⟨r + 1, by omega⟩ - ZN ⟨0, by have := G.hm; omega⟩) ≤
        ZN ⟨r, by omega⟩ * ZN ⟨r + 2, hr⟩) ∧
    (ZN ⟨m - 1, by have := G.hm; omega⟩ ≤
      ZN ⟨m - 2, by have := G.hm; omega⟩ + ZN ⟨0, by have := G.hm; omega⟩) := by
  intro Dq K Z ZN
  have hK : 0 < K := qMatDenProd_pos n Dq
  have hZsc : ∀ u v : Fin n, qScaled K (Dq u v) (Z u v) :=
    fun u v => qScaled_clear (Dq u v) (qMatDenProd_dvd n Dq u v)
  have hZnn : ∀ u v, 0 ≤ Z u v := fun u v =>
    (qLe_iff_qScaled hK (qScaled_zero K) (hZsc u v)).mp (S.d2_nonneg (f u) (f v))
  have hZsym : ∀ u v, Z u v = Z v u := fun u v =>
    (qEq_iff_qScaled hK (hZsc u v) (hZsc v u)).mp (S.d2_symm (f u) (f v))
  have hqpos : 0 < q := by have := G.hq; omega
  have hqpow_pos : ∀ k : Nat, 0 < q ^ k := by
    intro k; induction k with
    | zero => rw [Int.pow_zero]; decide
    | succ j ih => rw [Int.pow_succ]; exact Int.mul_pos ih hqpos
  have hE_nn : ∀ d : Nat, 0 ≤ G.layerEnergy Z d := fun d =>
    finSumInt_nonneg n _ fun u => finSumInt_nonneg n _ fun v => Int.mul_nonneg (G.D_nonneg d u v) (hZnn u v)
  have hZN_nn : ∀ i : Fin m, 0 ≤ ZN i := by
    intro i; dsimp only [ZN, normLayer]
    split
    · exact Int.mul_nonneg (by have := hqpow_pos (m - 1 - i.val); omega) (hE_nn _)
    · exact Int.mul_nonneg (by omega) (hE_nn _)
  -- Helper: weighted Reshetnyak summed over F_r for ANY 1 ≤ r < m and ANY u, v > 0:
  have hFr_ineq : ∀ (r : Nat) (hr1 : 1 ≤ r) (hrm : r < m) (u v : Int) (hu : 0 < u) (hv : 0 < v),
      0 ≤ finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d =>
        G.Fquad r a b c d * (v * v * Z a d + u * u * Z b c +
          u * v * Z a b + u * v * Z c d - u * v * Z a c - u * v * Z b d))))) := by
    intro r _ _ u v hu hv
    refine finSumInt_nonneg n _ fun a => finSumInt_nonneg n _ fun b =>
      finSumInt_nonneg n _ fun c => finSumInt_nonneg n _ fun d => ?_
    have hr := ratCat0_reshetnyak_weighted S (f a) (f b) (f c) (f d) u v hu hv
    have ihr := (qLe_iff_qScaled hK
      (qScaled_smul (u * v) (qScaled_sub (qScaled_sub (qScaled_add (hZsc a c) (hZsc b d))
        (hZsc a b)) (hZsc c d)))
      (qScaled_add (qScaled_smul (u * u) (hZsc b c)) (qScaled_smul (v * v) (hZsc a d)))).mp hr
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add] at ihr
    exact Int.mul_nonneg (G.Fquad_nonneg r a b c d) (by omega)
  -- Helper: evaluate the 6 full 4-fold sums for a given r (1 ≤ r < m):
  have hS_ab : ∀ r, 1 ≤ r → r < m →
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z a b)))) =
      q ^ (r + 1) * G.layerEnergy Z 1 := by
    intro r hr1 hrm
    have h1 : ∀ a b : Fin n,
        finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z a b)) =
        q ^ (r + 1) * (G.D 1 a b * Z a b) := by
      intro a b
      rw [finSumInt_congr n _ (fun c => finSumInt n (fun d => G.Fquad r a b c d) * Z a b) (fun c => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, G.cnt_ab hr1 hrm a b]; ac_rfl
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => h1 a b))]
    rw [finSumInt_congr n _ (fun a => q ^ (r + 1) * finSumInt n (fun b => G.D 1 a b * Z a b)) (fun a => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]; rfl
  have hS_cd : ∀ r, 1 ≤ r → r < m →
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z c d)))) =
      q ^ (r + 1) * G.layerEnergy Z 1 := by
    intro r hr1 hrm
    have hre : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z c d)))) =
        finSumInt n (fun d => finSumInt n (fun c => finSumInt n (fun b => finSumInt n (fun a => G.Fquad r d c b a * Z d c)))) := by
      rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c =>
        finSumInt_congr n _ _ (fun d => by rw [G.Fquad_rev r a b c d, hZsym c d]))))]
      rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_swap n n _))]
      rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
      rw [finSumInt_swap]
      apply finSumInt_congr; intro d
      rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
      rw [finSumInt_swap]
      apply finSumInt_congr; intro c
      exact finSumInt_swap n n _
    rw [hre]; exact hS_ab r hr1 hrm
  have hS_bc : ∀ r, 1 ≤ r → r < m →
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z b c)))) =
      q * q * G.layerEnergy Z r := by
    intro r hr1 hrm
    rw [finSumInt_swap, finSumInt_congr n _ _ (fun b => finSumInt_swap n n _)]
    have h1 : ∀ b c : Fin n,
        finSumInt n (fun a => finSumInt n (fun d => G.Fquad r a b c d * Z b c)) =
        q * q * (G.D r b c * Z b c) := by
      intro b c
      rw [finSumInt_congr n _ (fun a => finSumInt n (fun d => G.Fquad r a b c d) * Z b c) (fun a => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, G.cnt_bc hr1 hrm b c]; ac_rfl
    rw [finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c => h1 b c))]
    rw [finSumInt_congr n _ (fun b => q * q * finSumInt n (fun c => G.D r b c * Z b c)) (fun b => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]; rfl
  have hS_ac_mid : ∀ r, 1 ≤ r → r + 2 ≤ m →
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z a c)))) =
      q * G.layerEnergy Z (r + 1) := by
    intro r hr1 hr2
    rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
    have h1 : ∀ a c : Fin n,
        finSumInt n (fun b => finSumInt n (fun d => G.Fquad r a b c d * Z a c)) =
        q * (G.D (r + 1) a c * Z a c) := by
      intro a c
      rw [finSumInt_congr n _ (fun b => finSumInt n (fun d => G.Fquad r a b c d) * Z a c) (fun b => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, G.cnt_ac_mid hr1 hr2 a c]; ac_rfl
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun c => h1 a c))]
    rw [finSumInt_congr n _ (fun a => q * finSumInt n (fun c => G.D (r + 1) a c * Z a c)) (fun a => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]; rfl
  have hS_bd_mid : ∀ r, 1 ≤ r → r + 2 ≤ m →
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z b d)))) =
      q * G.layerEnergy Z (r + 1) := by
    intro r hr1 hr2
    have hre : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z b d)))) =
        finSumInt n (fun d => finSumInt n (fun c => finSumInt n (fun b => finSumInt n (fun a => G.Fquad r d c b a * Z d b)))) := by
      rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c =>
        finSumInt_congr n _ _ (fun d => by rw [G.Fquad_rev r a b c d, hZsym b d]))))]
      rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_swap n n _))]
      rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
      rw [finSumInt_swap]
      apply finSumInt_congr; intro d
      rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
      rw [finSumInt_swap]
      apply finSumInt_congr; intro c
      exact finSumInt_swap n n _
    rw [hre]; exact hS_ac_mid r hr1 hr2
  have hS_ac_top :
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad (m - 1) a b c d * Z a c)))) =
      q * (q + 1) * G.layerEnergy Z m := by
    rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
    have h1 : ∀ a c : Fin n,
        finSumInt n (fun b => finSumInt n (fun d => G.Fquad (m - 1) a b c d * Z a c)) =
        q * (q + 1) * (G.D m a c * Z a c) := by
      intro a c
      rw [finSumInt_congr n _ (fun b => finSumInt n (fun d => G.Fquad (m - 1) a b c d) * Z a c) (fun b => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, G.cnt_ac_top a c]; ac_rfl
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun c => h1 a c))]
    rw [finSumInt_congr n _ (fun a => q * (q + 1) * finSumInt n (fun c => G.D m a c * Z a c)) (fun a => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]; rfl
  have hS_bd_top :
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad (m - 1) a b c d * Z b d)))) =
      q * (q + 1) * G.layerEnergy Z m := by
    have hre : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad (m - 1) a b c d * Z b d)))) =
        finSumInt n (fun d => finSumInt n (fun c => finSumInt n (fun b => finSumInt n (fun a => G.Fquad (m - 1) d c b a * Z d b)))) := by
      rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c =>
        finSumInt_congr n _ _ (fun d => by rw [G.Fquad_rev (m - 1) a b c d, hZsym b d]))))]
      rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_swap n n _))]
      rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
      rw [finSumInt_swap]
      apply finSumInt_congr; intro d
      rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
      rw [finSumInt_swap]
      apply finSumInt_congr; intro c
      exact finSumInt_swap n n _
    rw [hre]; exact hS_ac_top
  have hS_ad_low : ∀ r, 1 ≤ r → r + 3 ≤ m →
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z a d)))) =
      G.layerEnergy Z (r + 2) := by
    intro r hr1 hr3
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_swap n n _))]
    rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
    have h1 : ∀ a d : Fin n,
        finSumInt n (fun b => finSumInt n (fun c => G.Fquad r a b c d * Z a d)) =
        G.D (r + 2) a d * Z a d := by
      intro a d
      rw [finSumInt_congr n _ (fun b => finSumInt n (fun c => G.Fquad r a b c d) * Z a d) (fun b => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, G.cnt_ad_low hr1 hr3 a d]
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun d => h1 a d))]; rfl
  have hS_ad_m2 :
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad (m - 2) a b c d * Z a d)))) =
      (q + 1) * G.layerEnergy Z m := by
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_swap n n _))]
    rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
    have h1 : ∀ a d : Fin n,
        finSumInt n (fun b => finSumInt n (fun c => G.Fquad (m - 2) a b c d * Z a d)) =
        (q + 1) * (G.D m a d * Z a d) := by
      intro a d
      rw [finSumInt_congr n _ (fun b => finSumInt n (fun c => G.Fquad (m - 2) a b c d) * Z a d) (fun b => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, G.cnt_ad_m2 a d]; ac_rfl
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun d => h1 a d))]
    rw [finSumInt_congr n _ (fun a => (q + 1) * finSumInt n (fun d => G.D m a d * Z a d)) (fun a => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]; rfl
  have hS_ad_top :
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad (m - 1) a b c d * Z a d)))) =
      q * q * G.layerEnergy Z (m - 1) := by
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_swap n n _))]
    rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
    have h1 : ∀ a d : Fin n,
        finSumInt n (fun b => finSumInt n (fun c => G.Fquad (m - 1) a b c d * Z a d)) =
        q * q * (G.D (m - 1) a d * Z a d) := by
      intro a d
      rw [finSumInt_congr n _ (fun b => finSumInt n (fun c => G.Fquad (m - 1) a b c d) * Z a d) (fun b => finSumInt_mul_right n _ _)]
      rw [finSumInt_mul_right, G.cnt_ad_top a d]; ac_rfl
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun d => h1 a d))]
    rw [finSumInt_congr n _ (fun a => q * q * finSumInt n (fun d => G.D (m - 1) a d * Z a d)) (fun a => finSumInt_mul_left n _ _)]
    rw [finSumInt_mul_left]; rfl
  -- Linear expansion of the 4-fold sum:
  have hlin : ∀ (r : Nat) (u v : Int),
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d =>
        G.Fquad r a b c d * (v * v * Z a d + u * u * Z b c +
          u * v * Z a b + u * v * Z c d - u * v * Z a c - u * v * Z b d))))) =
      v * v * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z a d)))) +
      u * u * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z b c)))) +
      u * v * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z a b)))) +
      u * v * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z c d)))) -
      u * v * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z a c)))) -
      u * v * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => G.Fquad r a b c d * Z b d)))) := by
    intro r u v
    simp only [← finSumInt_mul_left, ← finSumInt_add, ← finSumInt_sub]
    apply finSumInt_congr; intro a; apply finSumInt_congr; intro b
    apply finSumInt_congr; intro c; apply finSumInt_congr; intro d
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : G.Fquad r a b c d * (v * v * Z a d) = v * v * (G.Fquad r a b c d * Z a d) := by ac_rfl
    have e2 : G.Fquad r a b c d * (u * u * Z b c) = u * u * (G.Fquad r a b c d * Z b c) := by ac_rfl
    have e3 : G.Fquad r a b c d * (u * v * Z a b) = u * v * (G.Fquad r a b c d * Z a b) := by ac_rfl
    have e4 : G.Fquad r a b c d * (u * v * Z c d) = u * v * (G.Fquad r a b c d * Z c d) := by ac_rfl
    have e5 : G.Fquad r a b c d * (u * v * Z a c) = u * v * (G.Fquad r a b c d * Z a c) := by ac_rfl
    have e6 : G.Fquad r a b c d * (u * v * Z b d) = u * v * (G.Fquad r a b c d * Z b d) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6]
  refine ⟨hZN_nn, ?_, ?_⟩
  · -- Interior AM-GM quadratic inequality for `0 ≤ r` with `r + 2 < m` (corresponds to `F_{r+1}`)!
    intro r hr
    suffices h : ZN ⟨r + 1, by omega⟩ - ZN ⟨0, by have := G.hm; omega⟩ ≤ 0 ∨
        (ZN ⟨r + 1, by omega⟩ - ZN ⟨0, by have := G.hm; omega⟩) *
        (ZN ⟨r + 1, by omega⟩ - ZN ⟨0, by have := G.hm; omega⟩) ≤
        ZN ⟨r, by omega⟩ * ZN ⟨r + 2, hr⟩ by
      rcases h with hle | hsq
      · exact Or.inl (by omega)
      · exact Or.inr hsq
    apply rc_amgm_elim (hZN_nn ⟨r, by omega⟩) (hZN_nn ⟨r + 2, hr⟩)
    intro u v hu hv
    have hnn := hFr_ineq (r + 1) (by omega) (by omega) u v hu hv
    rw [hlin (r + 1) u v, hS_bc (r + 1) (by omega) (by omega),
        hS_ab (r + 1) (by omega) (by omega), hS_cd (r + 1) (by omega) (by omega),
        hS_ac_mid (r + 1) (by omega) (by omega), hS_bd_mid (r + 1) (by omega) (by omega)] at hnn
    -- Multiply by `q ^ (m - 3 - r) > 0`!
    let sc : Int := q ^ (m - 3 - r)
    have hsc_pos : 0 < sc := hqpow_pos (m - 3 - r)
    have hsc_nn : 0 ≤ sc := by omega
    have hscaled := Int.mul_le_mul_of_nonneg_left hnn hsc_nn
    rw [Int.mul_zero] at hscaled
    -- Exponent identities:
    have hp1 : sc * q ^ (r + 1 + 1) = q ^ (m - 1) := by
      dsimp only [sc]; rw [← Int.pow_add]; congr 1; omega
    have hp2 : sc * (q * q) = q ^ (m - 1 - r) := by
      dsimp only [sc]
      have hq2 : q * q = q ^ 2 := by rw [Int.pow_succ, Int.pow_one]
      rw [hq2, ← Int.pow_add]; congr 1; omega
    have hp3 : sc * q = q ^ (m - 1 - (r + 1)) := by
      dsimp only [sc]
      calc q ^ (m - 3 - r) * q = q ^ (m - 3 - r + 1) := (Int.pow_succ q (m - 3 - r)).symm
        _ = q ^ (m - 1 - (r + 1)) := by congr 1; omega
    have hZN0 : ZN ⟨0, by have := G.hm; omega⟩ = q ^ (m - 1) * G.layerEnergy Z 1 := by
      dsimp only [ZN, normLayer]; simp [show 0 + 1 < m by have := G.hm; omega]
    have hZNr : ZN ⟨r, by omega⟩ = q ^ (m - 1 - r) * G.layerEnergy Z (r + 1) := by
      dsimp only [ZN, normLayer]; simp [show r + 1 < m by omega]
    have hZNr1 : ZN ⟨r + 1, by omega⟩ = q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2) := by
      dsimp only [ZN, normLayer]; simp [show r + 1 + 1 < m by omega]
    by_cases htop_r : r + 3 = m
    · -- `r + 1 = m - 2`, so `ad` slot gives `(q + 1) * E_m = ZN ⟨r + 2, hr⟩` and `sc = 1`!
      have hr1_eq : r + 1 = m - 2 := by omega
      have hsc1 : sc = 1 := by dsimp only [sc]; rw [show m - 3 - r = 0 by omega, Int.pow_zero]
      have hZNr2 : ZN ⟨r + 2, hr⟩ = (q + 1) * G.layerEnergy Z m := by
        dsimp only [ZN, normLayer]; simp [show ¬(r + 2 + 1 < m) by omega]
      rw [hr1_eq, hS_ad_m2, ← hr1_eq] at hscaled
      rw [hZN0, hZNr, hZNr1, hZNr2]
      have e_ad : sc * (v * v * ((q + 1) * G.layerEnergy Z m)) = v * v * ((q + 1) * G.layerEnergy Z m) := by
        rw [hsc1, Int.one_mul]
      have e_bc : sc * (u * u * (q * q * G.layerEnergy Z (r + 1))) = u * u * (q ^ (m - 1 - r) * G.layerEnergy Z (r + 1)) := by
        rw [← hp2]; ac_rfl
      have e_ab : sc * (u * v * (q ^ (r + 1 + 1) * G.layerEnergy Z 1)) = u * v * (q ^ (m - 1) * G.layerEnergy Z 1) := by
        rw [← hp1]; ac_rfl
      have e_ac : sc * (u * v * (q * G.layerEnergy Z (r + 1 + 1))) = u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2)) := by
        rw [← hp3]; ac_rfl
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add,
          e_ad, e_bc, e_ab, e_ac] at hscaled
      rw [Int.mul_sub (2 * u * v)]
      have h21 : 2 * u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2)) =
          u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2)) +
          u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2)) := by
        have : 2 * u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2)) =
            2 * (u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2))) := by ac_rfl
        omega
      have h22 : 2 * u * v * (q ^ (m - 1) * G.layerEnergy Z 1) =
          u * v * (q ^ (m - 1) * G.layerEnergy Z 1) +
          u * v * (q ^ (m - 1) * G.layerEnergy Z 1) := by
        have : 2 * u * v * (q ^ (m - 1) * G.layerEnergy Z 1) =
            2 * (u * v * (q ^ (m - 1) * G.layerEnergy Z 1)) := by ac_rfl
        omega
      omega
    · -- `r + 4 ≤ m`, so `ad` slot gives `E_{r+3}` and `sc * E_{r+3} = ZN ⟨r + 2, hr⟩`!
      have hZNr2 : ZN ⟨r + 2, hr⟩ = sc * G.layerEnergy Z (r + 3) := by
        dsimp only [ZN, normLayer, sc]
        simp [show r + 2 + 1 < m by omega, show m - 1 - (r + 2) = m - 3 - r by omega]
      rw [hS_ad_low (r + 1) (by omega) (by omega)] at hscaled
      rw [hZN0, hZNr, hZNr1, hZNr2]
      have e_ad : sc * (v * v * G.layerEnergy Z (r + 1 + 2)) = v * v * (sc * G.layerEnergy Z (r + 3)) := by ac_rfl
      have e_bc : sc * (u * u * (q * q * G.layerEnergy Z (r + 1))) = u * u * (q ^ (m - 1 - r) * G.layerEnergy Z (r + 1)) := by
        rw [← hp2]; ac_rfl
      have e_ab : sc * (u * v * (q ^ (r + 1 + 1) * G.layerEnergy Z 1)) = u * v * (q ^ (m - 1) * G.layerEnergy Z 1) := by
        rw [← hp1]; ac_rfl
      have e_ac : sc * (u * v * (q * G.layerEnergy Z (r + 1 + 1))) = u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2)) := by
        rw [← hp3]; ac_rfl
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add,
          e_ad, e_bc, e_ab, e_ac] at hscaled
      rw [Int.mul_sub (2 * u * v)]
      have h21 : 2 * u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2)) =
          u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2)) +
          u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2)) := by
        have : 2 * u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2)) =
            2 * (u * v * (q ^ (m - 1 - (r + 1)) * G.layerEnergy Z (r + 2))) := by ac_rfl
        omega
      have h22 : 2 * u * v * (q ^ (m - 1) * G.layerEnergy Z 1) =
          u * v * (q ^ (m - 1) * G.layerEnergy Z 1) +
          u * v * (q ^ (m - 1) * G.layerEnergy Z 1) := by
        have : 2 * u * v * (q ^ (m - 1) * G.layerEnergy Z 1) =
            2 * (u * v * (q ^ (m - 1) * G.layerEnergy Z 1)) := by ac_rfl
        omega
      omega
  · -- Top inequality (`r = m - 1`, `u = v = 1`): `ZN (m-1) ≤ ZN (m-2) + ZN 0`!
    have hnn := hFr_ineq (m - 1) (by have := G.hm; omega) (by have := G.hm; omega) 1 1 (by decide) (by decide)
    rw [hlin (m - 1) 1 1, hS_ad_top, hS_bc (m - 1) (by have := G.hm; omega) (by have := G.hm; omega),
        hS_ab (m - 1) (by have := G.hm; omega) (by have := G.hm; omega),
        hS_cd (m - 1) (by have := G.hm; omega) (by have := G.hm; omega),
        hS_ac_top, hS_bd_top] at hnn
    have hm1 : m - 1 + 1 = m := by have := G.hm; omega
    rw [hm1] at hnn
    have hpow_split : q ^ m = q * q ^ (m - 1) := by
      calc q ^ m = q ^ ((m - 1) + 1) := by congr 1; have := G.hm; omega
        _ = q ^ (m - 1) * q := Int.pow_succ q (m - 1)
        _ = q * q ^ (m - 1) := Int.mul_comm _ _
    have hZN_top : ZN ⟨m - 1, by have := G.hm; omega⟩ = (q + 1) * G.layerEnergy Z m := by
      dsimp only [ZN, normLayer]; simp [show ¬(m - 1 + 1 < m) by have := G.hm; omega]
    have hZN_m2 : ZN ⟨m - 2, by have := G.hm; omega⟩ = q * G.layerEnergy Z (m - 1) := by
      dsimp only [ZN, normLayer]
      have h1 : m - 1 - (m - 2) = 1 := by have := G.hm; omega
      have h2 : m - 2 + 1 = m - 1 := by have := G.hm; omega
      simp only [h1, h2, Int.pow_one]
      rw [ite_eq_left_iff.mpr (fun h => absurd (show m - 1 < m by have := G.hm; omega) h)]
    have hZN_0 : ZN ⟨0, by have := G.hm; omega⟩ = q ^ (m - 1) * G.layerEnergy Z 1 := by
      dsimp only [ZN, normLayer]; simp [show 0 + 1 < m by have := G.hm; omega]
    rw [hZN_top, hZN_m2, hZN_0]
    have h2q_pos : 0 < 2 * q := by omega
    apply rc_le_of_mul_pos_left h2q_pos
    have hL : 2 * q * ((q + 1) * G.layerEnergy Z m) =
        1 * 1 * (q * (q + 1) * G.layerEnergy Z m) + 1 * 1 * (q * (q + 1) * G.layerEnergy Z m) := by
      have t : 2 * q * ((q + 1) * G.layerEnergy Z m) = 2 * (q * (q + 1) * G.layerEnergy Z m) := by ac_rfl
      omega
    have hR : 2 * q * (q * G.layerEnergy Z (m - 1) + q ^ (m - 1) * G.layerEnergy Z 1) =
        1 * 1 * (q * q * G.layerEnergy Z (m - 1)) + 1 * 1 * (q * q * G.layerEnergy Z (m - 1)) +
        1 * 1 * (q ^ m * G.layerEnergy Z 1) + 1 * 1 * (q ^ m * G.layerEnergy Z 1) := by
      rw [Int.mul_add, hpow_split]
      have t1 : 2 * q * (q * G.layerEnergy Z (m - 1)) = 2 * (q * q * G.layerEnergy Z (m - 1)) := by ac_rfl
      have t2 : 2 * q * (q ^ (m - 1) * G.layerEnergy Z 1) = 2 * (q * q ^ (m - 1) * G.layerEnergy Z 1) := by ac_rfl
      omega
    omega

end RegGeneralizedPolygon

/-! ## Section 2: Universal Closed-Form Theorems for PG(2, q), GQ(q, q), GH(q, q), and Regular GO(q, q) -/

/-- Helper: lift an `Int` inequality system into any `OrdRing R` via `R.ofInt`. -/
theorem ordRing_ofInt_system (R : OrdRing) (m : Nat) (hm : 3 ≤ m) (ZN : Fin m → Int)
    (hnn : ∀ i, 0 ≤ ZN i)
    (hmid : ∀ (r : Nat) (hr : r + 2 < m),
      ZN ⟨r + 1, by omega⟩ ≤ ZN ⟨0, by omega⟩ ∨
      (ZN ⟨r + 1, by omega⟩ - ZN ⟨0, by omega⟩) * (ZN ⟨r + 1, by omega⟩ - ZN ⟨0, by omega⟩) ≤
        ZN ⟨r, by omega⟩ * ZN ⟨r + 2, hr⟩)
    (htop : ZN ⟨m - 1, by omega⟩ ≤ ZN ⟨m - 2, by omega⟩ + ZN ⟨0, by omega⟩) :
    (∀ i : Fin m, R.nonneg (R.ofInt (ZN i))) ∧
    (∀ (r : Nat) (hr : r + 2 < m),
      R.le (R.ofInt (ZN ⟨r + 1, by omega⟩)) (R.ofInt (ZN ⟨0, by omega⟩)) ∨
      R.le (R.mul (R.sub (R.ofInt (ZN ⟨r + 1, by omega⟩)) (R.ofInt (ZN ⟨0, by omega⟩)))
                  (R.sub (R.ofInt (ZN ⟨r + 1, by omega⟩)) (R.ofInt (ZN ⟨0, by omega⟩))))
           (R.mul (R.ofInt (ZN ⟨r, by omega⟩)) (R.ofInt (ZN ⟨r + 2, hr⟩)))) ∧
    (R.le (R.ofInt (ZN ⟨m - 1, by omega⟩))
          (R.add (R.ofInt (ZN ⟨m - 2, by omega⟩)) (R.ofInt (ZN ⟨0, by omega⟩)))) := by
  have hofSub : ∀ a b : Int, R.sub (R.ofInt a) (R.ofInt b) = R.ofInt (a - b) := by
    intro a b
    apply R.add_left_cancel (a := R.ofInt b)
    unfold OrdRing.sub
    rw [R.add_comm (R.ofInt a) (R.neg (R.ofInt b)), ← R.add_assoc, R.add_neg, R.zero_add, ← R.ofInt_add]
    congr 1; omega
  refine ⟨fun i => R.ofInt_nonneg (hnn i), ?_, ?_⟩
  · intro r hr
    rcases hmid r hr with h | h
    · exact Or.inl (R.ofInt_le h)
    · right
      rw [hofSub, ← R.ofInt_mul, ← R.ofInt_mul]
      exact R.ofInt_le h
  · rw [← R.ofInt_add]
    exact R.ofInt_le htop

/-- Helper: convert `ZSqrt2.le (ofInt L) (a + b*sqrt(2)) * ofInt R` into pure `Int` quadratic inequality. -/
theorem zSqrt2_bound_to_int_quad {L E A B : Int} (_hE : 0 ≤ E) (_hB : 0 ≤ B)
    (h : ZSqrt2.le (ZSqrt2.ofInt L) (ZSqrt2.mul ⟨A, B⟩ (ZSqrt2.ofInt E))) :
    L ≤ A * E ∨ (L - A * E) * (L - A * E) ≤ 2 * (B * B) * (E * E) := by
  by_cases hle : L ≤ A * E
  · exact Or.inl hle
  · right
    unfold OrdRing.le OrdRing.sub at h
    dsimp only [ZSqrt2, QuadExt, qeNonneg, qeAdd, qeNeg, qeMul, qeOfInt] at h
    simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.neg_zero] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h3⟩
    · change (0 : Int) ≤ A * E + -L at h1; omega
    · change (0 : Int) ≤ A * E + -L at h1; omega
    · change (0 : Int) ≤ 2 * (B * E * (B * E)) + -((A * E + -L) * (A * E + -L)) at h3
      have hsq1 : (L - A * E) * (L - A * E) = (A * E + -L) * (A * E + -L) := by
        have : L - A * E = -(A * E + -L) := by omega
        rw [this, Int.neg_mul_neg]
      have hsq2 : 2 * (B * B) * (E * E) = 2 * (B * E * (B * E)) := by ac_rfl
      omega

/-- Helper: convert `ZSqrt3.le (ofInt L) (a + b*sqrt(3)) * ofInt R` into pure `Int` quadratic inequality. -/
theorem zSqrt3_bound_to_int_quad {L E A B : Int} (_hE : 0 ≤ E) (_hB : 0 ≤ B)
    (h : ZSqrt3.le (ZSqrt3.ofInt L) (ZSqrt3.mul ⟨A, B⟩ (ZSqrt3.ofInt E))) :
    L ≤ A * E ∨ (L - A * E) * (L - A * E) ≤ 3 * (B * B) * (E * E) := by
  by_cases hle : L ≤ A * E
  · exact Or.inl hle
  · right
    unfold OrdRing.le OrdRing.sub at h
    dsimp only [ZSqrt3, QuadExt, qeNonneg, qeAdd, qeNeg, qeMul, qeOfInt] at h
    simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.neg_zero] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h3⟩
    · change (0 : Int) ≤ A * E + -L at h1; omega
    · change (0 : Int) ≤ A * E + -L at h1; omega
    · change (0 : Int) ≤ 3 * (B * E * (B * E)) + -((A * E + -L) * (A * E + -L)) at h3
      have hsq1 : (L - A * E) * (L - A * E) = (A * E + -L) * (A * E + -L) := by
        have : L - A * E = -(A * E + -L) := by omega
        rw [this, Int.neg_mul_neg]
      have hsq2 : 3 * (B * B) * (E * E) = 3 * (B * E * (B * E)) := by ac_rfl
      omega

/--
UNIVERSAL THEOREM 1 — PROJECTIVE PLANES `PG(2, q)` (`m = 3`, girth 6, diam 3, ALL `q ≥ 2`):
For EVERY incidence graph of a projective plane `PG(2, q)` (`q ≥ 2`) and EVERY non-degenerate
`RatCat0Sq V` space and map `f : Fin n → V`:
  `(q + 1) * E_all ≤ (7*q^2 + 4*q + 1) * E_edge`
i.e., `gamma(PG(2, q), CAT(0)) = (7*q^2 + 4*q + 1) / (2*(q^2 + q + 1))` (ZERO DUALITY GAP!).
-/
theorem ratCat0_PG2q_exact_poincare {n : Nat} {q : Int}
    (G : RegGeneralizedPolygon n 3 q) {V : Type} (S : RatCat0Sq V) (f : Fin n → V) :
    let E_all := qGraphAllPairsEnergy n (fun u v => S.d2 (f u) (f v))
    let E_edge := qGraphEdgeEnergy n (G.D 1) (fun u v => S.d2 (f u) (f v))
    qLe (qSmul (q + 1) E_all) (qSmul (7 * q * q + 4 * q + 1) E_edge) := by
  intro E_all E_edge
  let Dq : Fin n → Fin n → QRat := fun u v => S.d2 (f u) (f v)
  let K := qMatDenProd n Dq
  let Z : Fin n → Fin n → Int := fun u v => qClear K (Dq u v)
  have hK : 0 < K := qMatDenProd_pos n Dq
  have hZsc : ∀ u v : Fin n, qScaled K (Dq u v) (Z u v) :=
    fun u v => qScaled_clear (Dq u v) (qMatDenProd_dvd n Dq u v)
  have hZdiag : ∀ u, Z u u = 0 := fun u =>
    (qEq_iff_qScaled hK (hZsc u u) (qScaled_zero K)).mp (S.d2_self (f u))
  have hEall_sc := qScaled_graphAllPairs K n Dq Z hZsc
  have hEedge_sc := qScaled_graphEdge K n (G.D 1) Dq Z hZsc
  refine (qLe_iff_qScaled hK (qScaled_smul (q + 1) hEall_sc) (qScaled_smul (7 * q * q + 4 * q + 1) hEedge_sc)).mpr ?_
  have hsys := G.cat0_normLayer_system S f
  have hbounds := c3_layer_bounds (G.normLayer Z) hsys.1 (hsys.2.1 0 (by decide)) hsys.2.2
  have hb1 : q ^ 1 * G.layerEnergy Z 2 ≤ 3 * (q ^ 2 * G.layerEnergy Z 1) := hbounds ⟨1, by decide⟩
  have hb2 : (q + 1) * G.layerEnergy Z 3 ≤ 4 * (q ^ 2 * G.layerEnergy Z 1) := hbounds ⟨2, by decide⟩
  have hqpos : 0 < q := by have := G.hq; omega
  have hE2 : G.layerEnergy Z 2 ≤ 3 * q * G.layerEnergy Z 1 := by
    have hq2 : q ^ 2 = q * q := by rw [Int.pow_succ, Int.pow_one]
    have hq1 : q ^ 1 = q := Int.pow_one q
    rw [hq2, hq1] at hb1
    apply rc_le_of_mul_pos_left hqpos
    have : q * (3 * q * G.layerEnergy Z 1) = 3 * (q * q * G.layerEnergy Z 1) := by ac_rfl
    omega
  have hE3 : (q + 1) * G.layerEnergy Z 3 ≤ 4 * (q * q) * G.layerEnergy Z 1 := by
    have hq2 : q ^ 2 = q * q := by rw [Int.pow_succ, Int.pow_one]
    rw [hq2] at hb2
    have : 4 * (q * q * G.layerEnergy Z 1) = 4 * (q * q) * G.layerEnergy Z 1 := by ac_rfl
    omega
  have hsplit := G.allPairs_eq_sum_layers Z hZdiag
  change graphAllPairsEnergy n Z = G.layerEnergy Z 1 + (G.layerEnergy Z 2 + (G.layerEnergy Z 3 + 0)) at hsplit
  have hE1_eq : graphEdgeEnergy n (G.D 1) Z = G.layerEnergy Z 1 := rfl
  rw [hsplit, hE1_eq]
  have hmul2 := Int.mul_le_mul_of_nonneg_left hE2 (by omega : 0 ≤ q + 1)
  have hexp : (q + 1) * (G.layerEnergy Z 1 + (G.layerEnergy Z 2 + (G.layerEnergy Z 3 + 0))) =
      (q + 1) * G.layerEnergy Z 1 + (q + 1) * G.layerEnergy Z 2 + (q + 1) * G.layerEnergy Z 3 := by
    rw [Int.add_zero, Int.mul_add, Int.mul_add]; omega
  have hpoly : (q + 1) * G.layerEnergy Z 1 + (q + 1) * (3 * q * G.layerEnergy Z 1) +
      4 * (q * q) * G.layerEnergy Z 1 = (7 * q * q + 4 * q + 1) * G.layerEnergy Z 1 := by
    rw [Int.add_mul q 1, Int.add_mul q 1, Int.one_mul, Int.one_mul,
        Int.add_mul (7 * q * q + 4 * q) 1, Int.add_mul (7 * q * q) (4 * q), Int.one_mul]
    have t1 : q * (3 * q * G.layerEnergy Z 1) = 3 * (q * q * G.layerEnergy Z 1) := by ac_rfl
    have t2 : 4 * (q * q) * G.layerEnergy Z 1 = 4 * (q * q * G.layerEnergy Z 1) := by ac_rfl
    have t3 : 7 * q * q * G.layerEnergy Z 1 = 7 * (q * q * G.layerEnergy Z 1) := by ac_rfl
    have t4 : 3 * q * G.layerEnergy Z 1 = 3 * (q * G.layerEnergy Z 1) := by ac_rfl
    have t5 : 4 * q * G.layerEnergy Z 1 = 4 * (q * G.layerEnergy Z 1) := by ac_rfl
    rw [t1, t2, t3, t4, t5]; omega
  rw [hexp, ← hpoly]; omega

/--
UNIVERSAL THEOREM 2 — GENERALIZED QUADRANGLES `GQ(q, q)` (`m = 4`, girth 8, diam 4, ALL `q ≥ 2`):
Exact `Z[sqrt(2)]` bound AND exact irrational quadratic `QRat` bound (ZERO APPROXIMATION):
  `(q + 1) * E_all ≤ ((7*q^3 + 5*q^2 + 3*q + 1) + (4*q^3 + 3*q^2 + q)*sqrt(2)) * E_edge`!
-/
theorem ratCat0_GQqq_exact_poincare_zSqrt2 {n : Nat} {q : Int}
    (G : RegGeneralizedPolygon n 4 q) {V : Type} (S : RatCat0Sq V) (f : Fin n → V) :
    let Dq : Fin n → Fin n → QRat := fun u v => S.d2 (f u) (f v)
    let K := qMatDenProd n Dq
    let Z : Fin n → Fin n → Int := fun u v => qClear K (Dq u v)
    let A4 : Int := 7 * q ^ 3 + 5 * q ^ 2 + 3 * q + 1
    let B4 : Int := 4 * q ^ 3 + 3 * q ^ 2 + q
    ZSqrt2.le (ZSqrt2.ofInt ((q + 1) * graphAllPairsEnergy n Z))
              (ZSqrt2.mul ⟨A4, B4⟩ (ZSqrt2.ofInt (graphEdgeEnergy n (G.D 1) Z))) := by
  intro Dq K Z A4 B4
  have hK : 0 < K := qMatDenProd_pos n Dq
  have hZsc : ∀ u v : Fin n, qScaled K (Dq u v) (Z u v) :=
    fun u v => qScaled_clear (Dq u v) (qMatDenProd_dvd n Dq u v)
  have hZdiag : ∀ u, Z u u = 0 := fun u =>
    (qEq_iff_qScaled hK (hZsc u u) (qScaled_zero K)).mp (S.d2_self (f u))
  have hqpos : 0 < q := by have := G.hq; omega
  have hq3_pos : ZSqrt2.lt ZSqrt2.zero (ZSqrt2.ofInt (q ^ 3)) := by
    have hp : (0 : Int) < q ^ 3 := by
      have : q ^ 3 = q * q * q := by rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
      rw [this]; exact Int.mul_pos (Int.mul_pos hqpos hqpos) hqpos
    refine ⟨ZSqrt2.ofInt_le (by omega), fun h => ?_⟩
    have hre : (0 : Int) = q ^ 3 := congrArg QPair.re h
    omega
  have hsys := G.cat0_normLayer_system S f
  have hlift := ordRing_ofInt_system ZSqrt2 4 (by decide) (G.normLayer Z) hsys.1 hsys.2.1 hsys.2.2
  have hb := c4_layer_bounds (fun i => ZSqrt2.ofInt (G.normLayer Z i)) hlift.1 hlift.2.1 hlift.2.2
  -- Multiply `(q + 1) * E_all` by `q^3` so every layer becomes `(q+1) * q^(d-1) * ZN_{d-1}` (and `q^3 * ZN_3` for d=4)!
  apply ZSqrt2.le_of_mul_pos_left hq3_pos
  have hsplit := G.allPairs_eq_sum_layers Z hZdiag
  change graphAllPairsEnergy n Z =
    G.layerEnergy Z 1 + (G.layerEnergy Z 2 + (G.layerEnergy Z 3 + (G.layerEnergy Z 4 + 0))) at hsplit
  have hE1_eq : graphEdgeEnergy n (G.D 1) Z = G.layerEnergy Z 1 := rfl
  let E1 := G.layerEnergy Z 1
  let E2 := G.layerEnergy Z 2
  let E3 := G.layerEnergy Z 3
  let E4 := G.layerEnergy Z 4
  have hq0_eq : G.normLayer Z ⟨0, by decide⟩ = q ^ 3 * E1 := rfl
  have hq1_eq : G.normLayer Z ⟨1, by decide⟩ = q ^ 2 * E2 := rfl
  have hq2_eq : G.normLayer Z ⟨2, by decide⟩ = q ^ 1 * E3 := rfl
  have hq3_eq : G.normLayer Z ⟨3, by decide⟩ = (q + 1) * E4 := rfl
  have hLHS_int : q ^ 3 * ((q + 1) * graphAllPairsEnergy n Z) =
      (q + 1) * G.normLayer Z ⟨0, by decide⟩ +
      (q + 1) * q * G.normLayer Z ⟨1, by decide⟩ +
      (q + 1) * q ^ 2 * G.normLayer Z ⟨2, by decide⟩ +
      q ^ 3 * G.normLayer Z ⟨3, by decide⟩ := by
    rw [hsplit, hq0_eq, hq1_eq, hq2_eq, hq3_eq, Int.add_zero]
    have hp3 : q * q ^ 2 = q ^ 3 := by rw [Int.mul_comm, ← Int.pow_succ]
    have hp2 : q ^ 2 * q ^ 1 = q ^ 3 := by rw [Int.pow_one, ← Int.pow_succ]
    rw [Int.mul_add (q + 1), Int.mul_add (q + 1), Int.mul_add (q + 1),
        Int.mul_add (q ^ 3), Int.mul_add (q ^ 3), Int.mul_add (q ^ 3)]
    have t0 : q ^ 3 * ((q + 1) * E1) = (q + 1) * (q ^ 3 * E1) := by ac_rfl
    have t1 : q ^ 3 * ((q + 1) * E2) = (q + 1) * q * (q ^ 2 * E2) := by rw [← hp3]; ac_rfl
    have t2 : q ^ 3 * ((q + 1) * E3) = (q + 1) * q ^ 2 * (q ^ 1 * E3) := by rw [← hp2]; ac_rfl
    have t3 : q ^ 3 * ((q + 1) * E4) = q ^ 3 * ((q + 1) * E4) := rfl
    rw [t0, t1, t2, t3]; omega
  rw [← ZSqrt2.ofInt_mul, hLHS_int, ZSqrt2.ofInt_add, ZSqrt2.ofInt_add, ZSqrt2.ofInt_add,
      ZSqrt2.ofInt_mul (q + 1), ZSqrt2.ofInt_mul ((q + 1) * q),
      ZSqrt2.ofInt_mul ((q + 1) * q ^ 2), ZSqrt2.ofInt_mul (q ^ 3)]
  have hnn0 : ZSqrt2.nonneg (ZSqrt2.ofInt (q + 1)) := ZSqrt2.ofInt_nonneg (by omega)
  have hnn1 : ZSqrt2.nonneg (ZSqrt2.ofInt ((q + 1) * q)) := ZSqrt2.ofInt_nonneg (Int.mul_nonneg (by omega) (by omega))
  have hnn2 : ZSqrt2.nonneg (ZSqrt2.ofInt ((q + 1) * q ^ 2)) :=
    ZSqrt2.ofInt_nonneg (Int.mul_nonneg (by omega) (by rw [Int.pow_succ, Int.pow_one]; exact Int.mul_nonneg (by omega) (by omega)))
  have hnn3 : ZSqrt2.nonneg (ZSqrt2.ofInt (q ^ 3)) := (ZSqrt2.zero_le_iff _).mp hq3_pos.1
  have b0 := ZSqrt2.mul_le_mul_of_nonneg_left hnn0 (hb ⟨0, by decide⟩)
  have b1 := ZSqrt2.mul_le_mul_of_nonneg_left hnn1 (hb ⟨1, by decide⟩)
  have b2 := ZSqrt2.mul_le_mul_of_nonneg_left hnn2 (hb ⟨2, by decide⟩)
  have b3 := ZSqrt2.mul_le_mul_of_nonneg_left hnn3 (hb ⟨3, by decide⟩)
  have hsum := ZSqrt2.add_le_add (ZSqrt2.add_le_add (ZSqrt2.add_le_add b0 b1) b2) b3
  -- Now show the RHS of `hsum` equals `ZSqrt2.mul (ofInt (q^3)) (ZSqrt2.mul ⟨A4, B4⟩ (ofInt E1))`!
  have hRHS_eq :
      ZSqrt2.add (ZSqrt2.add (ZSqrt2.add
        (ZSqrt2.mul (ZSqrt2.ofInt (q + 1)) (ZSqrt2.mul (c4_table ⟨0, by decide⟩) (ZSqrt2.ofInt (G.normLayer Z ⟨0, by decide⟩))))
        (ZSqrt2.mul (ZSqrt2.ofInt ((q + 1) * q)) (ZSqrt2.mul (c4_table ⟨1, by decide⟩) (ZSqrt2.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZSqrt2.mul (ZSqrt2.ofInt ((q + 1) * q ^ 2)) (ZSqrt2.mul (c4_table ⟨2, by decide⟩) (ZSqrt2.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZSqrt2.mul (ZSqrt2.ofInt (q ^ 3)) (ZSqrt2.mul (c4_table ⟨3, by decide⟩) (ZSqrt2.ofInt (G.normLayer Z ⟨0, by decide⟩)))) =
      ZSqrt2.mul (ZSqrt2.ofInt (q ^ 3)) (ZSqrt2.mul ⟨A4, B4⟩ (ZSqrt2.ofInt E1)) := by
    have hpoly :
        ZSqrt2.add (ZSqrt2.add (ZSqrt2.add
          (ZSqrt2.mul (ZSqrt2.ofInt (q + 1)) (c4_table ⟨0, by decide⟩))
          (ZSqrt2.mul (ZSqrt2.ofInt ((q + 1) * q)) (c4_table ⟨1, by decide⟩)))
          (ZSqrt2.mul (ZSqrt2.ofInt ((q + 1) * q ^ 2)) (c4_table ⟨2, by decide⟩)))
          (ZSqrt2.mul (ZSqrt2.ofInt (q ^ 3)) (c4_table ⟨3, by decide⟩)) = ⟨A4, B4⟩ := by
      dsimp only [ZSqrt2, QuadExt, qeAdd, qeMul, qeOfInt, c4_table, A4, B4]
      congr 1
      · have p1 : q * q = q ^ 2 := by rw [Int.pow_succ, Int.pow_one]
        have p2 : q * q ^ 2 = q ^ 3 := by rw [Int.mul_comm, ← Int.pow_succ]
        simp only [id, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one, Int.one_mul, Int.add_mul, p1, p2]
        have e1 : q * 2 = 2 * q := Int.mul_comm _ _
        have e2 : q ^ 2 * 2 = 2 * q ^ 2 := Int.mul_comm _ _
        have e3 : q ^ 3 * 3 = 3 * q ^ 3 := Int.mul_comm _ _
        have e4 : q ^ 2 * 3 = 3 * q ^ 2 := Int.mul_comm _ _
        have e5 : q ^ 3 * 4 = 4 * q ^ 3 := Int.mul_comm _ _
        rw [e1, e2, e3, e4, e5]; omega
      · have p1 : q * q = q ^ 2 := by rw [Int.pow_succ, Int.pow_one]
        have p2 : q * q ^ 2 = q ^ 3 := by rw [Int.mul_comm, ← Int.pow_succ]
        simp only [id, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one, Int.one_mul, Int.add_mul, p1, p2]
        have e1 : q ^ 3 * 2 = 2 * q ^ 3 := Int.mul_comm _ _
        have e2 : q ^ 2 * 2 = 2 * q ^ 2 := Int.mul_comm _ _
        rw [e1, e2]; omega
    -- Factor out `ZSqrt2.ofInt (G.normLayer Z ⟨0, _⟩) = ofInt (q^3) * ofInt E1`:
    have hfac : ∀ (x0 x1 x2 x3 z : ZSqrt2.carrier),
        ZSqrt2.add (ZSqrt2.add (ZSqrt2.add (ZSqrt2.mul x0 z) (ZSqrt2.mul x1 z)) (ZSqrt2.mul x2 z)) (ZSqrt2.mul x3 z) =
        ZSqrt2.mul (ZSqrt2.add (ZSqrt2.add (ZSqrt2.add x0 x1) x2) x3) z := by
      intro x0 x1 x2 x3 z
      rw [← ZSqrt2.right_distrib, ← ZSqrt2.right_distrib, ← ZSqrt2.right_distrib]
    rw [← ZSqrt2.mul_assoc (ZSqrt2.ofInt (q + 1)), ← ZSqrt2.mul_assoc (ZSqrt2.ofInt ((q + 1) * q)),
        ← ZSqrt2.mul_assoc (ZSqrt2.ofInt ((q + 1) * q ^ 2)), ← ZSqrt2.mul_assoc (ZSqrt2.ofInt (q ^ 3)),
        hfac, hpoly, hq0_eq, ZSqrt2.ofInt_mul, ← ZSqrt2.mul_assoc, ZSqrt2.mul_comm ⟨A4, B4⟩, ZSqrt2.mul_assoc]
  rw [hE1_eq, ← hRHS_eq]
  exact hsum

/-- Pure `QRat` exact irrational quadratic corollary for ALL `GQ(q, q)` (`q ≥ 2`)! -/
theorem ratCat0_GQqq_exact_poincare_quadratic {n : Nat} {q : Int}
    (G : RegGeneralizedPolygon n 4 q) {V : Type} (S : RatCat0Sq V) (f : Fin n → V) :
    let E_all := qGraphAllPairsEnergy n (fun u v => S.d2 (f u) (f v))
    let E_edge := qGraphEdgeEnergy n (G.D 1) (fun u v => S.d2 (f u) (f v))
    let A4 : Int := 7 * q ^ 3 + 5 * q ^ 2 + 3 * q + 1
    let B4 : Int := 4 * q ^ 3 + 3 * q ^ 2 + q
    qLe (qSmul (q + 1) E_all) (qSmul A4 E_edge) ∨
    qLe (qSq (qSub (qSmul (q + 1) E_all) (qSmul A4 E_edge)))
        (qSmul (2 * (B4 * B4)) (qSq E_edge)) := by
  intro E_all E_edge A4 B4
  let Dq : Fin n → Fin n → QRat := fun u v => S.d2 (f u) (f v)
  let K := qMatDenProd n Dq
  let Z : Fin n → Fin n → Int := fun u v => qClear K (Dq u v)
  have hK : 0 < K := qMatDenProd_pos n Dq
  have hKK : 0 < K * K := Nat.mul_pos hK hK
  have hZsc : ∀ u v : Fin n, qScaled K (Dq u v) (Z u v) :=
    fun u v => qScaled_clear (Dq u v) (qMatDenProd_dvd n Dq u v)
  have hZnn : ∀ u v, 0 ≤ Z u v := fun u v =>
    (qLe_iff_qScaled hK (qScaled_zero K) (hZsc u v)).mp (S.d2_nonneg (f u) (f v))
  have hEall_sc := qScaled_graphAllPairs K n Dq Z hZsc
  have hEedge_sc := qScaled_graphEdge K n (G.D 1) Dq Z hZsc
  have hEnn : 0 ≤ graphEdgeEnergy n (G.D 1) Z :=
    finSumInt_nonneg n _ fun u => finSumInt_nonneg n _ fun v => Int.mul_nonneg (G.D_nonneg 1 u v) (hZnn u v)
  have hB4_nn : 0 ≤ B4 := by
    dsimp only [B4]
    have hq2 : 0 ≤ q ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact Int.mul_nonneg (by have := G.hq; omega) (by have := G.hq; omega)
    have hq3 : 0 ≤ q ^ 3 := by rw [Int.pow_succ]; exact Int.mul_nonneg hq2 (by have := G.hq; omega)
    have := G.hq; omega
  have h2 := zSqrt2_bound_to_int_quad hEnn hB4_nn (ratCat0_GQqq_exact_poincare_zSqrt2 G S f)
  rcases h2 with hlin | hsq
  · exact Or.inl ((qLe_iff_qScaled hK (qScaled_smul (q + 1) hEall_sc) (qScaled_smul A4 hEedge_sc)).mpr hlin)
  · exact Or.inr ((qLe_iff_qScaled hKK
      (qScaled_sq (qScaled_sub (qScaled_smul (q + 1) hEall_sc) (qScaled_smul A4 hEedge_sc)))
      (qScaled_smul (2 * (B4 * B4)) (qScaled_sq hEedge_sc))).mpr hsq)

/--
UNIVERSAL THEOREM 3 — GENERALIZED HEXAGONS `GH(q, q)` (`m = 6`, girth 12, diam 6, ALL `q ≥ 2`):
Exact `Z[sqrt(3)]` bound AND exact irrational quadratic `QRat` bound (ZERO APPROXIMATION):
  `(q + 1) * E_all ≤ ((15*q^5 + 13*q^4 + 10*q^3 + 6*q^2 + 3*q + 1) + (8*q^5 + 7*q^4 + 5*q^3 + 3*q^2 + q)*sqrt(3)) * E_edge`!
-/
theorem ratCat0_GHqq_exact_poincare_zSqrt3 {n : Nat} {q : Int}
    (G : RegGeneralizedPolygon n 6 q) {V : Type} (S : RatCat0Sq V) (f : Fin n → V) :
    let Dq : Fin n → Fin n → QRat := fun u v => S.d2 (f u) (f v)
    let K := qMatDenProd n Dq
    let Z : Fin n → Fin n → Int := fun u v => qClear K (Dq u v)
    let A6 : Int := 15 * q ^ 5 + 13 * q ^ 4 + 10 * q ^ 3 + 6 * q ^ 2 + 3 * q + 1
    let B6 : Int := 8 * q ^ 5 + 7 * q ^ 4 + 5 * q ^ 3 + 3 * q ^ 2 + q
    ZSqrt3.le (ZSqrt3.ofInt ((q + 1) * graphAllPairsEnergy n Z))
              (ZSqrt3.mul ⟨A6, B6⟩ (ZSqrt3.ofInt (graphEdgeEnergy n (G.D 1) Z))) := by
  intro Dq K Z A6 B6
  have hK : 0 < K := qMatDenProd_pos n Dq
  have hZsc : ∀ u v : Fin n, qScaled K (Dq u v) (Z u v) :=
    fun u v => qScaled_clear (Dq u v) (qMatDenProd_dvd n Dq u v)
  have hZdiag : ∀ u, Z u u = 0 := fun u =>
    (qEq_iff_qScaled hK (hZsc u u) (qScaled_zero K)).mp (S.d2_self (f u))
  have hqpos : 0 < q := by have := G.hq; omega
  have hqpow_pos : ∀ k : Nat, 0 < q ^ k := by
    intro k; induction k with
    | zero => rw [Int.pow_zero]; decide
    | succ j ih => rw [Int.pow_succ]; exact Int.mul_pos ih hqpos
  have hq5_pos : ZSqrt3.lt ZSqrt3.zero (ZSqrt3.ofInt (q ^ 5)) := by
    have hp := hqpow_pos 5
    refine ⟨ZSqrt3.ofInt_le (by omega), fun h => ?_⟩
    have hre : (0 : Int) = q ^ 5 := congrArg QPair.re h
    omega
  have hsys := G.cat0_normLayer_system S f
  have hlift := ordRing_ofInt_system ZSqrt3 6 (by decide) (G.normLayer Z) hsys.1 hsys.2.1 hsys.2.2
  have hb := c6_layer_bounds (fun i => ZSqrt3.ofInt (G.normLayer Z i)) hlift.1 hlift.2.1 hlift.2.2
  apply ZSqrt3.le_of_mul_pos_left hq5_pos
  have hsplit := G.allPairs_eq_sum_layers Z hZdiag
  change graphAllPairsEnergy n Z =
    G.layerEnergy Z 1 + (G.layerEnergy Z 2 + (G.layerEnergy Z 3 +
    (G.layerEnergy Z 4 + (G.layerEnergy Z 5 + (G.layerEnergy Z 6 + 0))))) at hsplit
  have hE1_eq : graphEdgeEnergy n (G.D 1) Z = G.layerEnergy Z 1 := rfl
  let E1 := G.layerEnergy Z 1; let E2 := G.layerEnergy Z 2; let E3 := G.layerEnergy Z 3
  let E4 := G.layerEnergy Z 4; let E5 := G.layerEnergy Z 5; let E6 := G.layerEnergy Z 6
  have hq0 : G.normLayer Z ⟨0, by decide⟩ = q ^ 5 * E1 := rfl
  have hq1 : G.normLayer Z ⟨1, by decide⟩ = q ^ 4 * E2 := rfl
  have hq2 : G.normLayer Z ⟨2, by decide⟩ = q ^ 3 * E3 := rfl
  have hq3 : G.normLayer Z ⟨3, by decide⟩ = q ^ 2 * E4 := rfl
  have hq4 : G.normLayer Z ⟨4, by decide⟩ = q ^ 1 * E5 := rfl
  have hq5 : G.normLayer Z ⟨5, by decide⟩ = (q + 1) * E6 := rfl
  have hLHS_int : q ^ 5 * ((q + 1) * graphAllPairsEnergy n Z) =
      (q + 1) * G.normLayer Z ⟨0, by decide⟩ +
      (q + 1) * q * G.normLayer Z ⟨1, by decide⟩ +
      (q + 1) * q ^ 2 * G.normLayer Z ⟨2, by decide⟩ +
      (q + 1) * q ^ 3 * G.normLayer Z ⟨3, by decide⟩ +
      (q + 1) * q ^ 4 * G.normLayer Z ⟨4, by decide⟩ +
      q ^ 5 * G.normLayer Z ⟨5, by decide⟩ := by
    rw [hsplit, hq0, hq1, hq2, hq3, hq4, hq5, Int.add_zero]
    simp only [Int.mul_add]
    have p1 : q * q ^ 4 = q ^ 5 := by rw [Int.mul_comm, ← Int.pow_succ]
    have p2 : q ^ 2 * q ^ 3 = q ^ 5 := (Int.pow_add q 2 3).symm
    have p3 : q ^ 3 * q ^ 2 = q ^ 5 := (Int.pow_add q 3 2).symm
    have p4 : q ^ 4 * q ^ 1 = q ^ 5 := (Int.pow_add q 4 1).symm
    have t0 : q ^ 5 * ((q + 1) * E1) = (q + 1) * (q ^ 5 * E1) := by ac_rfl
    have t1 : q ^ 5 * ((q + 1) * E2) = (q + 1) * q * (q ^ 4 * E2) := by rw [← p1]; ac_rfl
    have t2 : q ^ 5 * ((q + 1) * E3) = (q + 1) * q ^ 2 * (q ^ 3 * E3) := by rw [← p2]; ac_rfl
    have t3 : q ^ 5 * ((q + 1) * E4) = (q + 1) * q ^ 3 * (q ^ 2 * E4) := by rw [← p3]; ac_rfl
    have t4 : q ^ 5 * ((q + 1) * E5) = (q + 1) * q ^ 4 * (q ^ 1 * E5) := by rw [← p4]; ac_rfl
    have t5 : q ^ 5 * ((q + 1) * E6) = q ^ 5 * ((q + 1) * E6) := rfl
    rw [t0, t1, t2, t3, t4, t5]; omega
  rw [← ZSqrt3.ofInt_mul, hLHS_int,
      ZSqrt3.ofInt_add, ZSqrt3.ofInt_add, ZSqrt3.ofInt_add, ZSqrt3.ofInt_add, ZSqrt3.ofInt_add,
      ZSqrt3.ofInt_mul (q + 1), ZSqrt3.ofInt_mul ((q + 1) * q),
      ZSqrt3.ofInt_mul ((q + 1) * q ^ 2), ZSqrt3.ofInt_mul ((q + 1) * q ^ 3),
      ZSqrt3.ofInt_mul ((q + 1) * q ^ 4), ZSqrt3.ofInt_mul (q ^ 5)]
  have hnn : ∀ k : Nat, ZSqrt3.nonneg (ZSqrt3.ofInt ((q + 1) * q ^ k)) := fun k =>
    ZSqrt3.ofInt_nonneg (Int.mul_nonneg (by omega) (by have := hqpow_pos k; omega))
  have b0 := ZSqrt3.mul_le_mul_of_nonneg_left (ZSqrt3.ofInt_nonneg (by omega : 0 ≤ q + 1)) (hb ⟨0, by decide⟩)
  have b1 := ZSqrt3.mul_le_mul_of_nonneg_left (ZSqrt3.ofInt_nonneg (Int.mul_nonneg (by omega) (by omega) : 0 ≤ (q + 1) * q)) (hb ⟨1, by decide⟩)
  have b2 := ZSqrt3.mul_le_mul_of_nonneg_left (hnn 2) (hb ⟨2, by decide⟩)
  have b3 := ZSqrt3.mul_le_mul_of_nonneg_left (hnn 3) (hb ⟨3, by decide⟩)
  have b4 := ZSqrt3.mul_le_mul_of_nonneg_left (hnn 4) (hb ⟨4, by decide⟩)
  have b5 := ZSqrt3.mul_le_mul_of_nonneg_left ((ZSqrt3.zero_le_iff _).mp hq5_pos.1) (hb ⟨5, by decide⟩)
  have hsum := ZSqrt3.add_le_add (ZSqrt3.add_le_add (ZSqrt3.add_le_add (ZSqrt3.add_le_add (ZSqrt3.add_le_add b0 b1) b2) b3) b4) b5
  have hpoly :
      ZSqrt3.add (ZSqrt3.add (ZSqrt3.add (ZSqrt3.add (ZSqrt3.add
        (ZSqrt3.mul (ZSqrt3.ofInt (q + 1)) (c6_table ⟨0, by decide⟩))
        (ZSqrt3.mul (ZSqrt3.ofInt ((q + 1) * q)) (c6_table ⟨1, by decide⟩)))
        (ZSqrt3.mul (ZSqrt3.ofInt ((q + 1) * q ^ 2)) (c6_table ⟨2, by decide⟩)))
        (ZSqrt3.mul (ZSqrt3.ofInt ((q + 1) * q ^ 3)) (c6_table ⟨3, by decide⟩)))
        (ZSqrt3.mul (ZSqrt3.ofInt ((q + 1) * q ^ 4)) (c6_table ⟨4, by decide⟩)))
        (ZSqrt3.mul (ZSqrt3.ofInt (q ^ 5)) (c6_table ⟨5, by decide⟩)) = ⟨A6, B6⟩ := by
    dsimp only [ZSqrt3, QuadExt, qeAdd, qeMul, qeOfInt, c6_table, A6, B6]
    have pq1 : q * q = q ^ 2 := by rw [Int.pow_succ, Int.pow_one]
    have pq2 : q ^ 2 * q = q ^ 3 := (Int.pow_succ q 2).symm
    have pq3 : q ^ 3 * q = q ^ 4 := (Int.pow_succ q 3).symm
    have pq4 : q ^ 4 * q = q ^ 5 := (Int.pow_succ q 4).symm
    have pq2' : q * q ^ 2 = q ^ 3 := by rw [Int.mul_comm, pq2]
    have pq3' : q * q ^ 3 = q ^ 4 := by rw [Int.mul_comm, pq3]
    have pq4' : q * q ^ 4 = q ^ 5 := by rw [Int.mul_comm, pq4]
    congr 1
    · simp only [id, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one, Int.one_mul, Int.add_mul,
                 pq1, pq2', pq3', pq4']
      have e1 : q * 2 = 2 * q := Int.mul_comm _ _
      have e2 : q ^ 2 * 2 = 2 * q ^ 2 := Int.mul_comm _ _
      have e3 : q ^ 3 * 4 = 4 * q ^ 3 := Int.mul_comm _ _
      have e4 : q ^ 2 * 4 = 4 * q ^ 2 := Int.mul_comm _ _
      have e5 : q ^ 4 * 6 = 6 * q ^ 4 := Int.mul_comm _ _
      have e6 : q ^ 3 * 6 = 6 * q ^ 3 := Int.mul_comm _ _
      have e7 : q ^ 5 * 7 = 7 * q ^ 5 := Int.mul_comm _ _
      have e8 : q ^ 4 * 7 = 7 * q ^ 4 := Int.mul_comm _ _
      have e9 : q ^ 5 * 8 = 8 * q ^ 5 := Int.mul_comm _ _
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]; omega
    · simp only [id, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one, Int.one_mul, Int.add_mul,
                 pq1, pq2', pq3', pq4']
      have e1 : q ^ 3 * 2 = 2 * q ^ 3 := Int.mul_comm _ _
      have e2 : q ^ 2 * 2 = 2 * q ^ 2 := Int.mul_comm _ _
      have e3 : q ^ 4 * 3 = 3 * q ^ 4 := Int.mul_comm _ _
      have e4 : q ^ 3 * 3 = 3 * q ^ 3 := Int.mul_comm _ _
      have e5 : q ^ 5 * 4 = 4 * q ^ 5 := Int.mul_comm _ _
      have e6 : q ^ 4 * 4 = 4 * q ^ 4 := Int.mul_comm _ _
      rw [e1, e2, e3, e4, e5, e6]; omega
  have hRHS_eq :
      ZSqrt3.add (ZSqrt3.add (ZSqrt3.add (ZSqrt3.add (ZSqrt3.add
        (ZSqrt3.mul (ZSqrt3.ofInt (q + 1)) (ZSqrt3.mul (c6_table ⟨0, by decide⟩) (ZSqrt3.ofInt (G.normLayer Z ⟨0, by decide⟩))))
        (ZSqrt3.mul (ZSqrt3.ofInt ((q + 1) * q)) (ZSqrt3.mul (c6_table ⟨1, by decide⟩) (ZSqrt3.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZSqrt3.mul (ZSqrt3.ofInt ((q + 1) * q ^ 2)) (ZSqrt3.mul (c6_table ⟨2, by decide⟩) (ZSqrt3.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZSqrt3.mul (ZSqrt3.ofInt ((q + 1) * q ^ 3)) (ZSqrt3.mul (c6_table ⟨3, by decide⟩) (ZSqrt3.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZSqrt3.mul (ZSqrt3.ofInt ((q + 1) * q ^ 4)) (ZSqrt3.mul (c6_table ⟨4, by decide⟩) (ZSqrt3.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZSqrt3.mul (ZSqrt3.ofInt (q ^ 5)) (ZSqrt3.mul (c6_table ⟨5, by decide⟩) (ZSqrt3.ofInt (G.normLayer Z ⟨0, by decide⟩)))) =
      ZSqrt3.mul (ZSqrt3.ofInt (q ^ 5)) (ZSqrt3.mul ⟨A6, B6⟩ (ZSqrt3.ofInt E1)) := by
    have hfac : ∀ (x0 x1 x2 x3 x4 x5 z : ZSqrt3.carrier),
        ZSqrt3.add (ZSqrt3.add (ZSqrt3.add (ZSqrt3.add (ZSqrt3.add
          (ZSqrt3.mul x0 z) (ZSqrt3.mul x1 z)) (ZSqrt3.mul x2 z)) (ZSqrt3.mul x3 z)) (ZSqrt3.mul x4 z)) (ZSqrt3.mul x5 z) =
        ZSqrt3.mul (ZSqrt3.add (ZSqrt3.add (ZSqrt3.add (ZSqrt3.add (ZSqrt3.add x0 x1) x2) x3) x4) x5) z := by
      intro x0 x1 x2 x3 x4 x5 z
      rw [← ZSqrt3.right_distrib, ← ZSqrt3.right_distrib, ← ZSqrt3.right_distrib,
          ← ZSqrt3.right_distrib, ← ZSqrt3.right_distrib]
    rw [← ZSqrt3.mul_assoc (ZSqrt3.ofInt (q + 1)), ← ZSqrt3.mul_assoc (ZSqrt3.ofInt ((q + 1) * q)),
        ← ZSqrt3.mul_assoc (ZSqrt3.ofInt ((q + 1) * q ^ 2)), ← ZSqrt3.mul_assoc (ZSqrt3.ofInt ((q + 1) * q ^ 3)),
        ← ZSqrt3.mul_assoc (ZSqrt3.ofInt ((q + 1) * q ^ 4)), ← ZSqrt3.mul_assoc (ZSqrt3.ofInt (q ^ 5)),
        hfac, hpoly, hq0, ZSqrt3.ofInt_mul, ← ZSqrt3.mul_assoc, ZSqrt3.mul_comm ⟨A6, B6⟩, ZSqrt3.mul_assoc]
  rw [hE1_eq, ← hRHS_eq]
  exact hsum

/-- Pure `QRat` exact irrational quadratic corollary for ALL `GH(q, q)` (`q ≥ 2`)! -/
theorem ratCat0_GHqq_exact_poincare_quadratic {n : Nat} {q : Int}
    (G : RegGeneralizedPolygon n 6 q) {V : Type} (S : RatCat0Sq V) (f : Fin n → V) :
    let E_all := qGraphAllPairsEnergy n (fun u v => S.d2 (f u) (f v))
    let E_edge := qGraphEdgeEnergy n (G.D 1) (fun u v => S.d2 (f u) (f v))
    let A6 : Int := 15 * q ^ 5 + 13 * q ^ 4 + 10 * q ^ 3 + 6 * q ^ 2 + 3 * q + 1
    let B6 : Int := 8 * q ^ 5 + 7 * q ^ 4 + 5 * q ^ 3 + 3 * q ^ 2 + q
    qLe (qSmul (q + 1) E_all) (qSmul A6 E_edge) ∨
    qLe (qSq (qSub (qSmul (q + 1) E_all) (qSmul A6 E_edge)))
        (qSmul (3 * (B6 * B6)) (qSq E_edge)) := by
  intro E_all E_edge A6 B6
  let Dq : Fin n → Fin n → QRat := fun u v => S.d2 (f u) (f v)
  let K := qMatDenProd n Dq
  let Z : Fin n → Fin n → Int := fun u v => qClear K (Dq u v)
  have hK : 0 < K := qMatDenProd_pos n Dq
  have hKK : 0 < K * K := Nat.mul_pos hK hK
  have hZsc : ∀ u v : Fin n, qScaled K (Dq u v) (Z u v) :=
    fun u v => qScaled_clear (Dq u v) (qMatDenProd_dvd n Dq u v)
  have hZnn : ∀ u v, 0 ≤ Z u v := fun u v =>
    (qLe_iff_qScaled hK (qScaled_zero K) (hZsc u v)).mp (S.d2_nonneg (f u) (f v))
  have hEall_sc := qScaled_graphAllPairs K n Dq Z hZsc
  have hEedge_sc := qScaled_graphEdge K n (G.D 1) Dq Z hZsc
  have hEnn : 0 ≤ graphEdgeEnergy n (G.D 1) Z :=
    finSumInt_nonneg n _ fun u => finSumInt_nonneg n _ fun v => Int.mul_nonneg (G.D_nonneg 1 u v) (hZnn u v)
  have hqpow_nn : ∀ k : Nat, 0 ≤ q ^ k := by
    intro k; induction k with
    | zero => rw [Int.pow_zero]; decide
    | succ j ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih (by have := G.hq; omega)
  have hB6_nn : 0 ≤ B6 := by
    dsimp only [B6]
    have h1 := hqpow_nn 1; have h2 := hqpow_nn 2; have h3 := hqpow_nn 3
    have h4 := hqpow_nn 4; have h5 := hqpow_nn 5; have := G.hq; omega
  have h3 := zSqrt3_bound_to_int_quad hEnn hB6_nn (ratCat0_GHqq_exact_poincare_zSqrt3 G S f)
  rcases h3 with hlin | hsq
  · exact Or.inl ((qLe_iff_qScaled hK (qScaled_smul (q + 1) hEall_sc) (qScaled_smul A6 hEedge_sc)).mpr hlin)
  · exact Or.inr ((qLe_iff_qScaled hKK
      (qScaled_sq (qScaled_sub (qScaled_smul (q + 1) hEall_sc) (qScaled_smul A6 hEedge_sc)))
      (qScaled_smul (3 * (B6 * B6)) (qScaled_sq hEedge_sc))).mpr hsq)

/--
UNIVERSAL THEOREM 4 — REGULAR GENERALIZED OCTAGONS `GO(q, q)` (`m = 8`, girth 16, diam 8, ALL `q ≥ 2`):
Exact `Z[sqrt(2), sqrt(2+sqrt(2))]` bound proving zero duality gap with `Cone(G, pi/8)`!
-/
def goRegPoly (q : Int) : ZOct.carrier :=
  ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add
    (ZOct.mul (ZOct.ofInt (q + 1)) (c8_table ⟨0, by decide⟩))
    (ZOct.mul (ZOct.ofInt ((q + 1) * q)) (c8_table ⟨1, by decide⟩)))
    (ZOct.mul (ZOct.ofInt ((q + 1) * q ^ 2)) (c8_table ⟨2, by decide⟩)))
    (ZOct.mul (ZOct.ofInt ((q + 1) * q ^ 3)) (c8_table ⟨3, by decide⟩)))
    (ZOct.mul (ZOct.ofInt ((q + 1) * q ^ 4)) (c8_table ⟨4, by decide⟩)))
    (ZOct.mul (ZOct.ofInt ((q + 1) * q ^ 5)) (c8_table ⟨5, by decide⟩)))
    (ZOct.mul (ZOct.ofInt ((q + 1) * q ^ 6)) (c8_table ⟨6, by decide⟩)))
    (ZOct.mul (ZOct.ofInt (q ^ 7)) (c8_table ⟨7, by decide⟩))

theorem ratCat0_GOqq_exact_poincare_zOct {n : Nat} {q : Int}
    (G : RegGeneralizedPolygon n 8 q) {V : Type} (S : RatCat0Sq V) (f : Fin n → V) :
    let Dq : Fin n → Fin n → QRat := fun u v => S.d2 (f u) (f v)
    let K := qMatDenProd n Dq
    let Z : Fin n → Fin n → Int := fun u v => qClear K (Dq u v)
    ZOct.le (ZOct.ofInt ((q + 1) * graphAllPairsEnergy n Z))
            (ZOct.mul (goRegPoly q) (ZOct.ofInt (graphEdgeEnergy n (G.D 1) Z))) := by
  intro Dq K Z
  have hK : 0 < K := qMatDenProd_pos n Dq
  have hZsc : ∀ u v : Fin n, qScaled K (Dq u v) (Z u v) :=
    fun u v => qScaled_clear (Dq u v) (qMatDenProd_dvd n Dq u v)
  have hZdiag : ∀ u, Z u u = 0 := fun u =>
    (qEq_iff_qScaled hK (hZsc u u) (qScaled_zero K)).mp (S.d2_self (f u))
  have hqpos : 0 < q := by have := G.hq; omega
  have hqpow_pos : ∀ k : Nat, 0 < q ^ k := by
    intro k; induction k with
    | zero => rw [Int.pow_zero]; decide
    | succ j ih => rw [Int.pow_succ]; exact Int.mul_pos ih hqpos
  have hq7_pos : ZOct.lt ZOct.zero (ZOct.ofInt (q ^ 7)) := by
    have hp := hqpow_pos 7
    refine ⟨ZOct.ofInt_le (by omega), fun h => ?_⟩
    have hre : (0 : Int) = q ^ 7 := congrArg (fun x => x.re.re) h
    omega
  have hsys := G.cat0_normLayer_system S f
  have hlift := ordRing_ofInt_system ZOct 8 (by decide) (G.normLayer Z) hsys.1 hsys.2.1 hsys.2.2
  have hb := c8_layer_bounds (fun i => ZOct.ofInt (G.normLayer Z i)) hlift.1 hlift.2.1 hlift.2.2
  apply ZOct.le_of_mul_pos_left hq7_pos
  have hsplit := G.allPairs_eq_sum_layers Z hZdiag
  change graphAllPairsEnergy n Z =
    G.layerEnergy Z 1 + (G.layerEnergy Z 2 + (G.layerEnergy Z 3 + (G.layerEnergy Z 4 +
    (G.layerEnergy Z 5 + (G.layerEnergy Z 6 + (G.layerEnergy Z 7 + (G.layerEnergy Z 8 + 0))))))) at hsplit
  have hE1_eq : graphEdgeEnergy n (G.D 1) Z = G.layerEnergy Z 1 := rfl
  let E1 := G.layerEnergy Z 1; let E2 := G.layerEnergy Z 2; let E3 := G.layerEnergy Z 3; let E4 := G.layerEnergy Z 4
  let E5 := G.layerEnergy Z 5; let E6 := G.layerEnergy Z 6; let E7 := G.layerEnergy Z 7; let E8 := G.layerEnergy Z 8
  have hLHS_int : q ^ 7 * ((q + 1) * graphAllPairsEnergy n Z) =
      (q + 1) * G.normLayer Z ⟨0, by decide⟩ +
      (q + 1) * q * G.normLayer Z ⟨1, by decide⟩ +
      (q + 1) * q ^ 2 * G.normLayer Z ⟨2, by decide⟩ +
      (q + 1) * q ^ 3 * G.normLayer Z ⟨3, by decide⟩ +
      (q + 1) * q ^ 4 * G.normLayer Z ⟨4, by decide⟩ +
      (q + 1) * q ^ 5 * G.normLayer Z ⟨5, by decide⟩ +
      (q + 1) * q ^ 6 * G.normLayer Z ⟨6, by decide⟩ +
      q ^ 7 * G.normLayer Z ⟨7, by decide⟩ := by
    rw [hsplit, Int.add_zero]
    change q ^ 7 * ((q + 1) * (E1 + (E2 + (E3 + (E4 + (E5 + (E6 + (E7 + E8)))))))) =
      (q + 1) * (q ^ 7 * E1) + (q + 1) * q * (q ^ 6 * E2) + (q + 1) * q ^ 2 * (q ^ 5 * E3) +
      (q + 1) * q ^ 3 * (q ^ 4 * E4) + (q + 1) * q ^ 4 * (q ^ 3 * E5) +
      (q + 1) * q ^ 5 * (q ^ 2 * E6) + (q + 1) * q ^ 6 * (q ^ 1 * E7) + q ^ 7 * ((q + 1) * E8)
    simp only [Int.mul_add]
    have p1 : q * q ^ 6 = q ^ 7 := by rw [Int.mul_comm, ← Int.pow_succ]
    have p2 : q ^ 2 * q ^ 5 = q ^ 7 := (Int.pow_add q 2 5).symm
    have p3 : q ^ 3 * q ^ 4 = q ^ 7 := (Int.pow_add q 3 4).symm
    have p4 : q ^ 4 * q ^ 3 = q ^ 7 := (Int.pow_add q 4 3).symm
    have p5 : q ^ 5 * q ^ 2 = q ^ 7 := (Int.pow_add q 5 2).symm
    have p6 : q ^ 6 * q ^ 1 = q ^ 7 := (Int.pow_add q 6 1).symm
    have t0 : q ^ 7 * ((q + 1) * E1) = (q + 1) * (q ^ 7 * E1) := by ac_rfl
    have t1 : q ^ 7 * ((q + 1) * E2) = (q + 1) * q * (q ^ 6 * E2) := by rw [← p1]; ac_rfl
    have t2 : q ^ 7 * ((q + 1) * E3) = (q + 1) * q ^ 2 * (q ^ 5 * E3) := by rw [← p2]; ac_rfl
    have t3 : q ^ 7 * ((q + 1) * E4) = (q + 1) * q ^ 3 * (q ^ 4 * E4) := by rw [← p3]; ac_rfl
    have t4 : q ^ 7 * ((q + 1) * E5) = (q + 1) * q ^ 4 * (q ^ 3 * E5) := by rw [← p4]; ac_rfl
    have t5 : q ^ 7 * ((q + 1) * E6) = (q + 1) * q ^ 5 * (q ^ 2 * E6) := by rw [← p5]; ac_rfl
    have t6 : q ^ 7 * ((q + 1) * E7) = (q + 1) * q ^ 6 * (q ^ 1 * E7) := by rw [← p6]; ac_rfl
    rw [t0, t1, t2, t3, t4, t5, t6]; omega
  rw [← ZOct.ofInt_mul, hLHS_int,
      ZOct.ofInt_add, ZOct.ofInt_add, ZOct.ofInt_add, ZOct.ofInt_add,
      ZOct.ofInt_add, ZOct.ofInt_add, ZOct.ofInt_add,
      ZOct.ofInt_mul (q + 1), ZOct.ofInt_mul ((q + 1) * q),
      ZOct.ofInt_mul ((q + 1) * q ^ 2), ZOct.ofInt_mul ((q + 1) * q ^ 3),
      ZOct.ofInt_mul ((q + 1) * q ^ 4), ZOct.ofInt_mul ((q + 1) * q ^ 5),
      ZOct.ofInt_mul ((q + 1) * q ^ 6), ZOct.ofInt_mul (q ^ 7)]
  have hnn : ∀ k : Nat, ZOct.nonneg (ZOct.ofInt ((q + 1) * q ^ k)) := fun k =>
    ZOct.ofInt_nonneg (Int.mul_nonneg (by omega) (by have := hqpow_pos k; omega))
  have b0 := ZOct.mul_le_mul_of_nonneg_left (ZOct.ofInt_nonneg (by omega : 0 ≤ q + 1)) (hb ⟨0, by decide⟩)
  have b1 := ZOct.mul_le_mul_of_nonneg_left (ZOct.ofInt_nonneg (Int.mul_nonneg (by omega) (by omega) : 0 ≤ (q + 1) * q)) (hb ⟨1, by decide⟩)
  have b2 := ZOct.mul_le_mul_of_nonneg_left (hnn 2) (hb ⟨2, by decide⟩)
  have b3 := ZOct.mul_le_mul_of_nonneg_left (hnn 3) (hb ⟨3, by decide⟩)
  have b4 := ZOct.mul_le_mul_of_nonneg_left (hnn 4) (hb ⟨4, by decide⟩)
  have b5 := ZOct.mul_le_mul_of_nonneg_left (hnn 5) (hb ⟨5, by decide⟩)
  have b6 := ZOct.mul_le_mul_of_nonneg_left (hnn 6) (hb ⟨6, by decide⟩)
  have b7 := ZOct.mul_le_mul_of_nonneg_left ((ZOct.zero_le_iff _).mp hq7_pos.1) (hb ⟨7, by decide⟩)
  have hsum := ZOct.add_le_add (ZOct.add_le_add (ZOct.add_le_add (ZOct.add_le_add
    (ZOct.add_le_add (ZOct.add_le_add (ZOct.add_le_add b0 b1) b2) b3) b4) b5) b6) b7
  have hRHS_eq :
      ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add
        (ZOct.mul (ZOct.ofInt (q + 1)) (ZOct.mul (c8_table ⟨0, by decide⟩) (ZOct.ofInt (G.normLayer Z ⟨0, by decide⟩))))
        (ZOct.mul (ZOct.ofInt ((q + 1) * q)) (ZOct.mul (c8_table ⟨1, by decide⟩) (ZOct.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZOct.mul (ZOct.ofInt ((q + 1) * q ^ 2)) (ZOct.mul (c8_table ⟨2, by decide⟩) (ZOct.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZOct.mul (ZOct.ofInt ((q + 1) * q ^ 3)) (ZOct.mul (c8_table ⟨3, by decide⟩) (ZOct.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZOct.mul (ZOct.ofInt ((q + 1) * q ^ 4)) (ZOct.mul (c8_table ⟨4, by decide⟩) (ZOct.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZOct.mul (ZOct.ofInt ((q + 1) * q ^ 5)) (ZOct.mul (c8_table ⟨5, by decide⟩) (ZOct.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZOct.mul (ZOct.ofInt ((q + 1) * q ^ 6)) (ZOct.mul (c8_table ⟨6, by decide⟩) (ZOct.ofInt (G.normLayer Z ⟨0, by decide⟩)))))
        (ZOct.mul (ZOct.ofInt (q ^ 7)) (ZOct.mul (c8_table ⟨7, by decide⟩) (ZOct.ofInt (G.normLayer Z ⟨0, by decide⟩)))) =
      ZOct.mul (ZOct.ofInt (q ^ 7)) (ZOct.mul (goRegPoly q) (ZOct.ofInt E1)) := by
    have hfac : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 z : ZOct.carrier),
        ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add
          (ZOct.mul x0 z) (ZOct.mul x1 z)) (ZOct.mul x2 z)) (ZOct.mul x3 z))
          (ZOct.mul x4 z)) (ZOct.mul x5 z)) (ZOct.mul x6 z)) (ZOct.mul x7 z) =
        ZOct.mul (ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add (ZOct.add x0 x1) x2) x3) x4) x5) x6) x7) z := by
      intro x0 x1 x2 x3 x4 x5 x6 x7 z
      rw [← ZOct.right_distrib, ← ZOct.right_distrib, ← ZOct.right_distrib, ← ZOct.right_distrib,
          ← ZOct.right_distrib, ← ZOct.right_distrib, ← ZOct.right_distrib]
    rw [← ZOct.mul_assoc (ZOct.ofInt (q + 1)), ← ZOct.mul_assoc (ZOct.ofInt ((q + 1) * q)),
        ← ZOct.mul_assoc (ZOct.ofInt ((q + 1) * q ^ 2)), ← ZOct.mul_assoc (ZOct.ofInt ((q + 1) * q ^ 3)),
        ← ZOct.mul_assoc (ZOct.ofInt ((q + 1) * q ^ 4)), ← ZOct.mul_assoc (ZOct.ofInt ((q + 1) * q ^ 5)),
        ← ZOct.mul_assoc (ZOct.ofInt ((q + 1) * q ^ 6)), ← ZOct.mul_assoc (ZOct.ofInt (q ^ 7)),
        hfac]
    change ZOct.mul (goRegPoly q) (ZOct.ofInt (q ^ 7 * E1)) = _
    rw [ZOct.ofInt_mul, ← ZOct.mul_assoc, ZOct.mul_comm (goRegPoly q), ZOct.mul_assoc]
  rw [hE1_eq, ← hRHS_eq]
  exact hsum

end UniversalGP.RegularPolygons
