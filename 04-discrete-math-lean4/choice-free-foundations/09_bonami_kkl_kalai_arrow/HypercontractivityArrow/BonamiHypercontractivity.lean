-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import HypercontractivityArrow.DyadicFourier

/-!
# Theorems 2 & 3: Bonami's Sharp (2, 4)-Hypercontractivity,
# Degree-d Bonami Lemma, Paley-Zygmund Anticoncentration,
# and Hypercube Small-Set Expansion for All `n, d : Nat`

100% choice-free, `Init`-only Lean 4 formalization over exact rationals (`Q`),
with zero real numbers and zero square roots.
-/

namespace HypercontractivityArrow

open DyadicTree

private theorem E_pow4_add_sub_half {n : Nat} (u v : DyadicTree n) :
    (E (pow4 (add u v)) + E (pow4 (sub u v))) / 2 =
      E (pow4 u) + 6 * E (mul (sq u) (sq v)) + E (pow4 v) := by
  have htree :
      half (add (pow4 (add u v)) (pow4 (sub u v))) =
      add (add (pow4 u) (smul 6 (mul (sq u) (sq v)))) (pow4 v) := by
    apply ext_evalPt
    intro x
    have hhalf : ∀ {k : Nat} (t : DyadicTree k) (p : CubePt k),
        evalPt (half t) p = evalPt t p / 2 := by
      intro k t p
      induction k with
      | zero => cases t; cases p; simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
      | succ k ih =>
        cases t; cases p with
        | cons b r => cases b <;> simp [half, smul, evalPt] <;> exact ih _ _
    have hsmul : ∀ {k : Nat} (c : Q) (t : DyadicTree k) (p : CubePt k),
        evalPt (smul c t) p = c * evalPt t p := by
      intro k c t p
      induction k with
      | zero => cases t; cases p; rfl
      | succ k ih =>
        cases t; cases p with
        | cons b r => cases b <;> simp [smul, evalPt] <;> exact ih _ _
    simp only [hhalf, evalPt_add, evalPt_sub, pow4, sq, evalPt_mul, hsmul]
    exact rat_fourth_moment_pair (evalPt u x) (evalPt v x)
  have hE := congrArg E htree
  rw [E_half, E_add, E_add, E_add, E_smul] at hE
  exact hE

private theorem pow4_smul (c : Q) {n : Nat} (f : DyadicTree n) :
    pow4 (smul c f) = smul ((c * c) * (c * c)) (pow4 f) := by
  rw [pow4, sq_smul, sq_smul]; rfl

private theorem E_sq_mul_sq_le {n : Nat} {u v : DyadicTree n} {A B : Q}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : E (pow4 u) ≤ A * A) (hv : E (pow4 v) ≤ B * B) :
    E (mul (sq u) (sq v)) ≤ A * B := by
  have hnn : 0 ≤ E (mul (sq u) (sq v)) := by
    have hpt : AllNonneg (mul (sq u) (sq v)) := by
      have aux : ∀ {m : Nat} (a b : DyadicTree m),
          AllNonneg a → AllNonneg b → AllNonneg (mul a b) := by
        intro m a b ha hb
        induction m with
        | zero => cases a; cases b; exact Q.mul_nonneg ha hb
        | succ m ih =>
          cases a; cases b
          exact ⟨ih _ _ ha.1 hb.1, ih _ _ ha.2 hb.2⟩
      exact aux (sq u) (sq v) (sq_allNonneg u) (sq_allNonneg v)
    exact E_nonneg hpt
  have hcs : E (mul (sq u) (sq v)) * E (mul (sq u) (sq v)) ≤ E (pow4 u) * E (pow4 v) :=
    cauchy_schwarz (sq u) (sq v)
  have hprod : E (pow4 u) * E (pow4 v) ≤ (A * A) * (B * B) :=
    rat_mul_le_mul hu hv (E_pow4_nonneg v) (Q.mul_nonneg hA hA)
  have hrew : (A * A) * (B * B) = (A * B) * (A * B) := by ac_rfl
  rw [hrew] at hprod
  exact rat_le_of_sq_le_sq hnn (Q.mul_nonneg hA hB) (Q.le_trans hcs hprod)

/-- **Theorem 2a (Bonami's (2, 4)-Hypercontractivity for all `n : Nat` and all rational `ρ` with `3 ρ^2 ≤ 1`)**:
    `E[(T_ρ f)^4] ≤ (E[f^2])^2`. -/
theorem bonami_2_4_hypercontractivity_all_n {ρ : Q} (hρ : 3 * (ρ * ρ) ≤ 1) :
    {n : Nat} → (f : DyadicTree n) →
    E (pow4 (noiseOp ρ f)) ≤ E (sq f) * E (sq f)
  | 0, .leaf v => by
      simp only [noiseOp, pow4, sq, mul, E]
      exact Q.le_refl
  | _ + 1, .branch hi lo => by
      let g := half (add hi lo)
      let h := half (sub hi lo)
      let U := noiseOp ρ g
      let V := noiseOp ρ h
      have hLHS : E (pow4 (noiseOp ρ (.branch hi lo))) =
          E (pow4 U) + 6 * ((ρ * ρ) * E (mul (sq U) (sq V))) +
            ((ρ * ρ) * (ρ * ρ)) * E (pow4 V) := by
        change (E (pow4 (add U (smul ρ V))) + E (pow4 (sub U (smul ρ V)))) / 2 = _
        rw [E_pow4_add_sub_half U (smul ρ V), sq_smul, smul_mul_right, E_smul,
            pow4_smul, E_smul]
      have hE2 : E (sq (.branch hi lo)) = E (sq g) + E (sq h) := by
        have hhi : hi = add g h := (add_half_sub_half hi lo).symm
        have hlo : lo = sub g h := (sub_half_sub_half hi lo).symm
        change (E (sq hi) + E (sq lo)) / 2 = E (sq g) + E (sq h)
        have h0 := E_sq_add_sub_half g h
        rwa [← hhi, ← hlo] at h0
      have ihG : E (pow4 U) ≤ E (sq g) * E (sq g) := bonami_2_4_hypercontractivity_all_n hρ g
      have ihH : E (pow4 V) ≤ E (sq h) * E (sq h) := bonami_2_4_hypercontractivity_all_n hρ h
      have hUV : E (mul (sq U) (sq V)) ≤ E (sq g) * E (sq h) :=
        E_sq_mul_sq_le (E_sq_nonneg g) (E_sq_nonneg h) ihG ihH
      have hρ2_nn : 0 ≤ ρ * ρ := rat_sq_nonneg ρ
      have h6ρ2 : 6 * (ρ * ρ) ≤ 2 := by
        have hmul := rat_mul_le_mul_of_nonneg_left hρ (show (0 : Q) ≤ 2 by rat_decide)
        have h23 : (2 : Q) * 3 = 6 := by rat_decide
        rw [← Q.mul_assoc, h23, Q.mul_one] at hmul
        exact hmul
      have hρ2_le1 : ρ * ρ ≤ 1 := by
        have h1 : (1 : Q) * (ρ * ρ) ≤ 3 * (ρ * ρ) :=
          rat_mul_le_mul_of_nonneg_right (by rat_decide) hρ2_nn
        rw [Q.one_mul] at h1
        exact Q.le_trans h1 hρ
      have hρ4_le1 : (ρ * ρ) * (ρ * ρ) ≤ 1 := by
        have := rat_mul_le_mul hρ2_le1 hρ2_le1 hρ2_nn (by rat_decide)
        rwa [Q.mul_one] at this
      have hmid : 6 * ((ρ * ρ) * E (mul (sq U) (sq V))) ≤ 2 * (E (sq g) * E (sq h)) := by
        rw [← Q.mul_assoc]
        have hnn_uv : 0 ≤ E (mul (sq U) (sq V)) := by
          have hpt : AllNonneg (mul (sq U) (sq V)) := by
            have aux : ∀ {m : Nat} (a b : DyadicTree m),
                AllNonneg a → AllNonneg b → AllNonneg (mul a b) := by
              intro m a b ha hb
              induction m with
              | zero => cases a; cases b; exact Q.mul_nonneg ha hb
              | succ m ih => cases a; cases b; exact ⟨ih _ _ ha.1 hb.1, ih _ _ ha.2 hb.2⟩
            exact aux (sq U) (sq V) (sq_allNonneg U) (sq_allNonneg V)
          exact E_nonneg hpt
        exact rat_mul_le_mul h6ρ2 hUV hnn_uv (by rat_decide)
      have htail : ((ρ * ρ) * (ρ * ρ)) * E (pow4 V) ≤ E (sq h) * E (sq h) := by
        have h1 : ((ρ * ρ) * (ρ * ρ)) * E (pow4 V) ≤ 1 * E (pow4 V) :=
          rat_mul_le_mul_of_nonneg_right hρ4_le1 (E_pow4_nonneg V)
        rw [Q.one_mul] at h1
        exact Q.le_trans h1 ihH
      rw [hLHS, hE2]
      have hsum :
          E (pow4 U) + 6 * ((ρ * ρ) * E (mul (sq U) (sq V))) +
            ((ρ * ρ) * (ρ * ρ)) * E (pow4 V)
          ≤ E (sq g) * E (sq g) + 2 * (E (sq g) * E (sq h)) + E (sq h) * E (sq h) :=
        rat_add_le_add (rat_add_le_add ihG hmid) htail
      have hsq_exp :
          E (sq g) * E (sq g) + 2 * (E (sq g) * E (sq h)) + E (sq h) * E (sq h)
          = (E (sq g) + E (sq h)) * (E (sq g) + E (sq h)) := by
        have h11 : (1 : Q) + 1 = 2 := by rat_decide
        rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.mul_comm (E (sq h)) (E (sq g)),
            ← h11, Q.add_mul, Q.one_mul]
        ac_rfl
      rwa [hsq_exp] at hsum

/-- **Theorem 2b (Exact Sharp Squared-Parameter Bonami Hypercontractivity for all `n : Nat`)**:
    For every `r : Q` with `0 ≤ r` and `3 * r ≤ 1` (in particular the exact sharp
    endpoint `r = 1/3`, corresponding to `ρ = 1/√3` with zero square roots!),
    `E[(T_r f)^4] ≤ (Stab_r(f))^2`. -/
theorem bonami_sharp_squared_hypercontractivity_all_n {r : Q}
    (hr0 : 0 ≤ r) (hr3 : 3 * r ≤ 1) :
    {n : Nat} → (f : DyadicTree n) →
    E (pow4 (noiseOp r f)) ≤ stab r f * stab r f
  | 0, .leaf v => by
      simp only [noiseOp, pow4, sq, mul, stab, E]
      exact Q.le_refl
  | _ + 1, .branch hi lo => by
      let g := half (add hi lo)
      let h := half (sub hi lo)
      let U := noiseOp r g
      let V := noiseOp r h
      have hLHS : E (pow4 (noiseOp r (.branch hi lo))) =
          E (pow4 U) + 6 * ((r * r) * E (mul (sq U) (sq V))) +
            ((r * r) * (r * r)) * E (pow4 V) := by
        change (E (pow4 (add U (smul r V))) + E (pow4 (sub U (smul r V)))) / 2 = _
        rw [E_pow4_add_sub_half U (smul r V), sq_smul, smul_mul_right, E_smul,
            pow4_smul, E_smul]
      have hStab : stab r (.branch hi lo) = stab r g + r * stab r h := stab_branch r hi lo
      have ihG : E (pow4 U) ≤ stab r g * stab r g :=
        bonami_sharp_squared_hypercontractivity_all_n hr0 hr3 g
      have ihH : E (pow4 V) ≤ stab r h * stab r h :=
        bonami_sharp_squared_hypercontractivity_all_n hr0 hr3 h
      have hSg : 0 ≤ stab r g := stab_nonneg_of_nonneg hr0 g
      have hSh : 0 ≤ stab r h := stab_nonneg_of_nonneg hr0 h
      have hUV : E (mul (sq U) (sq V)) ≤ stab r g * stab r h :=
        E_sq_mul_sq_le hSg hSh ihG ihH
      have hr2_nn : 0 ≤ r * r := Q.mul_nonneg hr0 hr0
      have h6r2 : 6 * (r * r) ≤ 2 * r := by
        have h1 : (2 * r) * (3 * r) ≤ (2 * r) * 1 :=
          rat_mul_le_mul_of_nonneg_left hr3 (Q.mul_nonneg (by rat_decide) hr0)
        rw [Q.mul_one] at h1
        have h23 : (2 * r) * (3 * r) = 6 * (r * r) := by
          have hc : (2 : Q) * 3 = 6 := by rat_decide
          have hrw : (2 * r) * (3 * r) = (2 * 3) * (r * r) := by ac_rfl
          rw [hrw, hc]
        rwa [h23] at h1
      have hr_le1 : r ≤ 1 := by
        have h1 : (1 : Q) * r ≤ 3 * r := rat_mul_le_mul_of_nonneg_right (by rat_decide) hr0
        rw [Q.one_mul] at h1
        exact Q.le_trans h1 hr3
      have hr2_le1 : r * r ≤ 1 := by
        have := rat_mul_le_mul hr_le1 hr_le1 hr0 (by rat_decide)
        rwa [Q.mul_one] at this
      have hr4_ler2 : (r * r) * (r * r) ≤ r * r := by
        have := rat_mul_le_mul_of_nonneg_right hr2_le1 hr2_nn
        rwa [Q.one_mul] at this
      have hmid : 6 * ((r * r) * E (mul (sq U) (sq V))) ≤ (2 * r) * (stab r g * stab r h) := by
        rw [← Q.mul_assoc]
        have hnn_uv : 0 ≤ E (mul (sq U) (sq V)) := by
          have hpt : AllNonneg (mul (sq U) (sq V)) := by
            have aux : ∀ {m : Nat} (a b : DyadicTree m),
                AllNonneg a → AllNonneg b → AllNonneg (mul a b) := by
              intro m a b ha hb
              induction m with
              | zero => cases a; cases b; exact Q.mul_nonneg ha hb
              | succ m ih => cases a; cases b; exact ⟨ih _ _ ha.1 hb.1, ih _ _ ha.2 hb.2⟩
            exact aux (sq U) (sq V) (sq_allNonneg U) (sq_allNonneg V)
          exact E_nonneg hpt
        exact rat_mul_le_mul h6r2 hUV hnn_uv (Q.mul_nonneg (by rat_decide) hr0)
      have htail : ((r * r) * (r * r)) * E (pow4 V) ≤ (r * stab r h) * (r * stab r h) := by
        have h1 : ((r * r) * (r * r)) * E (pow4 V) ≤ (r * r) * (stab r h * stab r h) :=
          rat_mul_le_mul hr4_ler2 ihH (E_pow4_nonneg V) hr2_nn
        have hrew : (r * r) * (stab r h * stab r h) = (r * stab r h) * (r * stab r h) := by ac_rfl
        rwa [hrew] at h1
      rw [hLHS, hStab]
      have hsum :
          E (pow4 U) + 6 * ((r * r) * E (mul (sq U) (sq V))) +
            ((r * r) * (r * r)) * E (pow4 V)
          ≤ stab r g * stab r g + (2 * r) * (stab r g * stab r h) +
            (r * stab r h) * (r * stab r h) :=
        rat_add_le_add (rat_add_le_add ihG hmid) htail
      have hsq_exp :
          stab r g * stab r g + (2 * r) * (stab r g * stab r h) +
            (r * stab r h) * (r * stab r h)
          = (stab r g + r * stab r h) * (stab r g + r * stab r h) := by
        let A := stab r g
        let B := r * stab r h
        have hmid_eq : (2 * r) * (stab r g * stab r h) = 2 * (A * B) := by
          change (2 * r) * (stab r g * stab r h) = 2 * (stab r g * (r * stab r h))
          ac_rfl
        change A * A + (2 * r) * (stab r g * stab r h) + B * B = (A + B) * (A + B)
        rw [hmid_eq]
        have h11 : (1 : Q) + 1 = 2 := by rat_decide
        rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.mul_comm B A,
            ← h11, Q.add_mul, Q.one_mul]
        ac_rfl
      rwa [hsq_exp] at hsum

/-! ## Theorem 3: Degree-d Bonami Lemma, Paley-Zygmund Anticoncentration & Small-Set Expansion -/

/-- **Theorem 3a (Sharp Degree-`d` Bonami (2, 4)-Lemma for all `n, d : Nat`)**:
    For every `f : {-1, +1}^n → Q` with `deg(f) ≤ d`,
    `E[f^4] ≤ 9^d · (E[f^2])^2`. -/
theorem bonami_degree_d_l4_bound {n d : Nat} {f : DyadicTree n} (hdeg : DegLe d f) :
    E (pow4 f) ≤ (9 : Q) ^ d * (E (sq f) * E (sq f)) := by
  have hinv : noiseOp (1 / 3) (noiseOp 3 f) = f := by
    rw [noiseOp_comp]
    have h1 : (1 / 3 : Q) * 3 = 1 := by rat_decide
    rw [h1, noiseOp_one]
  have hbon : E (pow4 f) ≤ stab (1 / 3) (noiseOp 3 f) * stab (1 / 3) (noiseOp 3 f) := by
    have := bonami_sharp_squared_hypercontractivity_all_n
      (r := 1 / 3) (by rat_decide) (by rat_decide) (noiseOp 3 f)
    rwa [hinv] at this
  have hstab3 : stab (1 / 3) (noiseOp 3 f) = stab 3 f := by
    rw [stab, hinv, mul_comm, stab]
  rw [hstab3] at hbon
  have hdegSq : ∀ S : CubePt n, d < S.weight → evalSub (sq (fourier f)) S = 0 := by
    intro S hS
    rw [evalSub_sq, hdeg S hS, Q.mul_zero]
  have hbound : stab 3 f ≤ (3 : Q) ^ d * E (sq f) := by
    rw [stab_eq_fourier_sum, parseval_all_n]
    exact rhoWeightedSum_le_pow_mul_sumTree (by rat_decide) d (sq_allNonneg _) hdegSq
  have hnn : 0 ≤ stab 3 f := stab_nonneg_of_nonneg (by rat_decide) f
  have hrhs_nn : 0 ≤ (3 : Q) ^ d * E (sq f) :=
    Q.mul_nonneg (Q.pow_nonneg (by rat_decide)) (E_sq_nonneg f)
  have hsq : stab 3 f * stab 3 f ≤ ((3 : Q) ^ d * E (sq f)) * ((3 : Q) ^ d * E (sq f)) :=
    rat_mul_le_mul hbound hbound hnn hrhs_nn
  have hpow9 : ((3 : Q) ^ d * E (sq f)) * ((3 : Q) ^ d * E (sq f))
      = (9 : Q) ^ d * (E (sq f) * E (sq f)) := by
    have h39 : ∀ m : Nat, (3 : Q) ^ m * (3 : Q) ^ m = (9 : Q) ^ m := by
      intro m
      induction m with
      | zero => rat_decide
      | succ k ih =>
        rw [Q.pow_succ, Q.pow_succ]
        have h33 : (3 : Q) * 3 = 9 := by rat_decide
        have hrw : (3 : Q) ^ k * 3 * ((3 : Q) ^ k * 3) = ((3 : Q) ^ k * (3 : Q) ^ k) * (3 * 3) := by ac_rfl
        rw [hrw, ih, h33]
    have hrw2 : ((3 : Q) ^ d * E (sq f)) * ((3 : Q) ^ d * E (sq f)) =
        ((3 : Q) ^ d * (3 : Q) ^ d) * (E (sq f) * E (sq f)) := by ac_rfl
    rw [hrw2, h39 d]
  rw [hpow9] at hsq
  exact Q.le_trans hbon hsq

/-- Indicator of the support `{x | f(x) ≠ 0}`. -/
def supportInd : {n : Nat} → DyadicTree n → DyadicTree n
  | 0, .leaf v => .leaf (if v = 0 then 0 else 1)
  | _ + 1, .branch a b => .branch (supportInd a) (supportInd b)

/-- Support measure `P[f ≠ 0] = E[1_{f ≠ 0}]`. -/
def probNonzero {n : Nat} (f : DyadicTree n) : Q :=
  E (supportInd f)

/-- Indicator of `{x | f(x)^2 > t}`. -/
def aboveSqInd (t : Q) : {n : Nat} → DyadicTree n → DyadicTree n
  | 0, .leaf v => .leaf (if t < v * v then 1 else 0)
  | _ + 1, .branch a b => .branch (aboveSqInd t a) (aboveSqInd t b)

/-- Tail probability `P[f^2 > t] = E[1_{f^2 > t}]`. -/
def probSqGt (t : Q) {n : Nat} (f : DyadicTree n) : Q :=
  E (aboveSqInd t f)

private theorem sq_supportInd : {n : Nat} → (f : DyadicTree n) →
    sq (supportInd f) = supportInd f
  | 0, .leaf v => by
      simp only [supportInd, sq, mul, leaf.injEq]
      split <;> rat_decide
  | _ + 1, .branch a b => by
      change DyadicTree.branch (sq (supportInd a)) (sq (supportInd b)) =
        DyadicTree.branch (supportInd a) (supportInd b)
      rw [sq_supportInd a, sq_supportInd b]

private theorem mul_sq_supportInd : {n : Nat} → (f : DyadicTree n) →
    mul (sq f) (supportInd f) = sq f
  | 0, .leaf v => by
      simp only [supportInd, sq, mul, leaf.injEq]
      split
      · rename_i hv; rw [hv, Q.mul_zero, Q.mul_zero]
      · exact Q.mul_one _
  | _ + 1, .branch a b => by
      change DyadicTree.branch (mul (sq a) (supportInd a)) (mul (sq b) (supportInd b)) =
        DyadicTree.branch (sq a) (sq b)
      rw [mul_sq_supportInd a, mul_sq_supportInd b]

private theorem sq_aboveSqInd (t : Q) : {n : Nat} → (f : DyadicTree n) →
    sq (aboveSqInd t f) = aboveSqInd t f
  | 0, .leaf v => by
      simp only [aboveSqInd, sq, mul, leaf.injEq]
      split <;> rat_decide
  | _ + 1, .branch a b => by
      change DyadicTree.branch (sq (aboveSqInd t a)) (sq (aboveSqInd t b)) =
        DyadicTree.branch (aboveSqInd t a) (aboveSqInd t b)
      rw [sq_aboveSqInd t a, sq_aboveSqInd t b]

private theorem sq_le_threshold_add_above {t : Q} (ht : 0 ≤ t) : {n : Nat} → (f : DyadicTree n) →
    PtLe (sq f) (add (const n t) (mul (sq f) (aboveSqInd t f)))
  | 0, .leaf v => by
      simp only [sq, mul, add, const, aboveSqInd, PtLe]
      rcases Decidable.em (t < v * v) with h | h
      · simp only [h, ↓reduceIte, Q.mul_one]
        have h1 := (Q.add_le_add_right (c := v * v)).mpr ht
        rwa [Q.zero_add] at h1
      · simp only [h, ↓reduceIte, Q.mul_zero, Q.add_zero]
        exact Q.not_lt.mp h
  | _ + 1, .branch a b =>
      ⟨sq_le_threshold_add_above ht a, sq_le_threshold_add_above ht b⟩

/-- **Theorem 3b' (Parameterized Bonami-Paley-Zygmund Anticoncentration for all `n, d : Nat`)**:
    For every nonzero degree-`≤ d` function `f` and every `θ ∈ [0, 1]`,
    `P[f^2 > θ · E[f^2]] ≥ (1 - θ)^2 / 9^d`. -/
theorem bonami_paley_zygmund_threshold_all_n_d {n d : Nat} {f : DyadicTree n} {θ : Q}
    (hdeg : DegLe d f) (hnz : f ≠ zero n) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((1 - θ) * (1 - θ)) / (9 : Q) ^ d ≤ probSqGt (θ * E (sq f)) f := by
  let t := θ * E (sq f)
  change ((1 - θ) * (1 - θ)) / (9 : Q) ^ d ≤ probSqGt t f
  have ht_nn : 0 ≤ t := Q.mul_nonneg hθ0 (E_sq_nonneg f)
  have hE2_pos : 0 < E (sq f) := by
    apply Q.lt_of_le_of_ne (E_sq_nonneg f)
    intro h0
    exact hnz ((E_sq_eq_zero_iff f).mp h0.symm)
  have hpt := E_mono (sq_le_threshold_add_above ht_nn f)
  rw [E_add, E_const] at hpt
  have hsub : (1 - θ) * E (sq f) ≤ E (mul (sq f) (aboveSqInd t f)) := by
    have h1 : E (sq f) - t ≤ E (mul (sq f) (aboveSqInd t f)) := by
      have := (Q.add_le_add_right (c := -t)).mpr hpt
      rw [Q.add_comm t, Q.add_assoc, Q.add_neg_cancel, Q.add_zero,
          ← Q.sub_eq_add_neg] at this
      exact this
    have h2 : (1 - θ) * E (sq f) = E (sq f) - t := by
      change (1 - θ) * E (sq f) = E (sq f) - θ * E (sq f)
      rw [rat_sub_mul, Q.one_mul]
    rwa [h2]
  have h1mθ_nn : 0 ≤ 1 - θ := by
    have := (Q.add_le_add_right (c := -θ)).mpr hθ1
    rwa [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at this
  have hLHS_nn : 0 ≤ (1 - θ) * E (sq f) := Q.mul_nonneg h1mθ_nn (E_sq_nonneg f)
  have hRHS_nn : 0 ≤ E (mul (sq f) (aboveSqInd t f)) := Q.le_trans hLHS_nn hsub
  have hsq_le : ((1 - θ) * E (sq f)) * ((1 - θ) * E (sq f)) ≤
      E (mul (sq f) (aboveSqInd t f)) * E (mul (sq f) (aboveSqInd t f)) :=
    rat_mul_le_mul hsub hsub hLHS_nn hRHS_nn
  have hcs : E (mul (sq f) (aboveSqInd t f)) * E (mul (sq f) (aboveSqInd t f)) ≤
      E (pow4 f) * probSqGt t f := by
    have h := cauchy_schwarz (sq f) (aboveSqInd t f)
    rwa [sq_aboveSqInd] at h
  have hbon : E (pow4 f) ≤ (9 : Q) ^ d * (E (sq f) * E (sq f)) :=
    bonami_degree_d_l4_bound hdeg
  have hprob_nn : 0 ≤ probSqGt t f := by
    have aux : ∀ {m : Nat} (u : DyadicTree m), AllNonneg (aboveSqInd t u) := by
      intro m u
      induction m with
      | zero => cases u; simp only [aboveSqInd, AllNonneg]; split <;> rat_decide
      | succ m ih => cases u; exact ⟨ih _, ih _⟩
    exact E_nonneg (aux f)
  have hchain : ((1 - θ) * E (sq f)) * ((1 - θ) * E (sq f)) ≤
      ((9 : Q) ^ d * (E (sq f) * E (sq f))) * probSqGt t f :=
    Q.le_trans hsq_le (Q.le_trans hcs (rat_mul_le_mul_of_nonneg_right hbon hprob_nn))
  have hrewL : ((1 - θ) * E (sq f)) * ((1 - θ) * E (sq f)) =
      ((1 - θ) * (1 - θ)) * (E (sq f) * E (sq f)) := by ac_rfl
  rw [hrewL] at hchain
  have hE2sq_pos : 0 < E (sq f) * E (sq f) := Q.mul_pos hE2_pos hE2_pos
  have h9_pos : (0 : Q) < (9 : Q) ^ d := Q.pow_pos (by rat_decide)
  have hdenom_pos : 0 < (9 : Q) ^ d * (E (sq f) * E (sq f)) := Q.mul_pos h9_pos hE2sq_pos
  have hdiv := rat_div_le_div_of_pos hchain hdenom_pos
  have hR : (((9 : Q) ^ d * (E (sq f) * E (sq f))) * probSqGt t f) /
      ((9 : Q) ^ d * (E (sq f) * E (sq f))) = probSqGt t f := by
    rw [Q.mul_comm, Q.mul_div_cancel (Q.ne_of_gt hdenom_pos)]
  have hL : (((1 - θ) * (1 - θ)) * (E (sq f) * E (sq f))) /
      ((9 : Q) ^ d * (E (sq f) * E (sq f))) = ((1 - θ) * (1 - θ)) / (9 : Q) ^ d := by
    rw [Q.div_def, Q.div_def, rat_mul_inv]
    have hrearr : ((1 - θ) * (1 - θ)) * (E (sq f) * E (sq f)) *
        (((9 : Q) ^ d)⁻¹ * (E (sq f) * E (sq f))⁻¹) =
        ((1 - θ) * (1 - θ)) * ((E (sq f) * E (sq f)) * (E (sq f) * E (sq f))⁻¹) *
        ((9 : Q) ^ d)⁻¹ := by ac_rfl
    rw [hrearr, Q.mul_inv_cancel _ (Q.ne_of_gt hE2sq_pos), Q.mul_one]
  rwa [hL, hR] at hdiv

/-- **Theorem 3b (Bonami-Paley-Zygmund Anticoncentration for all `n, d : Nat`)**:
    Every nonzero Boolean polynomial `f : {-1, +1}^n → Q` of degree `≤ d`
    satisfies `P[f ≠ 0] ≥ 1 / 9^d`. -/
theorem bonami_paley_zygmund_all_n_d {n d : Nat} {f : DyadicTree n}
    (hdeg : DegLe d f) (hnz : f ≠ zero n) :
    (1 : Q) / (9 : Q) ^ d ≤ probNonzero f := by
  have hE2_pos : 0 < E (sq f) := by
    apply Q.lt_of_le_of_ne (E_sq_nonneg f)
    intro h0
    exact hnz ((E_sq_eq_zero_iff f).mp h0.symm)
  have hcs : E (sq f) * E (sq f) ≤ E (pow4 f) * probNonzero f := by
    have h1 := cauchy_schwarz (sq f) (supportInd f)
    rw [mul_sq_supportInd, sq_supportInd] at h1
    exact h1
  have hbon : E (pow4 f) ≤ (9 : Q) ^ d * (E (sq f) * E (sq f)) :=
    bonami_degree_d_l4_bound hdeg
  have hprob_nn : 0 ≤ probNonzero f := by
    have aux : ∀ {m : Nat} (t : DyadicTree m), AllNonneg (supportInd t) := by
      intro m t
      induction m with
      | zero => cases t; simp only [supportInd, AllNonneg]; split <;> rat_decide
      | succ m ih => cases t; exact ⟨ih _, ih _⟩
    exact E_nonneg (aux f)
  have hchain : E (sq f) * E (sq f) ≤ ((9 : Q) ^ d * (E (sq f) * E (sq f))) * probNonzero f :=
    Q.le_trans hcs (rat_mul_le_mul_of_nonneg_right hbon hprob_nn)
  have hE2sq_pos : 0 < E (sq f) * E (sq f) := Q.mul_pos hE2_pos hE2_pos
  have h9_pos : (0 : Q) < (9 : Q) ^ d := Q.pow_pos (by rat_decide)
  have hdenom_pos : 0 < (9 : Q) ^ d * (E (sq f) * E (sq f)) := Q.mul_pos h9_pos hE2sq_pos
  have hdiv := rat_div_le_div_of_pos hchain hdenom_pos
  have hR : (((9 : Q) ^ d * (E (sq f) * E (sq f))) * probNonzero f) /
      ((9 : Q) ^ d * (E (sq f) * E (sq f))) = probNonzero f := by
    rw [Q.mul_comm, Q.mul_div_cancel (Q.ne_of_gt hdenom_pos)]
  have hL : (E (sq f) * E (sq f)) / ((9 : Q) ^ d * (E (sq f) * E (sq f))) =
      (1 : Q) / (9 : Q) ^ d := by
    rw [Q.div_def, Q.div_def, Q.one_mul, rat_mul_inv]
    have hrearr : (E (sq f) * E (sq f)) * (((9 : Q) ^ d)⁻¹ * (E (sq f) * E (sq f))⁻¹) =
        ((E (sq f) * E (sq f)) * (E (sq f) * E (sq f))⁻¹) * ((9 : Q) ^ d)⁻¹ := by ac_rfl
    rw [hrearr, Q.mul_inv_cancel _ (Q.ne_of_gt hE2sq_pos), Q.one_mul]
  rwa [hL, hR] at hdiv

/-- Indicator predicate: every leaf of `f` takes values in `{0, 1}`. -/
def IsIndicator : {n : Nat} → DyadicTree n → Prop
  | 0, .leaf v => v = 0 ∨ v = 1
  | _ + 1, .branch a b => IsIndicator a ∧ IsIndicator b

theorem IsIndicator.sq_eq : {n : Nat} → {f : DyadicTree n} → IsIndicator f → sq f = f
  | 0, .leaf v, hv => by
      cases hv with
      | inl h0 => subst h0; simp only [sq, mul, leaf.injEq]; rat_decide
      | inr h1 => subst h1; simp only [sq, mul, leaf.injEq]; rat_decide
  | _ + 1, .branch a b, hab => by
      change DyadicTree.branch (sq a) (sq b) = DyadicTree.branch a b
      rw [IsIndicator.sq_eq hab.1, IsIndicator.sq_eq hab.2]

theorem IsIndicator.allNonneg : {n : Nat} → {f : DyadicTree n} → IsIndicator f → AllNonneg f
  | 0, .leaf v, hv => by
      cases hv with
      | inl h0 => subst h0; exact Q.le_refl
      | inr h1 => subst h1; change (0 : Q) ≤ 1; rat_decide
  | _ + 1, .branch _ _, hab => ⟨IsIndicator.allNonneg hab.1, IsIndicator.allNonneg hab.2⟩

theorem IsIndicator.E_nonneg {n : Nat} {f : DyadicTree n} (hf : IsIndicator f) : 0 ≤ E f :=
  DyadicTree.E_nonneg hf.allNonneg

/-- **Theorem 3c (Hypercube Small-Set Expansion Theorem at `ρ = 1/3` for all `n : Nat`)**:
    For every subset indicator `f = 1_A : {-1, +1}^n → {0, 1}` with measure `μ = E[f]`,
    `Stab_{1/3}(f)^2 ≤ μ^3` (i.e., `Stab_{1/3}(1_A) ≤ μ^{3/2}` in exact pure rationals!). -/
theorem hypercube_small_set_expansion_all_n {n : Nat} {f : DyadicTree n}
    (hf : IsIndicator f) :
    stab (1 / 3) f * stab (1 / 3) f ≤ E f * E f * E f := by
  let μ := E f
  let S := stab (1 / 3) f
  let g := noiseOp (1 / 3) f
  change S * S ≤ μ * μ * μ
  have hμ_nn : 0 ≤ μ := hf.E_nonneg
  have hS_nn : 0 ≤ S := stab_nonneg_of_nonneg (by rat_decide) f
  have hsqf : sq f = f := hf.sq_eq
  have hpow4f : pow4 f = f := by rw [pow4, hsqf, hsqf]
  have hS_eq : S = E (mul f (mul f g)) := by
    change stab (1 / 3) f = E (mul f (mul f (noiseOp (1 / 3) f)))
    rw [stab, ← mul_assoc, ← sq, hsqf]
  have hcs1 : S * S ≤ μ * E (mul (sq f) (sq g)) := by
    have h1 := cauchy_schwarz f (mul f g)
    rw [← hS_eq, hsqf] at h1
    have hsq_fg : sq (mul f g) = mul (sq f) (sq g) := by
      apply ext_evalPt; intro x
      simp only [sq, evalPt_mul]
      ac_rfl
    rwa [hsq_fg] at h1
  have hcs2 : E (mul (sq f) (sq g)) * E (mul (sq f) (sq g)) ≤ μ * E (pow4 g) := by
    have h2 := cauchy_schwarz (sq f) (sq g)
    rwa [← pow4, hpow4f, ← pow4] at h2
  have hbon : E (pow4 g) ≤ S * S :=
    bonami_sharp_squared_hypercontractivity_all_n (by rat_decide) (by rat_decide) f
  have hS4 : (S * S) * (S * S) ≤ (μ * μ * μ) * (S * S) := by
    have h1 : (S * S) * (S * S) ≤ (μ * E (mul (sq f) (sq g))) * (μ * E (mul (sq f) (sq g))) :=
      rat_mul_le_mul hcs1 hcs1 (Q.mul_nonneg hS_nn hS_nn)
        (Q.le_trans (Q.mul_nonneg hS_nn hS_nn) hcs1)
    have hrew1 : (μ * E (mul (sq f) (sq g))) * (μ * E (mul (sq f) (sq g))) =
        (μ * μ) * (E (mul (sq f) (sq g)) * E (mul (sq f) (sq g))) := by ac_rfl
    rw [hrew1] at h1
    have h2 : (μ * μ) * (E (mul (sq f) (sq g)) * E (mul (sq f) (sq g))) ≤
        (μ * μ) * (μ * E (pow4 g)) :=
      rat_mul_le_mul_of_nonneg_left hcs2 (Q.mul_nonneg hμ_nn hμ_nn)
    have h3 : (μ * μ) * (μ * E (pow4 g)) ≤ (μ * μ * μ) * (S * S) := by
      rw [← Q.mul_assoc]
      exact rat_mul_le_mul_of_nonneg_left hbon (Q.mul_nonneg (Q.mul_nonneg hμ_nn hμ_nn) hμ_nn)
    exact Q.le_trans h1 (Q.le_trans h2 h3)
  rcases Decidable.em (S * S = 0) with hS0 | hS0
  · rw [hS0]
    exact Q.mul_nonneg (Q.mul_nonneg hμ_nn hμ_nn) hμ_nn
  · have hS2_pos : 0 < S * S := Q.lt_of_le_of_ne (Q.mul_nonneg hS_nn hS_nn) (Ne.symm hS0)
    have hdiv := rat_div_le_div_of_pos hS4 hS2_pos
    rw [Q.mul_div_cancel (Q.ne_of_gt hS2_pos),
        Q.mul_div_cancel (Q.ne_of_gt hS2_pos)] at hdiv
    exact hdiv

end HypercontractivityArrow
