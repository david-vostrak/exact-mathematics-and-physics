-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import HypercontractivityArrow.KalaiArrow

/-!
# Theorem 5: Universal Choice-Free KKL and Talagrand Hypercontractive
# Influence Lower Bounds for All `n, d : Nat`

100% choice-free, `Init`-only Lean 4 formalization over the constructive exact
rational field `Q`, using zero real numbers, zero logarithms, zero square roots,
and zero `Classical.choice`.

## Main Results
- `ternary_hypercontractive_stab_bound_all_n`:
  For every ternary function `g : {-1, +1}^n → {-1, 0, +1}`,
  `Stab_{1/3}(g)^2 ≤ E[g^2]^3 = P[g ≠ 0]^3`.
- `coord_hypercontractive_influence_bound`:
  For every Boolean `f : {-1, +1}^n → {-1, +1}` and coordinate `i : Fin n`,
  `Stab_{1/3}(D_i f)^2 ≤ Inf_i(f)^3`.
- `sum_stab_deriv_eq_talagrandSum`:
  `∑_{i=1}^n Stab_r(D_i f) = ∑_{S ≠ ∅} |S| r^{|S|-1} f̂(S)^2`.
- `sum_inf_eq_totalInfluence`:
  `∑_{i=1}^n Inf_i(f) = I[f]`.
- `talagrand_upper_envelope_all_n`:
  For any rational upper bounds `u_i ≥ 0` with `Inf_i(f)^3 ≤ u_i^2`,
  `∑_{S ≠ ∅} |S| 3^{-(|S|-1)} f̂(S)^2 ≤ ∑_i u_i`.
- `talagrand_l15_squared_bound_all_n`:
  If `max_i Inf_i(f) ≤ δ`, then
  `(∑_{S ≠ ∅} |S| 3^{-(|S|-1)} f̂(S)^2)^2 ≤ δ · I[f]^2`.
- `talagrand_cauchy_schwarz_cube_all_n`:
  `(∑_{S ≠ ∅} |S| 3^{-(|S|-1)} f̂(S)^2)^2 ≤ n · ∑_{i=1}^n Inf_i(f)^3`.
- `variance_le_deg_split_all_n_d`:
  For all `n : Nat` and `d ≥ 1`,
  `Var(f) ≤ I[f] / (d + 1) + 3^{d - 1} · ∑_{i=1}^n Stab_{1/3}(D_i f)`.
- `kkl_universal_polynomial_bound_all_n_d`:
  For all `n : Nat`, `d ≥ 1`, `δ ≥ 0`, and Boolean `f` with `∀ i, Inf_i(f) ≤ δ`,
  `(max(0, Var(f) - I[f] / (d + 1)))^2 ≤ 9^{d - 1} · δ · I[f]^2`.
- `kkl_polynomial_bound_of_low_influence`:
  Under `I[f] ≤ (d + 1) · Var(f)`,
  `(Var(f) - I[f] / (d + 1))^2 ≤ 9^{d - 1} · δ · I[f]^2`.
- `talagrand_kkl_total_influence_lower_bound_all_n_d`:
  If `9^{d - 1} · (d + 1)^2 · δ ≤ 1`, then `((d + 1) / 2) · Var(f) ≤ I[f]`.
- `kkl_max_influence_lower_bound_all_n_d`:
  For all `n ≥ 1`, `d ≥ 1`, and Boolean `f`,
  `min(1 / (9^{d - 1} · (d + 1)^2), ((d + 1) / (2 * n)) · Var(f)) ≤ maxInf f`.
- Exact sharpness and structural witnesses (`dictator`, `maj3`, `parity3`, `tribes4`).
-/

namespace HypercontractivityArrow

open DyadicTree

/-! ## Constructive `Nat → Q` Embedding and Field Helpers -/

/-- Constructive embedding of natural numbers into the choice-free rational field `Q`. -/
def natQ (k : Nat) : Q := Q.mk (k : Int) 1 Nat.zero_lt_one

theorem natQ_zero : natQ 0 = 0 := rfl
theorem natQ_one : natQ 1 = 1 := rfl

theorem natQ_add (a b : Nat) : natQ (a + b) = natQ a + natQ b := by
  unfold natQ
  rw [Q.mk_add_mk, Q.mk_eq_mk_iff]
  omega

theorem natQ_succ (k : Nat) : natQ (k + 1) = natQ k + 1 := by
  rw [natQ_add, natQ_one]

theorem natQ_nonneg (k : Nat) : (0 : Q) ≤ natQ k := by
  unfold natQ
  change Q.mk 0 1 Nat.zero_lt_one ≤ Q.mk (k : Int) 1 Nat.zero_lt_one
  rw [Q.mk_le_mk_iff]
  omega

theorem natQ_pos {k : Nat} (hk : 1 ≤ k) : (0 : Q) < natQ k := by
  unfold natQ
  change Q.mk 0 1 Nat.zero_lt_one < Q.mk (k : Int) 1 Nat.zero_lt_one
  rw [Q.mk_lt_mk_iff]
  omega

theorem natQ_le_natQ {a b : Nat} (h : a ≤ b) : natQ a ≤ natQ b := by
  unfold natQ
  rw [Q.mk_le_mk_iff]
  omega

private theorem Q_pow_add (a : Q) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Q.pow_zero, Q.mul_one]
  | succ k ih => rw [Nat.add_succ, Q.pow_succ, Q.pow_succ, ih, Q.mul_assoc]

private theorem Q_div_self {a : Q} (ha : a ≠ 0) : a / a = 1 := by
  rw [Q.div_def, Q.mul_inv_cancel a ha]

/-! ## Ternary Functions and the `r = 1/3` Hypercontractive Duality Bound -/

/-- A function `g : {-1, +1}^n → Q` is ternary if every leaf lies in `{-1, 0, +1}`. -/
def IsTernary : {n : Nat} → DyadicTree n → Prop
  | 0, .leaf v => v = -1 ∨ v = 0 ∨ v = 1
  | _ + 1, .branch a b => IsTernary a ∧ IsTernary b

theorem IsTernary.sq_eq_supportInd : {n : Nat} → {g : DyadicTree n} →
    IsTernary g → sq g = supportInd g
  | 0, .leaf v, hv => by
      rcases hv with rfl | rfl | rfl
      · simp only [sq, mul, supportInd, leaf.injEq]
        have hne : (-1 : Q) ≠ 0 := by rat_decide
        simp only [hne, ↓reduceIte]; rat_decide
      · simp only [sq, mul, supportInd, leaf.injEq, ↓reduceIte]; rat_decide
      · simp only [sq, mul, supportInd, leaf.injEq]
        have hne : (1 : Q) ≠ 0 := by rat_decide
        simp only [hne, ↓reduceIte]; rat_decide
  | _ + 1, .branch a b, hab => by
      change DyadicTree.branch (sq a) (sq b) = DyadicTree.branch (supportInd a) (supportInd b)
      rw [IsTernary.sq_eq_supportInd hab.1, IsTernary.sq_eq_supportInd hab.2]

theorem IsTernary.pow4_eq_sq : {n : Nat} → {g : DyadicTree n} →
    IsTernary g → pow4 g = sq g
  | 0, .leaf v, hv => by
      rcases hv with rfl | rfl | rfl <;>
        (simp only [pow4, sq, mul, leaf.injEq]; rat_decide)
  | _ + 1, .branch a b, hab => by
      change DyadicTree.branch (pow4 a) (pow4 b) = DyadicTree.branch (sq a) (sq b)
      rw [IsTernary.pow4_eq_sq hab.1, IsTernary.pow4_eq_sq hab.2]

theorem IsTernary.mul_sq_self : {n : Nat} → {g : DyadicTree n} →
    IsTernary g → mul g (sq g) = g
  | 0, .leaf v, hv => by
      rcases hv with rfl | rfl | rfl <;>
        (simp only [sq, mul, leaf.injEq]; rat_decide)
  | _ + 1, .branch a b, hab => by
      change DyadicTree.branch (mul a (sq a)) (mul b (sq b)) = DyadicTree.branch a b
      rw [IsTernary.mul_sq_self hab.1, IsTernary.mul_sq_self hab.2]

theorem IsTernary.E_sq_eq_probNonzero {n : Nat} {g : DyadicTree n} (hg : IsTernary g) :
    E (sq g) = probNonzero g := by
  rw [probNonzero, ← hg.sq_eq_supportInd]

/-- **Theorem 5a (Ternary Hypercontractive Stability Bound at `r = 1/3` for all `n : Nat`)**:
    For every ternary function `g : {-1, +1}^n → {-1, 0, +1}`,
    `Stab_{1/3}(g)^2 ≤ E[g^2]^3 = P[g ≠ 0]^3`. -/
theorem ternary_hypercontractive_stab_bound_all_n {n : Nat} {g : DyadicTree n}
    (hg : IsTernary g) :
    stab (1 / 3) g * stab (1 / 3) g ≤ E (sq g) * E (sq g) * E (sq g) := by
  let μ := E (sq g)
  let S := stab (1 / 3) g
  let h := noiseOp (1 / 3) g
  change S * S ≤ μ * μ * μ
  have hμ_nn : 0 ≤ μ := E_sq_nonneg g
  have hS_nn : 0 ≤ S := stab_nonneg_of_nonneg (by rat_decide) g
  have hpow4g : pow4 g = sq g := hg.pow4_eq_sq
  have hmul3 : mul g (sq g) = g := hg.mul_sq_self
  have hS_eq : S = E (mul g (mul (sq g) h)) := by
    change stab (1 / 3) g = E (mul g (mul (sq g) (noiseOp (1 / 3) g)))
    rw [stab, ← mul_assoc, hmul3]
  have hsq_gh : sq (mul (sq g) h) = mul (sq g) (sq h) := by
    have h1 : sq (mul (sq g) h) = mul (pow4 g) (sq h) := by
      apply ext_evalPt; intro x
      simp only [pow4, sq, evalPt_mul]
      ac_rfl
    rw [h1, hpow4g]
  have hcs1 : S * S ≤ μ * E (mul (sq g) (sq h)) := by
    have h1 := cauchy_schwarz g (mul (sq g) h)
    rw [← hS_eq, hsq_gh] at h1
    exact h1
  have hcs2 : E (mul (sq g) (sq h)) * E (mul (sq g) (sq h)) ≤ μ * E (pow4 h) := by
    have h2 := cauchy_schwarz (sq g) (sq h)
    rwa [← pow4, hpow4g, ← pow4] at h2
  have hbon : E (pow4 h) ≤ S * S :=
    bonami_sharp_squared_hypercontractivity_all_n (by rat_decide) (by rat_decide) g
  have hS4 : (S * S) * (S * S) ≤ (μ * μ * μ) * (S * S) := by
    have h1 : (S * S) * (S * S) ≤ (μ * E (mul (sq g) (sq h))) * (μ * E (mul (sq g) (sq h))) :=
      rat_mul_le_mul hcs1 hcs1 (Q.mul_nonneg hS_nn hS_nn)
        (Q.le_trans (Q.mul_nonneg hS_nn hS_nn) hcs1)
    have hrew1 : (μ * E (mul (sq g) (sq h))) * (μ * E (mul (sq g) (sq h))) =
        (μ * μ) * (E (mul (sq g) (sq h)) * E (mul (sq g) (sq h))) := by ac_rfl
    rw [hrew1] at h1
    have h2 : (μ * μ) * (E (mul (sq g) (sq h)) * E (mul (sq g) (sq h))) ≤
        (μ * μ) * (μ * E (pow4 h)) :=
      rat_mul_le_mul_of_nonneg_left hcs2 (Q.mul_nonneg hμ_nn hμ_nn)
    have h3 : (μ * μ) * (μ * E (pow4 h)) ≤ (μ * μ * μ) * (S * S) := by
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

/-! ## Coordinate Derivatives, Individual Influences, and Talagrand's Fourier Sum -/

/-- Exact discrete `i`-th coordinate derivative:
    `D_i f(x) = (f(x^{(i ↦ +1)}) - f(x^{(i ↦ -1)})) / 2`. -/
def deriv : {n : Nat} → Fin n → DyadicTree n → DyadicTree n
  | 0, i, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, .branch hi lo =>
      let d := half (sub hi lo)
      .branch d d
  | _ + 1, ⟨k + 1, hk⟩, .branch hi lo =>
      .branch (deriv ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hi)
              (deriv ⟨k, Nat.lt_of_succ_lt_succ hk⟩ lo)

/-- Individual coordinate influence `Inf_i(f) = E[(D_i f)^2]`. -/
def inf {n : Nat} (i : Fin n) (f : DyadicTree n) : Q :=
  E (sq (deriv i f))

theorem inf_nonneg {n : Nat} (i : Fin n) (f : DyadicTree n) : 0 ≤ inf i f :=
  E_sq_nonneg (deriv i f)

private theorem half_sub_isTernary : {n : Nat} → {hi lo : DyadicTree n} →
    IsBoolean hi → IsBoolean lo → IsTernary (half (sub hi lo))
  | 0, .leaf a, .leaf b, ha, hb => by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · right; left; change (1 / 2 : Q) * (1 - 1) = 0; rat_decide
      · right; right; change (1 / 2 : Q) * (1 - (-1)) = 1; rat_decide
      · left; change (1 / 2 : Q) * ((-1) - 1) = -1; rat_decide
      · right; left; change (1 / 2 : Q) * ((-1) - (-1)) = 0; rat_decide
  | _ + 1, .branch a1 a2, .branch b1 b2, ha, hb =>
      ⟨half_sub_isTernary ha.1 hb.1, half_sub_isTernary ha.2 hb.2⟩

theorem IsBoolean.deriv_isTernary : {n : Nat} → (i : Fin n) → {f : DyadicTree n} →
    IsBoolean f → IsTernary (deriv i f)
  | 0, i, _, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, .branch _ _, hab =>
      let hd := half_sub_isTernary hab.1 hab.2
      ⟨hd, hd⟩
  | _ + 1, ⟨k + 1, hk⟩, .branch _ _, hab =>
      ⟨IsBoolean.deriv_isTernary ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hab.1,
       IsBoolean.deriv_isTernary ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hab.2⟩

theorem IsBoolean.inf_eq_probNonzero_deriv {n : Nat} (i : Fin n) {f : DyadicTree n}
    (hf : IsBoolean f) :
    inf i f = probNonzero (deriv i f) :=
  (hf.deriv_isTernary i).E_sq_eq_probNonzero

/-- **Theorem 5b (Coordinate Hypercontractive Influence Bound for all `n : Nat`, `i : Fin n`)**:
    For every Boolean function `f : {-1, +1}^n → {-1, +1}` and every coordinate `i`,
    `Stab_{1/3}(D_i f)^2 ≤ Inf_i(f)^3`. -/
theorem coord_hypercontractive_influence_bound {n : Nat} (i : Fin n) {f : DyadicTree n}
    (hf : IsBoolean f) :
    stab (1 / 3) (deriv i f) * stab (1 / 3) (deriv i f) ≤
      inf i f * inf i f * inf i f :=
  ternary_hypercontractive_stab_bound_all_n (hf.deriv_isTernary i)

/-! ## Linearity of `deriv` and Exact Fourier Identity for `∑_i Stab_r(D_i f)` -/

private theorem evalPt_half : {n : Nat} → (t : DyadicTree n) → (p : CubePt n) →
    evalPt (half t) p = evalPt t p / 2
  | 0, .leaf _, .nil => by simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
  | _ + 1, .branch hi lo, .cons b r => by
      cases b
      · exact evalPt_half lo r
      · exact evalPt_half hi r

private theorem deriv_add : {n : Nat} → (i : Fin n) → (f g : DyadicTree n) →
    deriv i (add f g) = add (deriv i f) (deriv i g)
  | 0, i, _, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, .branch f1 f2, .branch g1 g2 => by
      have hcomm : half (sub (add f1 g1) (add f2 g2)) =
          add (half (sub f1 f2)) (half (sub g1 g2)) := by
        apply ext_evalPt; intro x
        simp only [evalPt_half, evalPt_add, evalPt_sub]
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.neg_add, rat_add_div, rat_add_div, rat_add_div,
            rat_add_div, rat_add_div, rat_neg_div, rat_neg_div]
        ac_rfl
      simp only [add, deriv, hcomm]
  | _ + 1, ⟨k + 1, hk⟩, .branch f1 f2, .branch g1 g2 => by
      simp only [add, deriv]
      rw [deriv_add ⟨k, Nat.lt_of_succ_lt_succ hk⟩ f1 g1,
          deriv_add ⟨k, Nat.lt_of_succ_lt_succ hk⟩ f2 g2]

private theorem deriv_sub : {n : Nat} → (i : Fin n) → (f g : DyadicTree n) →
    deriv i (sub f g) = sub (deriv i f) (deriv i g)
  | 0, i, _, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, .branch f1 f2, .branch g1 g2 => by
      have hcomm : half (sub (sub f1 g1) (sub f2 g2)) =
          sub (half (sub f1 f2)) (half (sub g1 g2)) := by
        apply ext_evalPt; intro x
        simp only [evalPt_half, evalPt_sub]
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            ← rat_neg_div, ← rat_add_div]
        congr 1
        rw [Q.neg_add, Q.neg_add, Q.neg_neg]
        ac_rfl
      simp only [sub, deriv, hcomm]
  | _ + 1, ⟨k + 1, hk⟩, .branch f1 f2, .branch g1 g2 => by
      simp only [sub, deriv]
      rw [deriv_sub ⟨k, Nat.lt_of_succ_lt_succ hk⟩ f1 g1,
          deriv_sub ⟨k, Nat.lt_of_succ_lt_succ hk⟩ f2 g2]

private theorem deriv_smul (c : Q) : {n : Nat} → (i : Fin n) → (f : DyadicTree n) →
    deriv i (smul c f) = smul c (deriv i f)
  | 0, i, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, .branch f1 f2 => by
      have hcomm : half (sub (smul c f1) (smul c f2)) = smul c (half (sub f1 f2)) := by
        rw [half, half, ← smul_sub, smul_smul, smul_smul, Q.mul_comm]
      simp only [smul, deriv, hcomm]
  | _ + 1, ⟨k + 1, hk⟩, .branch f1 f2 => by
      simp only [smul, deriv]
      rw [deriv_smul c ⟨k, Nat.lt_of_succ_lt_succ hk⟩ f1,
          deriv_smul c ⟨k, Nat.lt_of_succ_lt_succ hk⟩ f2]

private theorem deriv_half {n : Nat} (i : Fin n) (f : DyadicTree n) :
    deriv i (half f) = half (deriv i f) :=
  deriv_smul (1 / 2) i f

private theorem half_add_self {n : Nat} (h : DyadicTree n) : half (add h h) = h := by
  apply ext_evalPt; intro x
  rw [evalPt_half, evalPt_add, rat_add_div, rat_half_add_half]

private theorem half_sub_self {n : Nat} (h : DyadicTree n) : half (sub h h) = zero n := by
  apply ext_evalPt; intro x
  rw [evalPt_half, evalPt_sub, Q.sub_self, zero, evalPt_const]
  rat_decide

private theorem stab_zero (r : Q) (n : Nat) : stab r (zero n) = 0 := by
  rw [stab]
  have hmul : mul (zero n) (noiseOp r (zero n)) = zero n := by
    rw [mul_comm, mul_zero_right]
  rw [hmul, zero, E_const]

theorem stab_deriv_zero (r : Q) {n : Nat} (hi lo : DyadicTree n) :
    stab r (deriv ⟨0, Nat.zero_lt_succ n⟩ (.branch hi lo)) = stab r (half (sub hi lo)) := by
  change stab r (.branch (half (sub hi lo)) (half (sub hi lo))) = stab r (half (sub hi lo))
  rw [stab_branch, half_add_self, half_sub_self, stab_zero, Q.mul_zero, Q.add_zero]

theorem stab_deriv_succ (r : Q) {n : Nat} (k : Fin n) (hi lo : DyadicTree n) :
    stab r (deriv k.succ (.branch hi lo)) =
      stab r (deriv k (half (add hi lo))) + r * stab r (deriv k (half (sub hi lo))) := by
  cases k with
  | mk idx hidx =>
    change stab r (.branch (deriv ⟨idx, hidx⟩ hi) (deriv ⟨idx, hidx⟩ lo)) = _
    rw [stab_branch, ← deriv_add, ← deriv_sub, ← deriv_half, ← deriv_half]

/-- Exact finite sum `∑_{i : Fin n} v(i)`. -/
def sumFin : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => 0
  | _ + 1, v => v ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun j => v j.succ)

theorem sumFin_nonneg : {n : Nat} → {v : Fin n → Q} → (∀ i, 0 ≤ v i) → 0 ≤ sumFin v
  | 0, _, _ => Q.le_refl
  | _ + 1, _, hv =>
      rat_add_nonneg (hv ⟨0, Nat.zero_lt_succ _⟩) (sumFin_nonneg fun j => hv j.succ)

theorem sumFin_add : {n : Nat} → (u v : Fin n → Q) →
    sumFin (fun i => u i + v i) = sumFin u + sumFin v
  | 0, _, _ => by simp [sumFin, Q.add_zero]
  | _ + 1, u, v => by
      simp only [sumFin, sumFin_add (fun j => u j.succ) (fun j => v j.succ)]
      ac_rfl

theorem sumFin_smul (c : Q) : {n : Nat} → (v : Fin n → Q) →
    sumFin (fun i => c * v i) = c * sumFin v
  | 0, _ => by simp [sumFin, Q.mul_zero]
  | _ + 1, v => by
      simp only [sumFin, sumFin_smul c (fun j => v j.succ), Q.mul_add]

theorem sumFin_le_sumFin : {n : Nat} → {u v : Fin n → Q} →
    (∀ i, u i ≤ v i) → sumFin u ≤ sumFin v
  | 0, _, _, _ => Q.le_refl
  | _ + 1, _, _, huv =>
      rat_add_le_add (huv ⟨0, Nat.zero_lt_succ _⟩)
        (sumFin_le_sumFin fun j => huv j.succ)

theorem sumFin_const (c : Q) : (n : Nat) → sumFin (fun _ : Fin n => c) = natQ n * c
  | 0 => by simp only [sumFin, natQ_zero, Q.zero_mul]
  | n + 1 => by
      simp only [sumFin, sumFin_const c n]
      rw [natQ_succ, Q.add_mul, Q.one_mul, Q.add_comm]

/-- Shifted degree-weighted Fourier stability sum:
    `talagrandSum r c = ∑_{S ≠ ∅} |S| · r^{|S| - 1} · c(S)`. -/
def talagrandSum (r : Q) : {n : Nat} → DyadicTree n → Q
  | 0, .leaf _ => 0
  | _ + 1, .branch a b =>
      talagrandSum r a + r * talagrandSum r b + rhoWeightedSum r b

theorem talagrandSum_nonneg {r : Q} (hr : 0 ≤ r) : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → 0 ≤ talagrandSum r c
  | 0, .leaf _, _ => Q.le_refl
  | _ + 1, .branch _ _, hab =>
      rat_add_nonneg
        (rat_add_nonneg (talagrandSum_nonneg hr hab.1)
          (Q.mul_nonneg hr (talagrandSum_nonneg hr hab.2)))
        (rhoWeightedSum_nonneg hr hab.2)

/-- **Theorem 5c (Exact Fourier Identity for Coordinate Stability Sum, all `n : Nat`, `r : Q`)**:
    `∑_{i=1}^n Stab_r(D_i f) = ∑_{S ≠ ∅} |S| · r^{|S| - 1} · f̂(S)^2`. -/
theorem sum_stab_deriv_eq_talagrandSum (r : Q) : {n : Nat} → (f : DyadicTree n) →
    sumFin (fun i => stab r (deriv i f)) = talagrandSum r (sq (fourier f))
  | 0, .leaf _ => rfl
  | _ + 1, .branch hi lo => by
      let g := half (add hi lo)
      let h := half (sub hi lo)
      change stab r (deriv ⟨0, Nat.zero_lt_succ _⟩ (.branch hi lo)) +
          sumFin (fun j => stab r (deriv j.succ (.branch hi lo))) =
        talagrandSum r (sq (fourier g)) + r * talagrandSum r (sq (fourier h)) +
          rhoWeightedSum r (sq (fourier h))
      rw [stab_deriv_zero]
      have htail : (fun j => stab r (deriv j.succ (.branch hi lo))) =
          (fun j => stab r (deriv j g) + r * stab r (deriv j h)) := by
        funext j
        exact stab_deriv_succ r j hi lo
      rw [htail, sumFin_add, sumFin_smul,
          sum_stab_deriv_eq_talagrandSum r g,
          sum_stab_deriv_eq_talagrandSum r h,
          ← stab_eq_fourier_sum r h]
      ac_rfl

private theorem stab_one_eq_E_sq {n : Nat} (f : DyadicTree n) : stab 1 f = E (sq f) := by
  rw [stab, noiseOp_one, sq]

private theorem rhoWeightedSum_one_eq_sumTree : {n : Nat} → (c : DyadicTree n) →
    rhoWeightedSum 1 c = sumTree c
  | 0, .leaf _ => rfl
  | _ + 1, .branch a b => by
      simp only [rhoWeightedSum, sumTree, Q.one_mul,
        rhoWeightedSum_one_eq_sumTree a, rhoWeightedSum_one_eq_sumTree b]

private theorem talagrandSum_one_eq_degWeightedSum : {n : Nat} → (c : DyadicTree n) →
    talagrandSum 1 c = degWeightedSum c
  | 0, .leaf _ => rfl
  | _ + 1, .branch a b => by
      simp only [talagrandSum, degWeightedSum, Q.one_mul,
        talagrandSum_one_eq_degWeightedSum a, talagrandSum_one_eq_degWeightedSum b,
        rhoWeightedSum_one_eq_sumTree b]

/-- Exact sum of individual influences equals total influence for all `n : Nat`:
    `∑_{i=1}^n Inf_i(f) = I[f]`. -/
theorem sum_inf_eq_totalInfluence {n : Nat} (f : DyadicTree n) :
    sumFin (fun i => inf i f) = totalInfluence f := by
  have h1 : (fun i => inf i f) = (fun i => stab 1 (deriv i f)) := by
    funext i; rw [inf, stab_one_eq_E_sq]
  rw [h1, sum_stab_deriv_eq_talagrandSum 1 f, talagrandSum_one_eq_degWeightedSum,
      total_influence_eq_fourier_degree]

theorem totalInfluence_nonneg {n : Nat} (f : DyadicTree n) : 0 ≤ totalInfluence f := by
  rw [← sum_inf_eq_totalInfluence]
  exact sumFin_nonneg (fun i => inf_nonneg i f)

/-! ## Pure-Rational Talagrand Hypercontractive Bounds (Zero Square Roots!) -/

/-- Pure-rational Talagrand `L^{3/2}` upper-envelope bound:
    for any nonnegative rationals `u_i` with `Inf_i(f)^3 ≤ u_i^2`,
    `∑_{S ≠ ∅} |S| · 3^{-(|S|-1)} · f̂(S)^2 ≤ ∑_i u_i`. -/
theorem talagrand_upper_envelope_all_n {n : Nat} {f : DyadicTree n} (hf : IsBoolean f)
    {u : Fin n → Q} (hu_nn : ∀ i, 0 ≤ u i)
    (hu_dom : ∀ i, inf i f * inf i f * inf i f ≤ u i * u i) :
    talagrandSum (1 / 3) (sq (fourier f)) ≤ sumFin u := by
  rw [← sum_stab_deriv_eq_talagrandSum (1 / 3) f]
  apply sumFin_le_sumFin
  intro i
  have ha : 0 ≤ stab (1 / 3) (deriv i f) := stab_nonneg_of_nonneg (by rat_decide) _
  have hsq : stab (1 / 3) (deriv i f) * stab (1 / 3) (deriv i f) ≤ u i * u i :=
    Q.le_trans (coord_hypercontractive_influence_bound i hf) (hu_dom i)
  exact rat_le_of_sq_le_sq ha (hu_nn i) hsq

/-- Elementary finite-sum square domination without square roots:
    if `0 ≤ a_i`, `0 ≤ b_i`, and `a_i^2 ≤ δ · b_i^2` for all `i`,
    then `(∑ a_i)^2 ≤ δ · (∑ b_i)^2`. -/
theorem sumFin_sq_le_mul_sumFin_sq {n : Nat} {δ : Q} (hδ : 0 ≤ δ) :
    {a b : Fin n → Q} →
    (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
    (∀ i, a i * a i ≤ δ * (b i * b i)) →
    sumFin a * sumFin a ≤ δ * (sumFin b * sumFin b) := by
  induction n with
  | zero =>
      intro a b _ _ _
      simp only [sumFin, Q.mul_zero]
      exact Q.le_refl
  | succ k ih =>
      intro a b ha hb hab
      let a0 := a ⟨0, Nat.zero_lt_succ k⟩
      let b0 := b ⟨0, Nat.zero_lt_succ k⟩
      let A := sumFin (fun j => a j.succ)
      let B := sumFin (fun j => b j.succ)
      change (a0 + A) * (a0 + A) ≤ δ * ((b0 + B) * (b0 + B))
      have ha0 : 0 ≤ a0 := ha ⟨0, Nat.zero_lt_succ k⟩
      have hb0 : 0 ≤ b0 := hb ⟨0, Nat.zero_lt_succ k⟩
      have hA : 0 ≤ A := sumFin_nonneg (fun j => ha j.succ)
      have hB : 0 ≤ B := sumFin_nonneg (fun j => hb j.succ)
      have h0 : a0 * a0 ≤ δ * (b0 * b0) := hab ⟨0, Nat.zero_lt_succ k⟩
      have htail : A * A ≤ δ * (B * B) :=
        ih (fun j => ha j.succ) (fun j => hb j.succ) (fun j => hab j.succ)
      have hcross : a0 * A ≤ δ * (b0 * B) := by
        have hsq : (a0 * A) * (a0 * A) ≤ (δ * (b0 * B)) * (δ * (b0 * B)) := by
          have hL : (a0 * A) * (a0 * A) = (a0 * a0) * (A * A) := by ac_rfl
          have hR : (δ * (b0 * B)) * (δ * (b0 * B)) = (δ * (b0 * b0)) * (δ * (B * B)) := by ac_rfl
          rw [hL, hR]
          exact rat_mul_le_mul h0 htail (Q.mul_nonneg hA hA)
            (Q.mul_nonneg hδ (Q.mul_nonneg hb0 hb0))
        exact rat_le_of_sq_le_sq (Q.mul_nonneg ha0 hA)
          (Q.mul_nonneg hδ (Q.mul_nonneg hb0 hB)) hsq
      have h2cross : 2 * (a0 * A) ≤ 2 * (δ * (b0 * B)) :=
        rat_mul_le_mul_of_nonneg_left hcross (by rat_decide)
      have hexpL : (a0 + A) * (a0 + A) = a0 * a0 + 2 * (a0 * A) + A * A := by
        have h11 : (1 : Q) + 1 = 2 := by rat_decide
        rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.mul_comm A a0,
            ← h11, Q.add_mul, Q.one_mul]
        ac_rfl
      have hexpR : δ * ((b0 + B) * (b0 + B)) =
          δ * (b0 * b0) + 2 * (δ * (b0 * B)) + δ * (B * B) := by
        have h11 : (1 : Q) + 1 = 2 := by rat_decide
        have hbexp : (b0 + B) * (b0 + B) = b0 * b0 + 2 * (b0 * B) + B * B := by
          rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.mul_comm B b0,
              ← h11, Q.add_mul, Q.one_mul]
          ac_rfl
        rw [hbexp, Q.mul_add, Q.mul_add]
        have hmid : δ * (2 * (b0 * B)) = 2 * (δ * (b0 * B)) := by ac_rfl
        rw [hmid]
      rw [hexpL, hexpR]
      exact rat_add_le_add (rat_add_le_add h0 h2cross) htail

/-- **Theorem 5d (Squared Talagrand–KKL Spectral Bound for all `n : Nat`)**:
    For every Boolean `f : {-1, +1}^n → {-1, +1}` with `∀ i, Inf_i(f) ≤ δ`,
    `(∑_{S ≠ ∅} |S| · 3^{-(|S|-1)} · f̂(S)^2)^2 ≤ δ · I[f]^2`. -/
theorem talagrand_l15_squared_bound_all_n {n : Nat} {δ : Q} (hδ : 0 ≤ δ)
    {f : DyadicTree n} (hf : IsBoolean f) (hmax : ∀ i : Fin n, inf i f ≤ δ) :
    talagrandSum (1 / 3) (sq (fourier f)) * talagrandSum (1 / 3) (sq (fourier f)) ≤
      δ * (totalInfluence f * totalInfluence f) := by
  rw [← sum_stab_deriv_eq_talagrandSum (1 / 3) f, ← sum_inf_eq_totalInfluence f]
  apply sumFin_sq_le_mul_sumFin_sq hδ
  · intro i; exact stab_nonneg_of_nonneg (by rat_decide) _
  · intro i; exact inf_nonneg i f
  · intro i
    have hcoord := coord_hypercontractive_influence_bound i hf
    have hinf2 : 0 ≤ inf i f * inf i f := rat_sq_nonneg _
    have hdom : inf i f * inf i f * inf i f ≤ δ * (inf i f * inf i f) := by
      rw [Q.mul_assoc]
      exact rat_mul_le_mul_of_nonneg_right (hmax i) hinf2
    exact Q.le_trans hcoord hdom

/-- Finite Cauchy-Schwarz over `Fin n`: `(∑ a_i)^2 ≤ n · ∑ a_i^2`. -/
theorem sumFin_sq_le_nat_mul_sumFin_sq : {n : Nat} → (a : Fin n → Q) →
    sumFin a * sumFin a ≤ natQ n * sumFin (fun i => a i * a i)
  | 0, _ => by simp only [sumFin, natQ_zero, Q.mul_zero]; exact Q.le_refl
  | k + 1, a => by
      let a0 := a ⟨0, Nat.zero_lt_succ k⟩
      let S := sumFin (fun j => a j.succ)
      let Qs := sumFin (fun j => a j.succ * a j.succ)
      change (a0 + S) * (a0 + S) ≤ natQ (k + 1) * (a0 * a0 + Qs)
      have ih : S * S ≤ natQ k * Qs := sumFin_sq_le_nat_mul_sumFin_sq (fun j => a j.succ)
      have h2_bound : 2 * (a0 * S) ≤ natQ k * (a0 * a0) + Qs := by
        have haux : ∀ {m : Nat} (v : Fin m → Q),
            2 * (a0 * sumFin v) ≤ natQ m * (a0 * a0) + sumFin (fun j => v j * v j) := by
          intro m v
          induction m with
          | zero =>
              simp only [sumFin, natQ_zero, Q.mul_zero, Q.zero_mul, Q.add_zero]
              exact Q.le_refl
          | succ m ihm =>
              let v0 := v ⟨0, Nat.zero_lt_succ m⟩
              let sv := sumFin (fun j => v j.succ)
              let qv := sumFin (fun j => v j.succ * v j.succ)
              change 2 * (a0 * (v0 + sv)) ≤ natQ (m + 1) * (a0 * a0) + (v0 * v0 + qv)
              have hpair : 2 * (a0 * v0) ≤ a0 * a0 + v0 * v0 := by
                have hsq : 0 ≤ (a0 - v0) * (a0 - v0) := rat_sq_nonneg _
                have hexp : (a0 - v0) * (a0 - v0) = a0 * a0 + v0 * v0 - 2 * (a0 * v0) := by
                  have h11 : (1 : Q) + 1 = 2 := by rat_decide
                  rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, Q.mul_comm v0 a0,
                      ← h11, Q.add_mul, Q.one_mul]
                  rw [Q.sub_eq_add_neg (a0 * a0), Q.sub_eq_add_neg (a0 * v0),
                      Q.sub_eq_add_neg, Q.sub_eq_add_neg (a0 * a0 + v0 * v0),
                      Q.neg_add, Q.neg_neg, Q.neg_add]
                  ac_rfl
                rw [hexp] at hsq
                have h := (Q.add_le_add_right (c := 2 * (a0 * v0))).mpr hsq
                rwa [Q.zero_add, Q.sub_add_cancel] at h
              have hstep := rat_add_le_add hpair (ihm (fun j => v j.succ))
              rw [Q.mul_add, Q.mul_add, natQ_succ, Q.add_mul, Q.one_mul]
              have hrearr : (a0 * a0 + v0 * v0) + (natQ m * (a0 * a0) + qv) =
                  (natQ m * (a0 * a0) + a0 * a0) + (v0 * v0 + qv) := by ac_rfl
              rwa [hrearr] at hstep
        exact haux (fun j => a j.succ)
      have hexpL : (a0 + S) * (a0 + S) = a0 * a0 + 2 * (a0 * S) + S * S := by
        have h11 : (1 : Q) + 1 = 2 := by rat_decide
        rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.mul_comm S a0,
            ← h11, Q.add_mul, Q.one_mul]
        ac_rfl
      have hexpR : natQ (k + 1) * (a0 * a0 + Qs) =
          a0 * a0 + (natQ k * (a0 * a0) + Qs) + natQ k * Qs := by
        rw [natQ_succ, Q.add_mul, Q.one_mul, Q.mul_add]
        ac_rfl
      rw [hexpL, hexpR]
      have h1 : a0 * a0 + 2 * (a0 * S) ≤ a0 * a0 + (natQ k * (a0 * a0) + Qs) :=
        (Q.add_le_add_left (c := a0 * a0)).mpr h2_bound
      exact rat_add_le_add h1 ih

/-- Parameter-free pure-rational Talagrand cubic influence inequality for all `n : Nat`:
    `(∑_{S ≠ ∅} |S| · 3^{-(|S|-1)} · f̂(S)^2)^2 ≤ n · ∑_{i=1}^n Inf_i(f)^3`. -/
theorem talagrand_cauchy_schwarz_cube_all_n {n : Nat} {f : DyadicTree n} (hf : IsBoolean f) :
    talagrandSum (1 / 3) (sq (fourier f)) * talagrandSum (1 / 3) (sq (fourier f)) ≤
      natQ n * sumFin (fun i => inf i f * inf i f * inf i f) := by
  rw [← sum_stab_deriv_eq_talagrandSum (1 / 3) f]
  have hcs := sumFin_sq_le_nat_mul_sumFin_sq (fun i => stab (1 / 3) (deriv i f))
  have hsum : sumFin (fun i => stab (1 / 3) (deriv i f) * stab (1 / 3) (deriv i f)) ≤
      sumFin (fun i => inf i f * inf i f * inf i f) :=
    sumFin_le_sumFin (fun i => coord_hypercontractive_influence_bound i hf)
  exact Q.le_trans hcs (rat_mul_le_mul_of_nonneg_left hsum (natQ_nonneg n))

/-! ## Exact Degree-`d` Spectral Decomposition and Universal Polynomial KKL Theorems -/

private theorem pow_three_mul_third : (k : Nat) → (3 : Q) ^ k * (1 / 3 : Q) ^ k = 1
  | 0 => by rw [Q.pow_zero, Q.pow_zero]; rat_decide
  | k + 1 => by
      rw [Q.pow_succ, Q.pow_succ]
      have hrearr : (3 : Q) ^ k * 3 * ((1 / 3 : Q) ^ k * (1 / 3 : Q)) =
          ((3 : Q) ^ k * (1 / 3 : Q) ^ k) * (3 * (1 / 3 : Q)) := by ac_rfl
      have h313 : (3 : Q) * (1 / 3 : Q) = 1 := by rat_decide
      rw [hrearr, pow_three_mul_third k, h313, Q.one_mul]

private theorem pow_three_ge_one : (k : Nat) → (1 : Q) ≤ (3 : Q) ^ k
  | 0 => by rw [Q.pow_zero]; exact Q.le_refl
  | k + 1 => by
      rw [Q.pow_succ]
      have h1 : (1 : Q) * 1 ≤ (3 : Q) ^ k * 3 :=
        rat_mul_le_mul (pow_three_ge_one k) (by rat_decide) (by rat_decide)
          (Q.le_trans (by rat_decide) (pow_three_ge_one k))
      rwa [Q.one_mul] at h1

private theorem pow_three_mul_third_ge_one {a b : Nat} (hab : b ≤ a) :
    (1 : Q) ≤ (3 : Q) ^ a * (1 / 3 : Q) ^ b := by
  have hsplit : a = (a - b) + b := by omega
  rw [hsplit, Q_pow_add, Q.mul_assoc, pow_three_mul_third b, Q.mul_one]
  exact pow_three_ge_one (a - b)

/-- Scalar weight inequality at every nonempty subset weight `w ≥ 1` and cutoff `d ≥ 1`:
    `1 ≤ w / (d + 1) + 3^{d - 1} · (1/3)^{w - 1} · w`. -/
private theorem degree_split_scalar {d w : Nat} (hd : 1 ≤ d) (hw : 1 ≤ w) :
    (1 : Q) ≤ natQ w / natQ (d + 1) +
      (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1) * natQ w := by
  have hd1_pos : (0 : Q) < natQ (d + 1) := natQ_pos (by omega)
  have hw_nn : (0 : Q) ≤ natQ w := natQ_nonneg w
  have ht1_nn : 0 ≤ natQ w / natQ (d + 1) := rat_div_nonneg hw_nn hd1_pos
  have ht2_nn : 0 ≤ (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1) * natQ w :=
    Q.mul_nonneg (Q.mul_nonneg (Q.pow_nonneg (by rat_decide))
      (Q.pow_nonneg (by rat_decide))) hw_nn
  rcases Decidable.em (w ≤ d) with hwd | hwd
  · have hpow : (1 : Q) ≤ (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1) :=
      pow_three_mul_third_ge_one (by omega)
    have hw1 : (1 : Q) ≤ natQ w := by
      have := natQ_le_natQ hw
      rwa [natQ_one] at this
    have ht2_ge1 : (1 : Q) ≤ (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1) * natQ w := by
      have h := rat_mul_le_mul hpow hw1 (by rat_decide)
        (Q.le_trans (by rat_decide) hpow)
      rwa [Q.one_mul] at h
    have hsum := rat_add_le_add ht1_nn ht2_ge1
    rwa [Q.zero_add] at hsum
  · have hge : d + 1 ≤ w := by omega
    have hcast : natQ (d + 1) ≤ natQ w := natQ_le_natQ hge
    have ht1_ge1 : (1 : Q) ≤ natQ w / natQ (d + 1) := by
      have h := rat_div_le_div_of_pos hcast hd1_pos
      rw [Q_div_self (Q.ne_of_gt hd1_pos)] at h
      exact h
    have hsum := rat_add_le_add ht1_ge1 ht2_nn
    rwa [Q.add_zero] at hsum

/-- Shifted degree-`d` spectral inequality for all trees with base weight shift `w ≥ 1`. -/
private theorem shifted_deg_split {d : Nat} (hd : 1 ≤ d) :
    {n : Nat} → (w : Nat) → (1 ≤ w) → {c : DyadicTree n} → AllNonneg c →
    sumTree c ≤
      (natQ w * sumTree c + degWeightedSum c) / natQ (d + 1) +
      (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1) *
        (natQ w * rhoWeightedSum (1 / 3) c + (1 / 3 : Q) * talagrandSum (1 / 3) c)
  | 0, w, hw, .leaf v, hv => by
      simp only [sumTree, degWeightedSum, rhoWeightedSum, talagrandSum,
                 Q.add_zero, Q.mul_zero]
      have hsc := degree_split_scalar hd hw
      have hmul := rat_mul_le_mul_of_nonneg_right hsc hv
      rw [Q.one_mul, Q.add_mul] at hmul
      have h1 : (natQ w / natQ (d + 1)) * v = (natQ w * v) / natQ (d + 1) := by
        rw [Q.div_def, Q.div_def]
        ac_rfl
      have h2 : ((3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1) * natQ w) * v =
          (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1) * (natQ w * v) := by ac_rfl
      rwa [h1, h2] at hmul
  | _ + 1, w, hw, .branch a b, hab => by
      have hA := shifted_deg_split hd w hw hab.1
      have hB := shifted_deg_split hd (w + 1) (by omega) hab.2
      have hsum := rat_add_le_add hA hB
      simp only [sumTree, degWeightedSum, rhoWeightedSum, talagrandSum]
      have hpart1 :
          (natQ w * (sumTree a + sumTree b) + (degWeightedSum a + degWeightedSum b + sumTree b)) /
            natQ (d + 1) =
          (natQ w * sumTree a + degWeightedSum a) / natQ (d + 1) +
          (natQ (w + 1) * sumTree b + degWeightedSum b) / natQ (d + 1) := by
        rw [← rat_add_div]
        congr 1
        rw [Q.mul_add, natQ_succ, Q.add_mul, Q.one_mul]
        ac_rfl
      have hpow_w : (1 / 3 : Q) ^ ((w + 1) - 1) = (1 / 3 : Q) ^ (w - 1) * (1 / 3 : Q) := by
        have hw1 : (w + 1) - 1 = (w - 1) + 1 := by omega
        rw [hw1, Q.pow_succ]
      have hpart2 :
          (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1) *
            (natQ w * (rhoWeightedSum (1 / 3) a + (1 / 3 : Q) * rhoWeightedSum (1 / 3) b) +
             (1 / 3 : Q) * (talagrandSum (1 / 3) a + (1 / 3 : Q) * talagrandSum (1 / 3) b +
               rhoWeightedSum (1 / 3) b)) =
          (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1) *
            (natQ w * rhoWeightedSum (1 / 3) a + (1 / 3 : Q) * talagrandSum (1 / 3) a) +
          (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ ((w + 1) - 1) *
            (natQ (w + 1) * rhoWeightedSum (1 / 3) b +
             (1 / 3 : Q) * talagrandSum (1 / 3) b) := by
        rw [hpow_w, natQ_succ, Q.add_mul, Q.one_mul]
        let K := (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1)
        let ra := rhoWeightedSum (1 / 3) a
        let rb := rhoWeightedSum (1 / 3) b
        let ta := talagrandSum (1 / 3) a
        let tb := talagrandSum (1 / 3) b
        let rw_ := natQ w
        let q := (1 / 3 : Q)
        change K * (rw_ * (ra + q * rb) + q * (ta + q * tb + rb)) =
          K * (rw_ * ra + q * ta) + (3 : Q) ^ (d - 1) * ((1 / 3 : Q) ^ (w - 1) * q) *
            ((rw_ * rb + rb) + q * tb)
        have hK : (3 : Q) ^ (d - 1) * ((1 / 3 : Q) ^ (w - 1) * q) = K * q := by
          change (3 : Q) ^ (d - 1) * ((1 / 3 : Q) ^ (w - 1) * q) =
            ((3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1)) * q
          exact (Q.mul_assoc _ _ _).symm
        rw [hK, Q.mul_assoc K q, ← Q.mul_add]
        congr 1
        rw [Q.mul_add, Q.mul_add, Q.mul_add, Q.mul_add, Q.mul_add]
        have h1 : rw_ * (q * rb) = q * (rw_ * rb) := by ac_rfl
        rw [h1]
        ac_rfl
      rw [hpart1, hpart2]
      have hrearr :
          ((natQ w * sumTree a + degWeightedSum a) / natQ (d + 1) +
            (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1) *
              (natQ w * rhoWeightedSum (1 / 3) a + (1 / 3 : Q) * talagrandSum (1 / 3) a)) +
          ((natQ (w + 1) * sumTree b + degWeightedSum b) / natQ (d + 1) +
            (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ ((w + 1) - 1) *
              (natQ (w + 1) * rhoWeightedSum (1 / 3) b +
               (1 / 3 : Q) * talagrandSum (1 / 3) b)) =
          ((natQ w * sumTree a + degWeightedSum a) / natQ (d + 1) +
           (natQ (w + 1) * sumTree b + degWeightedSum b) / natQ (d + 1)) +
          ((3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ (w - 1) *
              (natQ w * rhoWeightedSum (1 / 3) a + (1 / 3 : Q) * talagrandSum (1 / 3) a) +
           (3 : Q) ^ (d - 1) * (1 / 3 : Q) ^ ((w + 1) - 1) *
              (natQ (w + 1) * rhoWeightedSum (1 / 3) b +
               (1 / 3 : Q) * talagrandSum (1 / 3) b)) := by ac_rfl
      rwa [hrearr] at hsum

private theorem unshifted_deg_split {d : Nat} (hd : 1 ≤ d) :
    {n : Nat} → {c : DyadicTree n} → AllNonneg c →
    sumTree c - leafZero c ≤
      degWeightedSum c / natQ (d + 1) +
      (3 : Q) ^ (d - 1) * talagrandSum (1 / 3) c
  | 0, .leaf v, _ => by
      simp only [sumTree, leafZero, degWeightedSum, talagrandSum,
                 Q.sub_self, rat_zero_div, Q.mul_zero, Q.add_zero]
      exact Q.le_refl
  | _ + 1, .branch a b, hab => by
      have hA := unshifted_deg_split hd hab.1
      have hB := shifted_deg_split hd 1 (Nat.le_refl 1) hab.2
      simp only [Nat.sub_self, Q.pow_zero, Q.mul_one, natQ_one, Q.one_mul] at hB
      have hsum := rat_add_le_add hA hB
      simp only [sumTree, leafZero, degWeightedSum, talagrandSum]
      have hL : sumTree a + sumTree b - leafZero a = (sumTree a - leafZero a) + sumTree b := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]; ac_rfl
      have hR1 : (degWeightedSum a + degWeightedSum b + sumTree b) / natQ (d + 1) =
          degWeightedSum a / natQ (d + 1) +
          (sumTree b + degWeightedSum b) / natQ (d + 1) := by
        rw [← rat_add_div]; congr 1; ac_rfl
      have hR2 : (3 : Q) ^ (d - 1) *
            (talagrandSum (1 / 3) a + (1 / 3 : Q) * talagrandSum (1 / 3) b +
             rhoWeightedSum (1 / 3) b) =
          (3 : Q) ^ (d - 1) * talagrandSum (1 / 3) a +
          (3 : Q) ^ (d - 1) * (rhoWeightedSum (1 / 3) b +
            (1 / 3 : Q) * talagrandSum (1 / 3) b) := by
        rw [← Q.mul_add]; congr 1; ac_rfl
      rw [hL, hR1, hR2]
      have hrearr :
          (degWeightedSum a / natQ (d + 1) +
            (3 : Q) ^ (d - 1) * talagrandSum (1 / 3) a) +
          ((sumTree b + degWeightedSum b) / natQ (d + 1) +
            (3 : Q) ^ (d - 1) * (rhoWeightedSum (1 / 3) b +
              (1 / 3 : Q) * talagrandSum (1 / 3) b)) =
          (degWeightedSum a / natQ (d + 1) +
            (sumTree b + degWeightedSum b) / natQ (d + 1)) +
          ((3 : Q) ^ (d - 1) * talagrandSum (1 / 3) a +
            (3 : Q) ^ (d - 1) * (rhoWeightedSum (1 / 3) b +
              (1 / 3 : Q) * talagrandSum (1 / 3) b)) := by ac_rfl
      rwa [hrearr] at hsum

/-- **Theorem 5e (Exact Degree-`d` Variance Split for all `n : Nat`, `d ≥ 1`)**:
    For every function `f : {-1, +1}^n → Q` and every `d ≥ 1`,
    `Var(f) ≤ I[f] / (d + 1) + 3^{d - 1} · ∑_{i=1}^n Stab_{1/3}(D_i f)`. -/
theorem variance_le_deg_split_all_n_d {n d : Nat} (hd : 1 ≤ d) (f : DyadicTree n) :
    variance f ≤
      totalInfluence f / natQ (d + 1) +
      (3 : Q) ^ (d - 1) * sumFin (fun i => stab (1 / 3) (deriv i f)) := by
  have h := unshifted_deg_split hd (sq_allNonneg (fourier f))
  rw [← parseval_all_n f, leafZero_sq, leafZero_fourier,
      ← total_influence_eq_fourier_degree f,
      ← sum_stab_deriv_eq_talagrandSum (1 / 3) f] at h
  exact h

/-- Positive part `max(0, x)` over exact rationals. -/
def posPart (x : Q) : Q := if 0 ≤ x then x else 0

theorem posPart_nonneg (x : Q) : 0 ≤ posPart x := by
  unfold posPart
  split
  · assumption
  · exact Q.le_refl

theorem posPart_le_of_le {x y : Q} (hy : 0 ≤ y) (hxy : x ≤ y) : posPart x ≤ y := by
  unfold posPart
  split
  · exact hxy
  · exact hy

private theorem pow3_mul_pow3_eq_pow9 : (k : Nat) → (3 : Q) ^ k * (3 : Q) ^ k = (9 : Q) ^ k
  | 0 => by rw [Q.pow_zero, Q.pow_zero]; rat_decide
  | k + 1 => by
      rw [Q.pow_succ, Q.pow_succ]
      have hrearr : (3 : Q) ^ k * 3 * ((3 : Q) ^ k * 3) =
          ((3 : Q) ^ k * (3 : Q) ^ k) * (3 * 3) := by ac_rfl
      have h33 : (3 : Q) * 3 = 9 := by rat_decide
      rw [hrearr, pow3_mul_pow3_eq_pow9 k, h33]

/-- **Theorem 5f (Universal Unconditional Polynomial KKL Inequality for all `n : Nat`, `d ≥ 1`)**:
    For every Boolean `f : {-1, +1}^n → {-1, +1}`, every `d ≥ 1`, and every `δ ≥ 0`
    satisfying `∀ i, Inf_i(f) ≤ δ`,
    `(max(0, Var(f) - I[f] / (d + 1)))^2 ≤ 9^{d - 1} · δ · I[f]^2`. -/
theorem kkl_universal_polynomial_bound_all_n_d {n d : Nat} (hd : 1 ≤ d)
    {δ : Q} (hδ : 0 ≤ δ) {f : DyadicTree n} (hf : IsBoolean f)
    (hmax : ∀ i : Fin n, inf i f ≤ δ) :
    posPart (variance f - totalInfluence f / natQ (d + 1)) *
    posPart (variance f - totalInfluence f / natQ (d + 1)) ≤
      (9 : Q) ^ (d - 1) * δ * (totalInfluence f * totalInfluence f) := by
  let T := talagrandSum (1 / 3) (sq (fourier f))
  have hT_nn : 0 ≤ T := talagrandSum_nonneg (by rat_decide) (sq_allNonneg _)
  have h3_nn : (0 : Q) ≤ (3 : Q) ^ (d - 1) := Q.pow_nonneg (by rat_decide)
  have hRHS_nn : 0 ≤ (3 : Q) ^ (d - 1) * T := Q.mul_nonneg h3_nn hT_nn
  have hsplit := variance_le_deg_split_all_n_d hd f
  rw [sum_stab_deriv_eq_talagrandSum (1 / 3) f] at hsplit
  have hsub : variance f - totalInfluence f / natQ (d + 1) ≤
      (3 : Q) ^ (d - 1) * T := by
    have h1 := (Q.add_le_add_right (c := -(totalInfluence f / natQ (d + 1)))).mpr hsplit
    rw [Q.add_comm (totalInfluence f / natQ (d + 1)), Q.add_assoc,
        Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg] at h1
    exact h1
  have hpos_le : posPart (variance f - totalInfluence f / natQ (d + 1)) ≤
      (3 : Q) ^ (d - 1) * T := posPart_le_of_le hRHS_nn hsub
  have hsq1 :
      posPart (variance f - totalInfluence f / natQ (d + 1)) *
      posPart (variance f - totalInfluence f / natQ (d + 1)) ≤
        ((3 : Q) ^ (d - 1) * T) * ((3 : Q) ^ (d - 1) * T) :=
    rat_mul_le_mul hpos_le hpos_le (posPart_nonneg _) hRHS_nn
  have hsq2 : ((3 : Q) ^ (d - 1) * T) * ((3 : Q) ^ (d - 1) * T) =
      (9 : Q) ^ (d - 1) * (T * T) := by
    have hrw : ((3 : Q) ^ (d - 1) * T) * ((3 : Q) ^ (d - 1) * T) =
        ((3 : Q) ^ (d - 1) * (3 : Q) ^ (d - 1)) * (T * T) := by ac_rfl
    rw [hrw, pow3_mul_pow3_eq_pow9]
  rw [hsq2] at hsq1
  have htal := talagrand_l15_squared_bound_all_n hδ hf hmax
  have h9_nn : (0 : Q) ≤ (9 : Q) ^ (d - 1) := Q.pow_nonneg (by rat_decide)
  have hsq3 : (9 : Q) ^ (d - 1) * (T * T) ≤
      (9 : Q) ^ (d - 1) * δ * (totalInfluence f * totalInfluence f) := by
    rw [Q.mul_assoc ((9 : Q) ^ (d - 1)) δ]
    exact rat_mul_le_mul_of_nonneg_left htal h9_nn
  exact Q.le_trans hsq1 hsq3

/-- **Theorem 5g (Direct Polynomial KKL Inequality in the Low-Influence Regime)**:
    Whenever `I[f] ≤ (d + 1) · Var(f)` and `∀ i, Inf_i(f) ≤ δ`,
    `(Var(f) - I[f] / (d + 1))^2 ≤ 9^{d - 1} · δ · I[f]^2`. -/
theorem kkl_polynomial_bound_of_low_influence {n d : Nat} (hd : 1 ≤ d)
    {δ : Q} (hδ : 0 ≤ δ) {f : DyadicTree n} (hf : IsBoolean f)
    (hmax : ∀ i : Fin n, inf i f ≤ δ)
    (hlow : totalInfluence f ≤ natQ (d + 1) * variance f) :
    (variance f - totalInfluence f / natQ (d + 1)) *
    (variance f - totalInfluence f / natQ (d + 1)) ≤
      (9 : Q) ^ (d - 1) * δ * (totalInfluence f * totalInfluence f) := by
  have hd1_pos : (0 : Q) < natQ (d + 1) := natQ_pos (by omega)
  have hdiv : totalInfluence f / natQ (d + 1) ≤ variance f := by
    have h := rat_div_le_div_of_pos hlow hd1_pos
    rw [Q.mul_comm, Q.mul_div_cancel (Q.ne_of_gt hd1_pos)] at h
    exact h
  have hnn : 0 ≤ variance f - totalInfluence f / natQ (d + 1) := by
    have h := (Q.add_le_add_right (c := -(totalInfluence f / natQ (d + 1)))).mpr hdiv
    rwa [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at h
  have hpoly := kkl_universal_polynomial_bound_all_n_d hd hδ hf hmax
  unfold posPart at hpoly
  simp only [hnn, ↓reduceIte] at hpoly
  exact hpoly

/-- **Theorem 5h (Universal Talagrand–KKL Total Influence Lower Bound for all `n : Nat`, `d ≥ 1`)**:
    For every Boolean `f : {-1, +1}^n → {-1, +1}`, every `d ≥ 1`, and every `δ ≥ 0`
    with `∀ i, Inf_i(f) ≤ δ`:
    if `9^{d - 1} · (d + 1)^2 · δ ≤ 1`, then `((d + 1) / 2) · Var(f) ≤ I[f]`. -/
theorem talagrand_kkl_total_influence_lower_bound_all_n_d {n d : Nat} (hd : 1 ≤ d)
    {δ : Q} (hδ : 0 ≤ δ) {f : DyadicTree n} (hf : IsBoolean f)
    (hmax : ∀ i : Fin n, inf i f ≤ δ)
    (hsmall : (9 : Q) ^ (d - 1) * (natQ (d + 1) * natQ (d + 1)) * δ ≤ 1) :
    (natQ (d + 1) / 2) * variance f ≤ totalInfluence f := by
  let D := natQ (d + 1)
  let V := variance f
  let I := totalInfluence f
  change (D / 2) * V ≤ I
  have hD_pos : 0 < D := natQ_pos (by omega)
  have hI_nn : 0 ≤ I := totalInfluence_nonneg f
  have h2I : D * V ≤ 2 * I := by
    rcases Decidable.em (D * V ≤ I) with hcase | hcase
    · have hI2 : I ≤ 2 * I := by
        have h := rat_mul_le_mul_of_nonneg_right (show (1 : Q) ≤ 2 by rat_decide) hI_nn
        rwa [Q.one_mul] at h
      exact Q.le_trans hcase hI2
    · have hlt : I < D * V := Q.not_le.mp hcase
      have hlow : I ≤ D * V := Q.le_of_lt hlt
      have hpoly := kkl_polynomial_bound_of_low_influence hd hδ hf hmax hlow
      have hD2_nn : 0 ≤ D * D := rat_sq_nonneg D
      have hmul := rat_mul_le_mul_of_nonneg_left hpoly hD2_nn
      have hL : (D * D) * ((V - I / D) * (V - I / D)) = (D * V - I) * (D * V - I) := by
        have hstep : D * (V - I / D) = D * V - I := by
          rw [rat_mul_sub, Q.mul_comm D (I / D), Q.div_mul_cancel (Q.ne_of_gt hD_pos)]
        have hrw : (D * D) * ((V - I / D) * (V - I / D)) =
            (D * (V - I / D)) * (D * (V - I / D)) := by ac_rfl
        rw [hrw, hstep]
      have hR : (D * D) * ((9 : Q) ^ (d - 1) * δ * (I * I)) =
          ((9 : Q) ^ (d - 1) * (D * D) * δ) * (I * I) := by ac_rfl
      rw [hL, hR] at hmul
      have hI2_le : ((9 : Q) ^ (d - 1) * (D * D) * δ) * (I * I) ≤ I * I := by
        have h1 := rat_mul_le_mul_of_nonneg_right hsmall (rat_sq_nonneg I)
        rwa [Q.one_mul] at h1
      have hsq : (D * V - I) * (D * V - I) ≤ I * I := Q.le_trans hmul hI2_le
      have hDVmI_nn : 0 ≤ D * V - I := by
        have h1 := (Q.add_le_add_right (c := -I)).mpr hlow
        rwa [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at h1
      have hlin : D * V - I ≤ I := rat_le_of_sq_le_sq hDVmI_nn hI_nn hsq
      have hadd := (Q.add_le_add_right (c := I)).mpr hlin
      rw [Q.sub_add_cancel] at hadd
      have h2x : I + I = 2 * I := by
        have h11 : (1 : Q) + 1 = 2 := by rat_decide
        rw [← h11, Q.add_mul, Q.one_mul]
      rwa [h2x] at hadd
  have hdiv := rat_div_le_div_of_pos h2I (show (0 : Q) < 2 by rat_decide)
  rw [Q.mul_comm (2 : Q) I, Q.mul_div_cancel (by rat_decide)] at hdiv
  have hLdiv : (D * V) / 2 = (D / 2) * V := by
    rw [Q.div_def, Q.div_def]; ac_rfl
  rwa [hLdiv] at hdiv

/-! ## Explicit Maximum Coordinate Influence Lower Bound (Classical KKL Form) -/

/-- Exact rational minimum of two rationals. -/
def ratMin (a b : Q) : Q := if a ≤ b then a else b

/-- Exact rational maximum of two rationals. -/
def ratMax (a b : Q) : Q := if a ≤ b then b else a

theorem ratMax_ge_left (a b : Q) : a ≤ ratMax a b := by
  unfold ratMax; split
  · assumption
  · exact Q.le_refl

theorem ratMax_ge_right (a b : Q) : b ≤ ratMax a b := by
  unfold ratMax; split
  · exact Q.le_refl
  · exact Q.le_of_lt (Q.not_le.mp ‹_›)

theorem ratMin_le_left (a b : Q) : ratMin a b ≤ a := by
  unfold ratMin; split
  · exact Q.le_refl
  · exact Q.le_of_lt (Q.not_le.mp ‹_›)

theorem ratMin_le_right (a b : Q) : ratMin a b ≤ b := by
  unfold ratMin; split
  · assumption
  · exact Q.le_refl

/-- Maximum coordinate value over `Fin n` (returns `0` when `n = 0`). -/
def maxFin : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => 0
  | _ + 1, v => ratMax (v ⟨0, Nat.zero_lt_succ _⟩) (maxFin (fun j => v j.succ))

theorem le_maxFin : {n : Nat} → (v : Fin n → Q) → (i : Fin n) → v i ≤ maxFin v
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => ratMax_ge_left _ _
  | _ + 1, v, ⟨k + 1, hk⟩ =>
      Q.le_trans (le_maxFin (fun j => v j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
        (ratMax_ge_right _ _)

theorem maxFin_nonneg : {n : Nat} → {v : Fin n → Q} → (∀ i, 0 ≤ v i) → 0 ≤ maxFin v
  | 0, _, _ => Q.le_refl
  | _ + 1, _, hv =>
      Q.le_trans (hv ⟨0, Nat.zero_lt_succ _⟩) (ratMax_ge_left _ _)

/-- Maximum coordinate influence `max_{i ∈ Fin n} Inf_i(f)`. -/
def maxInf {n : Nat} (f : DyadicTree n) : Q :=
  maxFin (fun i => inf i f)

theorem inf_le_maxInf {n : Nat} (i : Fin n) (f : DyadicTree n) : inf i f ≤ maxInf f :=
  le_maxFin (fun j => inf j f) i

theorem maxInf_nonneg {n : Nat} (f : DyadicTree n) : 0 ≤ maxInf f :=
  maxFin_nonneg (fun i => inf_nonneg i f)

theorem totalInfluence_le_n_mul_maxInf {n : Nat} (f : DyadicTree n) :
    totalInfluence f ≤ natQ n * maxInf f := by
  rw [← sum_inf_eq_totalInfluence, ← sumFin_const (maxInf f) n]
  exact sumFin_le_sumFin (fun i => inf_le_maxInf i f)

/-- **Theorem 5i (Explicit Universal KKL Maximum Influence Lower Bound for all `n ≥ 1`, `d ≥ 1`)**:
    For every Boolean `f : {-1, +1}^n → {-1, +1}`, every `n ≥ 1`, and every `d ≥ 1`:
    `min(1 / (9^{d - 1} · (d + 1)^2), ((d + 1) / (2 * n)) · Var(f)) ≤ maxInf f`.
    Setting `d = ⌊(1/2) log_9(n)⌋` yields the classical KKL bound `Ω(Var(f) · (log n) / n)`. -/
theorem kkl_max_influence_lower_bound_all_n_d {n d : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {f : DyadicTree n} (hf : IsBoolean f) :
    ratMin ((1 : Q) / ((9 : Q) ^ (d - 1) * (natQ (d + 1) * natQ (d + 1))))
           ((natQ (d + 1) / (2 * natQ n)) * variance f) ≤
      maxInf f := by
  let D := natQ (d + 1)
  let K := (9 : Q) ^ (d - 1) * (D * D)
  let δ := maxInf f
  change ratMin ((1 : Q) / K) ((D / (2 * natQ n)) * variance f) ≤ δ
  have hD_pos : 0 < D := natQ_pos (by omega)
  have h9_pos : (0 : Q) < (9 : Q) ^ (d - 1) := Q.pow_pos (by rat_decide)
  have hK_pos : 0 < K := Q.mul_pos h9_pos (Q.mul_pos hD_pos hD_pos)
  have hn_pos : (0 : Q) < natQ n := natQ_pos hn
  rcases Decidable.em (K * δ ≤ 1) with hsmall | hsmall
  · have htal :=
      talagrand_kkl_total_influence_lower_bound_all_n_d hd (maxInf_nonneg f) hf
        (fun i => inf_le_maxInf i f) hsmall
    have hI_le : totalInfluence f ≤ natQ n * δ := totalInfluence_le_n_mul_maxInf f
    have hchain : (D / 2) * variance f ≤ natQ n * δ := Q.le_trans htal hI_le
    have hdiv := rat_div_le_div_of_pos hchain hn_pos
    rw [Q.mul_comm (natQ n) δ, Q.mul_div_cancel (Q.ne_of_gt hn_pos)] at hdiv
    have hL : ((D / 2) * variance f) / natQ n = (D / (2 * natQ n)) * variance f := by
      rw [Q.div_def, Q.div_def, Q.div_def, rat_mul_inv]
      ac_rfl
    rw [hL] at hdiv
    exact Q.le_trans (ratMin_le_right _ _) hdiv
  · have hgt : 1 < K * δ := Q.not_le.mp hsmall
    have hge : 1 ≤ K * δ := Q.le_of_lt hgt
    have hdiv := rat_div_le_div_of_pos hge hK_pos
    rw [Q.mul_comm K δ, Q.mul_div_cancel (Q.ne_of_gt hK_pos)] at hdiv
    exact Q.le_trans (ratMin_le_left _ _) hdiv

/-! ## Formal Sharpness & Structural Witnesses (`dictator`, `maj3`, `parity3`, `tribes4`) -/

/-- 4-variable 2×2 Tribes Boolean function `((x_1 ∧ x_2) ∨ (x_3 ∧ x_4))` in `{-1, +1}`:
    `+1` iff `(x_1 = +1 ∧ x_2 = +1) ∨ (x_3 = +1 ∧ x_4 = +1)`, else `-1`. -/
def tribes4 : DyadicTree 4 :=
  .branch
    (.branch
      (.branch (.branch (.leaf 1) (.leaf 1)) (.branch (.leaf 1) (.leaf 1)))
      (.branch (.branch (.leaf 1) (.leaf (-1))) (.branch (.leaf (-1)) (.leaf (-1)))))
    (.branch
      (.branch (.branch (.leaf 1) (.leaf (-1))) (.branch (.leaf (-1)) (.leaf (-1))))
      (.branch (.branch (.leaf 1) (.leaf (-1))) (.branch (.leaf (-1)) (.leaf (-1)))))

theorem tribes4_isBoolean : IsBoolean tribes4 := by
  unfold tribes4
  refine ⟨⟨⟨⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inl rfl, Or.inl rfl⟩⟩,
           ⟨⟨Or.inl rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inr rfl⟩⟩⟩,
          ⟨⟨⟨Or.inl rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inr rfl⟩⟩,
           ⟨⟨Or.inl rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inr rfl⟩⟩⟩⟩

/-- Exact dictator KKL witness (`n = 3`, coordinate `0`):
    attains `Stab_{1/3}(D_0 f)^2 = Inf_0(f)^3 = 1` with equality. -/
theorem kkl_witness_dictator3 :
    let d0 := dictator (n := 3) ⟨0, by omega⟩ true
    variance d0 = 1 ∧
    totalInfluence d0 = 1 ∧
    maxInf d0 = 1 ∧
    inf ⟨0, by omega⟩ d0 = 1 ∧
    stab (1 / 3) (deriv ⟨0, by omega⟩ d0) = 1 ∧
    stab (1 / 3) (deriv ⟨0, by omega⟩ d0) * stab (1 / 3) (deriv ⟨0, by omega⟩ d0) =
      inf ⟨0, by omega⟩ d0 * inf ⟨0, by omega⟩ d0 * inf ⟨0, by omega⟩ d0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [dictator, const, variance, totalInfluence, maxInf, maxFin, ratMax,
                inf, deriv, stab, noiseOp, half, smul, add, sub, mul, sq, E, Fin.succ];
     rat_decide)

/-- Exact 3-voter Majority KKL witness:
    `Var = 1`, `I = 3/2`, `Inf_i = 1/2`, `maxInf = 1/2`, `Stab_{1/3}(D_i Maj_3) = 5/18`,
    `talagrandSum(1/3) = 5/6`. -/
theorem kkl_witness_maj3 :
    variance maj3 = 1 ∧
    totalInfluence maj3 = 3 / 2 ∧
    maxInf maj3 = 1 / 2 ∧
    stab (1 / 3) (deriv ⟨0, by omega⟩ maj3) = 5 / 18 ∧
    talagrandSum (1 / 3) (sq (fourier maj3)) = 5 / 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [maj3, variance, totalInfluence, maxInf, maxFin, ratMax,
                inf, deriv, stab, noiseOp, talagrandSum, rhoWeightedSum,
                fourier, half, smul, add, sub, mul, sq, E, Fin.succ];
     rat_decide)

/-- Exact 3-voter Parity KKL witness:
    `Var = 1`, `I = 3`, `Inf_i = 1`, `maxInf = 1`, `Stab_{1/3}(D_i χ_3) = 1/9`,
    `talagrandSum(1/3) = 1/3`. -/
theorem kkl_witness_parity3 :
    variance parity3 = 1 ∧
    totalInfluence parity3 = 3 ∧
    maxInf parity3 = 1 ∧
    stab (1 / 3) (deriv ⟨0, by omega⟩ parity3) = 1 / 9 ∧
    talagrandSum (1 / 3) (sq (fourier parity3)) = 1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [parity3, chi, neg, variance, totalInfluence, maxInf, maxFin, ratMax,
                inf, deriv, stab, noiseOp, talagrandSum, rhoWeightedSum,
                fourier, half, smul, add, sub, mul, sq, E, Fin.succ];
     rat_decide)

/-- Exact 4-variable Tribes (2×2) KKL witness:
    `E = -1/8`, `Var = 63/64`, `I = 3/2`, `Inf_i = 3/8` (symmetric), `maxInf = 3/8`,
    `talagrandSum(1/3) = 22/27`. -/
theorem kkl_witness_tribes4 :
    E tribes4 = -1 / 8 ∧
    variance tribes4 = 63 / 64 ∧
    totalInfluence tribes4 = 3 / 2 ∧
    maxInf tribes4 = 3 / 8 ∧
    inf ⟨0, by omega⟩ tribes4 = 3 / 8 ∧
    talagrandSum (1 / 3) (sq (fourier tribes4)) = 22 / 27 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [tribes4, variance, totalInfluence, maxInf, maxFin, ratMax,
                inf, deriv, talagrandSum, rhoWeightedSum,
                fourier, half, smul, add, sub, mul, sq, E, Fin.succ];
     rat_decide)

end HypercontractivityArrow
