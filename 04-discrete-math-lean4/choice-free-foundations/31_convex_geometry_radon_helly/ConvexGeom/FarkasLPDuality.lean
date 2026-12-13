/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ConvexGeom/FarkasLPDuality.lean
  Universal Exact Rational LP Weak & Strong Duality,
  Complementary Slackness, Complete Constructive Farkas Lemma (via Fourier-Motzkin),
  and Constructive Hyperplane Separation for Finite Convex Hulls over Q^d.
  Init-only Lean 4.34.1: zero Mathlib, zero Real, zero Classical.choice, zero sorry.
-/
import ConvexGeom.Caratheodory

namespace ConvexGeom

instance : Std.Associative (· + · : Q → Q → Q) := ⟨Q.add_assoc⟩
instance : Std.Commutative (· + · : Q → Q → Q) := ⟨Q.add_comm⟩

-- ============================================================================
-- PART 1: Universal Exact Rational LP Weak Duality & Complementary Slackness
-- ============================================================================

/-- **Universal Exact Rational LP Weak Duality (Standard Form, ALL `m n : Nat`)**:
    If `x ≥ 0`, `A x ≤ b`, `y ≥ 0`, and `A^T y ≥ c`, then `c · x ≤ b · y`. -/
theorem lp_weak_duality_all_mn (m n : Nat)
    (A : Fin m → Fin n → Q) (b : Fin m → Q) (c : Fin n → Q)
    (x : Fin n → Q) (y : Fin m → Q)
    (hx_nonneg : ∀ j : Fin n, 0 ≤ x j)
    (hx_feas : ∀ i : Fin m, Q.sumFin (fun j => A i j * x j) ≤ b i)
    (hy_nonneg : ∀ i : Fin m, 0 ≤ y i)
    (hy_feas : ∀ j : Fin n, c j ≤ Q.sumFin (fun i => y i * A i j)) :
    Vec.vDot c x ≤ Vec.vDot b y := by
  have h1 : Vec.vDot c x ≤ Q.sumFin (fun j => Q.sumFin (fun i => y i * A i j) * x j) := by
    unfold Vec.vDot
    exact Q.sumFin_le_sumFin (fun j => Q.mul_le_mul_of_nonneg_right (hy_feas j) (hx_nonneg j))
  have hswap : Q.sumFin (fun j => Q.sumFin (fun i => y i * A i j) * x j) =
               Q.sumFin (fun i => y i * Q.sumFin (fun j => A i j * x j)) := by
    have hl : Q.sumFin (fun j => Q.sumFin (fun i => y i * A i j) * x j) =
              Q.sumFin (fun j => Q.sumFin (fun i => y i * (A i j * x j))) := by
      apply Q.sumFin_congr
      intro j
      rw [← Q.sumFin_mul_const]
      exact Q.sumFin_congr (fun i => Q.mul_assoc (y i) (A i j) (x j))
    rw [hl, Q.sumFin_comm]
    exact Q.sumFin_congr (fun i => Q.sumFin_const_mul (y i) (fun j => A i j * x j))
  have h2 : Q.sumFin (fun i => y i * Q.sumFin (fun j => A i j * x j)) ≤ Vec.vDot b y := by
    unfold Vec.vDot
    refine Q.sumFin_le_sumFin (fun i => ?_)
    rw [Q.mul_comm (b i) (y i)]
    exact Q.mul_le_mul_of_nonneg_left (hx_feas i) (hy_nonneg i)
  exact Q.le_trans h1 (hswap ▸ h2)

/-- **Universal Exact Rational LP Weak Duality (Equality Form, ALL `m n : Nat`)**:
    If `x ≥ 0`, `A x = b`, and `A^T y ≥ c` (for unrestricted `y`), then `c · x ≤ b · y`. -/
theorem lp_weak_duality_eq_form_all_mn (m n : Nat)
    (A : Fin m → Fin n → Q) (b : Fin m → Q) (c : Fin n → Q)
    (x : Fin n → Q) (y : Fin m → Q)
    (hx_nonneg : ∀ j : Fin n, 0 ≤ x j)
    (hx_eq : ∀ i : Fin m, Q.sumFin (fun j => A i j * x j) = b i)
    (hy_feas : ∀ j : Fin n, c j ≤ Q.sumFin (fun i => y i * A i j)) :
    Vec.vDot c x ≤ Vec.vDot b y := by
  have h1 : Vec.vDot c x ≤ Q.sumFin (fun j => Q.sumFin (fun i => y i * A i j) * x j) := by
    unfold Vec.vDot
    exact Q.sumFin_le_sumFin (fun j => Q.mul_le_mul_of_nonneg_right (hy_feas j) (hx_nonneg j))
  have hswap : Q.sumFin (fun j => Q.sumFin (fun i => y i * A i j) * x j) = Vec.vDot b y := by
    have hl : Q.sumFin (fun j => Q.sumFin (fun i => y i * A i j) * x j) =
              Q.sumFin (fun j => Q.sumFin (fun i => y i * (A i j * x j))) := by
      apply Q.sumFin_congr
      intro j
      rw [← Q.sumFin_mul_const]
      exact Q.sumFin_congr (fun i => Q.mul_assoc (y i) (A i j) (x j))
    rw [hl, Q.sumFin_comm]
    unfold Vec.vDot
    apply Q.sumFin_congr
    intro i
    rw [Q.sumFin_const_mul, hx_eq i, Q.mul_comm]
  exact hswap ▸ h1

/-- **LP Complementary Slackness Optimality Theorem (ALL `m n : Nat`)**:
    Primal-dual feasible `(x, y)` satisfying complementary slackness have equal objective
    values `c · x = b · y` and are globally optimal over all feasible solutions. -/
theorem lp_complementary_slackness_optimal (m n : Nat)
    (A : Fin m → Fin n → Q) (b : Fin m → Q) (c : Fin n → Q)
    (x : Fin n → Q) (y : Fin m → Q)
    (hx_nonneg : ∀ j : Fin n, 0 ≤ x j)
    (hx_feas : ∀ i : Fin m, Q.sumFin (fun j => A i j * x j) ≤ b i)
    (hy_nonneg : ∀ i : Fin m, 0 ≤ y i)
    (hy_feas : ∀ j : Fin n, c j ≤ Q.sumFin (fun i => y i * A i j))
    (hcs_p : ∀ i : Fin m, y i * (b i - Q.sumFin (fun j => A i j * x j)) = 0)
    (hcs_d : ∀ j : Fin n, (Q.sumFin (fun i => y i * A i j) - c j) * x j = 0) :
    Vec.vDot c x = Vec.vDot b y ∧
    (∀ x' : Fin n → Q, (∀ j, 0 ≤ x' j) → (∀ i, Q.sumFin (fun j => A i j * x' j) ≤ b i) →
      Vec.vDot c x' ≤ Vec.vDot c x) ∧
    (∀ y' : Fin m → Q, (∀ i, 0 ≤ y' i) → (∀ j, c j ≤ Q.sumFin (fun i => y' i * A i j)) →
      Vec.vDot b y ≤ Vec.vDot b y') := by
  have heq_cx : Vec.vDot c x = Q.sumFin (fun j => Q.sumFin (fun i => y i * A i j) * x j) := by
    unfold Vec.vDot
    apply Q.sumFin_congr
    intro j
    have h := hcs_d j
    rw [Q.sub_mul] at h
    have h1 := congrArg (· + c j * x j) h
    simpa only [Q.sub_add_cancel, Q.zero_add] using h1.symm
  have hswap : Q.sumFin (fun j => Q.sumFin (fun i => y i * A i j) * x j) =
               Q.sumFin (fun i => y i * Q.sumFin (fun j => A i j * x j)) := by
    have hl : Q.sumFin (fun j => Q.sumFin (fun i => y i * A i j) * x j) =
              Q.sumFin (fun j => Q.sumFin (fun i => y i * (A i j * x j))) := by
      apply Q.sumFin_congr
      intro j
      rw [← Q.sumFin_mul_const]
      exact Q.sumFin_congr (fun i => Q.mul_assoc (y i) (A i j) (x j))
    rw [hl, Q.sumFin_comm]
    exact Q.sumFin_congr (fun i => Q.sumFin_const_mul (y i) (fun j => A i j * x j))
  have heq_by : Q.sumFin (fun i => y i * Q.sumFin (fun j => A i j * x j)) = Vec.vDot b y := by
    unfold Vec.vDot
    apply Q.sumFin_congr
    intro i
    have h := hcs_p i
    rw [Q.mul_sub] at h
    have h1 := congrArg (· + y i * Q.sumFin (fun j => A i j * x j)) h
    rw [Q.sub_add_cancel, Q.zero_add, Q.mul_comm (y i) (b i)] at h1
    exact h1.symm
  have hval : Vec.vDot c x = Vec.vDot b y := heq_cx.trans (hswap.trans heq_by)
  refine ⟨hval, ?_, ?_⟩
  · intro x' hx'1 hx'2
    rw [hval]
    exact lp_weak_duality_all_mn m n A b c x' y hx'1 hx'2 hy_nonneg hy_feas
  · intro y' hy'1 hy'2
    rw [← hval]
    exact lp_weak_duality_all_mn m n A b c x y' hx_nonneg hx_feas hy'1 hy'2

-- ============================================================================
-- PART 2: Exact Rational Farkas Infeasibility Soundness (ALL m, n)
-- ============================================================================

/-- **Farkas Infeasibility Soundness (Inequality Form `A x ≤ b`, ALL `m n : Nat`)**:
    A nonnegative vector `y` with `y^T A = 0` and `y · b < 0` certifies that `A x ≤ b` has no solution. -/
theorem farkas_ineq_soundness_all_mn (m n : Nat)
    (A : Fin m → Fin n → Q) (b : Fin m → Q)
    (y : Fin m → Q)
    (hy_nonneg : ∀ i : Fin m, 0 ≤ y i)
    (hy_zero : ∀ j : Fin n, Q.sumFin (fun i => y i * A i j) = 0)
    (hy_neg : Q.sumFin (fun i => y i * b i) < 0) :
    ¬ ∃ x : Fin n → Q, ∀ i : Fin m, Q.sumFin (fun j => A i j * x j) ≤ b i := by
  intro ⟨x, hx⟩
  have hle : Q.sumFin (fun i => y i * Q.sumFin (fun j => A i j * x j)) ≤
             Q.sumFin (fun i => y i * b i) :=
    Q.sumFin_le_sumFin (fun i => Q.mul_le_mul_of_nonneg_left (hx i) (hy_nonneg i))
  have hlhs : Q.sumFin (fun i => y i * Q.sumFin (fun j => A i j * x j)) = 0 := by
    have h1 : Q.sumFin (fun i => y i * Q.sumFin (fun j => A i j * x j)) =
              Q.sumFin (fun i => Q.sumFin (fun j => (y i * A i j) * x j)) := by
      apply Q.sumFin_congr
      intro i
      rw [← Q.sumFin_const_mul]
      exact Q.sumFin_congr (fun j => (Q.mul_assoc (y i) (A i j) (x j)).symm)
    rw [h1, Q.sumFin_comm]
    have h2 : Q.sumFin (fun j => Q.sumFin (fun i => (y i * A i j) * x j)) =
              Q.sumFin (fun _ : Fin n => (0 : Q)) := by
      apply Q.sumFin_congr
      intro j
      rw [Q.sumFin_mul_const, hy_zero j, Q.zero_mul]
    rw [h2, Q.sumFin_zero]
  rw [hlhs] at hle
  exact (Q.not_lt.mpr hle) hy_neg

/-- **Farkas Infeasibility Soundness (Equality Form `A x = b, x ≥ 0`, ALL `m n : Nat`)**. -/
theorem farkas_eq_soundness_all_mn (m n : Nat)
    (A : Fin m → Fin n → Q) (b : Fin m → Q)
    (y : Fin m → Q)
    (hy_ge : ∀ j : Fin n, 0 ≤ Q.sumFin (fun i => y i * A i j))
    (hy_neg : Q.sumFin (fun i => y i * b i) < 0) :
    ¬ ∃ x : Fin n → Q, (∀ j : Fin n, 0 ≤ x j) ∧ ∀ i : Fin m, Q.sumFin (fun j => A i j * x j) = b i := by
  intro ⟨x, hx0, hxeq⟩
  have hwd := lp_weak_duality_eq_form_all_mn m n A b (fun _ => 0) x y hx0 hxeq hy_ge
  have h0 : Vec.vDot (fun _ : Fin n => (0 : Q)) x = 0 := by
    unfold Vec.vDot
    have hc : Q.sumFin (fun j : Fin n => (0 : Q) * x j) = Q.sumFin (fun _ : Fin n => (0 : Q)) :=
      Q.sumFin_congr (fun j => Q.zero_mul (x j))
    rw [hc, Q.sumFin_zero]
  rw [h0] at hwd
  have hdot : Vec.vDot b y = Q.sumFin (fun i => y i * b i) := by
    unfold Vec.vDot
    exact Q.sumFin_congr (fun i => Q.mul_comm (b i) (y i))
  rw [hdot] at hwd
  exact (Q.not_lt.mpr hwd) hy_neg

/-- **Strict Separating Hyperplane Soundness**:
    If `a · p_i ≤ β` for all `i` and `β < a · x`, then `x ∉ conv_Q(p)`. -/
theorem separating_hyperplane_not_in_convHull {m d : Nat} (p : Fin m → Vec d) (x : Vec d)
    (a : Vec d) (β : Q)
    (hsep : ∀ i : Fin m, Vec.vDot a (p i) ≤ β)
    (hgt : β < Vec.vDot a x) :
    ¬ InConvHull p x := by
  intro hx
  have hle : Vec.vDot a x ≤ β :=
    inConvHull_subset_of_isConvex (isConvex_halfspace_le a β) p hsep hx
  exact (Q.not_lt.mpr hle) hgt

-- ============================================================================
-- PART 3: Complete Constructive Rational Farkas Lemma via Fourier-Motzkin
-- ============================================================================

/-- Index flattening `Fin m1 × Fin m2 → Fin (m1 * m2)`. -/
def finPair {m1 m2 : Nat} (i : Fin m1) (k : Fin m2) : Fin (m1 * m2) :=
  ⟨i.val * m2 + k.val, by
    have h1 : i.val + 1 ≤ m1 := i.isLt
    have h2 : (i.val + 1) * m2 ≤ m1 * m2 := Nat.mul_le_mul_right m2 h1
    have h3 : (i.val + 1) * m2 = i.val * m2 + m2 := by rw [Nat.add_mul, Nat.one_mul]
    have h4 : k.val < m2 := k.isLt
    omega⟩

private theorem sumFin_cast {a b : Nat} (hab : a = b) (f : Fin a → Q) :
    Q.sumFin f = Q.sumFin (fun idx : Fin b => f ⟨idx.val, hab ▸ idx.isLt⟩) := by
  subst hab
  exact Q.sumFin_congr (fun _ => rfl)

private theorem sumFin_flatten {m1 m2 : Nat} (g : Fin (m1 * m2) → Q) :
    Q.sumFin g = Q.sumFin (fun i : Fin m1 => Q.sumFin (fun k : Fin m2 => g (finPair i k))) := by
  induction m1 with
  | zero =>
    rw [sumFin_cast (Nat.zero_mul m2) g]
    rfl
  | succ m1 ih =>
    have hmul : (m1 + 1) * m2 = m1 * m2 + m2 := by rw [Nat.add_mul, Nat.one_mul]
    rw [sumFin_cast hmul g, Q.sumFin_add_split, Q.sumFin_succ_last]
    congr 1
    rw [ih (fun idx : Fin (m1 * m2) =>
      g ⟨(Fin.castAdd m2 idx).val, Nat.lt_of_lt_of_eq (Fin.castAdd m2 idx).isLt hmul.symm⟩)]
    apply Q.sumFin_congr
    intro i
    apply Q.sumFin_congr
    intro k
    rfl

/-- Constructive argmax of `r k / a k` over all indices with `a k < 0`. -/
private theorem fin_argmax_ratio_neg :
    ∀ {m : Nat} (r a : Fin m → Q), (∃ k : Fin m, a k < 0) →
      ∃ k0 : Fin m, a k0 < 0 ∧ ∀ k : Fin m, a k < 0 → r k / a k ≤ r k0 / a k0 := by
  intro m
  induction m with
  | zero =>
    intro _ _ ⟨k, _⟩
    exact k.elim0
  | succ m ih =>
    intro r a hex
    rcases Q.fin_exists_neg_or_all_nonneg (fun k : Fin m => a k.castSucc) with hinit | hall_ge
    · rcases ih (fun k => r k.castSucc) (fun k => a k.castSucc) hinit with ⟨k0, hk0_neg, hk0_max⟩
      by_cases hlast : a (Fin.last m) < 0
      · by_cases hcmp : r k0.castSucc / a k0.castSucc ≤ r (Fin.last m) / a (Fin.last m)
        · refine ⟨Fin.last m, hlast, ?_⟩
          intro k hk
          exact Q.finLastCases (fun _ => Q.le_refl _) (fun k' hk' => Q.le_trans (hk0_max k' hk') hcmp) k hk
        · refine ⟨k0.castSucc, hk0_neg, ?_⟩
          intro k hk
          exact Q.finLastCases (fun _ => Q.le_of_lt (Q.not_le.mp hcmp)) (fun k' hk' => hk0_max k' hk') k hk
      · refine ⟨k0.castSucc, hk0_neg, ?_⟩
        intro k hk
        exact Q.finLastCases (fun hl => False.elim (hlast hl)) (fun k' hk' => hk0_max k' hk') k hk
    · rcases hex with ⟨k, hk⟩
      have hlast : a (Fin.last m) < 0 :=
        Q.finLastCases (fun hl => hl) (fun k' hk' => False.elim ((Q.not_lt.mpr (hall_ge k')) hk')) k hk
      refine ⟨Fin.last m, hlast, ?_⟩
      intro j hj
      exact Q.finLastCases (fun _ => Q.le_refl _)
        (fun j' hj' => False.elim ((Q.not_lt.mpr (hall_ge j')) hj')) j hj

/-- One-variable feasibility lifting step for Fourier-Motzkin elimination. -/
private theorem fm_exists_scalar {m : Nat} (a r : Fin m → Q)
    (hpair : ∀ i k : Fin m, 0 < a i → a k < 0 → (-a k) * (-r i) + a i * (-r k) ≤ 0) :
    ∃ t : Q, ∀ i : Fin m, a i ≠ 0 → a i * t ≤ r i := by
  have hratio : ∀ i k : Fin m, 0 < a i → a k < 0 → r k / a k ≤ r i / a i := by
    intro i k hai hak
    have hp := hpair i k hai hak
    have h1 : a k * r i - a i * r k ≤ 0 := by
      have heq : (-a k) * (-r i) + a i * (-r k) = a k * r i - a i * r k := by
        rw [Q.neg_mul_neg, Q.mul_neg, ← Q.sub_eq_add_neg]
      rwa [heq] at hp
    have h2 : a k * r i ≤ a i * r k := by
      have hsub := Q.neg_nonneg.mpr h1
      rw [Q.neg_sub] at hsub
      exact Q.sub_nonneg.mp hsub
    -- Divide by a i > 0 and (-a k) > 0:
    have hdiv1 : (r k / a k) * a i ≤ r i := by
      rw [Q.mul_comm (r k / a k) (a i)]
      have h3 : (a i * r k) / a k ≤ r i := by
        refine (Q.div_le_iff_neg hak).mpr ?_
        rwa [Q.mul_comm (r i) (a k)]
      rwa [Q.mul_div_assoc] at h3
    exact (Q.le_div_iff hai).mpr hdiv1
  rcases Q.fin_exists_neg_or_all_nonneg a with hneg | hall_nonneg
  · rcases fin_argmax_ratio_neg r a hneg with ⟨k0, hk0_neg, hk0_max⟩
    refine ⟨r k0 / a k0, ?_⟩
    intro i hai_ne
    rcases Q.lt_trichotomy (a i) 0 with hai_neg | hai_zero | hai_pos
    · have hle := hk0_max i hai_neg
      have hmul := (Q.div_le_iff_neg hai_neg).mp hle
      rwa [Q.mul_comm (a i)]
    · exact False.elim (hai_ne hai_zero)
    · have hle := hratio i k0 hai_pos hk0_neg
      have hmul := (Q.le_div_iff hai_pos).mp hle
      rwa [Q.mul_comm (a i)]
  · -- All a_i ≥ 0; check if any a_i > 0
    have hex_pos : (∃ i : Fin m, 0 < a i) ∨ (∀ i : Fin m, a i ≤ 0) := by
      have h : ∀ {p : Nat} (g : Fin p → Q), (∃ i, 0 < g i) ∨ (∀ i, g i ≤ 0) := by
        intro p
        induction p with
        | zero => intro _; exact Or.inr (fun i => i.elim0)
        | succ p ihp =>
          intro g
          by_cases hl : 0 < g (Fin.last p)
          · exact Or.inl ⟨Fin.last p, hl⟩
          · rcases ihp (fun i => g i.castSucc) with ⟨i, hi⟩ | hall
            · exact Or.inl ⟨i.castSucc, hi⟩
            · exact Or.inr (fun j => Q.finLastCases (Q.not_lt.mp hl) hall j)
      exact h a
    rcases hex_pos with hpos | hall_le
    · rcases fin_argmin_ratio_pos r a hpos with ⟨i0, hi0_pos, hi0_min⟩
      refine ⟨r i0 / a i0, ?_⟩
      intro i hai_ne
      have hai_pos : 0 < a i := Q.lt_of_le_of_ne (hall_nonneg i) (Ne.symm hai_ne)
      have hle := hi0_min i hai_pos
      have hmul := (Q.le_div_iff hai_pos).mp hle
      rwa [Q.mul_comm (a i)]
    · refine ⟨0, ?_⟩
      intro i hai_ne
      exact False.elim (hai_ne (Q.le_antisymm (hall_le i) (hall_nonneg i)))

/-- Core algebraic pullback identity for Fourier-Motzkin dual certificates. -/
private theorem fm_pullback_dot {m : Nat} (a : Fin m → Q)
    (yZ : Fin m → Q) (yPN : Fin m → Fin m → Q) (v : Fin m → Q) :
    let y : Fin m → Q := fun r =>
      (if a r = 0 then yZ r else 0) +
      (if 0 < a r then Q.sumFin (fun k : Fin m => if a k < 0 then yPN r k * (-a k) else 0) else 0) +
      (if a r < 0 then Q.sumFin (fun i : Fin m => if 0 < a i then yPN i r * a i else 0) else 0)
    Q.sumFin (fun r => y r * v r) =
      Q.sumFin (fun i => yZ i * (if a i = 0 then v i else 0)) +
      Q.sumFin (fun i => Q.sumFin (fun k =>
        yPN i k * (if 0 < a i ∧ a k < 0 then (-a k) * v i + a i * v k else 0))) := by
  intro y
  have hsplit : Q.sumFin (fun r => y r * v r) =
      Q.sumFin (fun r => (if a r = 0 then yZ r else 0) * v r) +
      Q.sumFin (fun r => (if 0 < a r then Q.sumFin (fun k : Fin m => if a k < 0 then yPN r k * (-a k) else 0) else 0) * v r) +
      Q.sumFin (fun r => (if a r < 0 then Q.sumFin (fun i : Fin m => if 0 < a i then yPN i r * a i else 0) else 0) * v r) := by
    rw [← Q.sumFin_add, ← Q.sumFin_add]
    apply Q.sumFin_congr
    intro r
    dsimp only [y]
    rw [Q.right_distrib, Q.right_distrib]
  have hZ : Q.sumFin (fun r => (if a r = 0 then yZ r else 0) * v r) =
            Q.sumFin (fun i => yZ i * (if a i = 0 then v i else 0)) := by
    apply Q.sumFin_congr
    intro r
    by_cases hr : a r = 0
    · simp only [hr, ite_true]
    · simp only [hr, ite_false, Q.zero_mul, Q.mul_zero]
  have hP : Q.sumFin (fun r => (if 0 < a r then Q.sumFin (fun k : Fin m => if a k < 0 then yPN r k * (-a k) else 0) else 0) * v r) =
            Q.sumFin (fun i => Q.sumFin (fun k => if 0 < a i ∧ a k < 0 then yPN i k * ((-a k) * v i) else 0)) := by
    apply Q.sumFin_congr
    intro i
    by_cases hi : 0 < a i
    · simp only [hi, ite_true, true_and]
      rw [← Q.sumFin_mul_const]
      apply Q.sumFin_congr
      intro k
      by_cases hk : a k < 0
      · simp only [hk, ite_true, Q.mul_assoc]
      · simp only [hk, ite_false, Q.zero_mul]
    · simp only [hi, ite_false, false_and, Q.zero_mul]
      exact (Q.sumFin_zero m).symm
  have hN : Q.sumFin (fun r => (if a r < 0 then Q.sumFin (fun i : Fin m => if 0 < a i then yPN i r * a i else 0) else 0) * v r) =
            Q.sumFin (fun i => Q.sumFin (fun k => if 0 < a i ∧ a k < 0 then yPN i k * (a i * v k) else 0)) := by
    have h1 : Q.sumFin (fun r => (if a r < 0 then Q.sumFin (fun i : Fin m => if 0 < a i then yPN i r * a i else 0) else 0) * v r) =
              Q.sumFin (fun k => Q.sumFin (fun i => if 0 < a i ∧ a k < 0 then yPN i k * (a i * v k) else 0)) := by
      apply Q.sumFin_congr
      intro k
      by_cases hk : a k < 0
      · simp only [hk, ite_true, and_true]
        rw [← Q.sumFin_mul_const]
        apply Q.sumFin_congr
        intro i
        by_cases hi : 0 < a i
        · simp only [hi, ite_true, Q.mul_assoc]
        · simp only [hi, ite_false, Q.zero_mul]
      · simp only [hk, ite_false, and_false, Q.zero_mul]
        exact (Q.sumFin_zero m).symm
    rw [h1, Q.sumFin_comm]
  rw [hsplit, hZ, hP, hN, Q.add_assoc]
  congr 1
  rw [← Q.sumFin_add]
  apply Q.sumFin_congr
  intro i
  rw [← Q.sumFin_add]
  apply Q.sumFin_congr
  intro k
  by_cases hik : 0 < a i ∧ a k < 0
  · simp only [hik, and_self, ite_true, Q.left_distrib]
  · simp only [hik, ite_false, Q.add_zero, Q.mul_zero]

private theorem nat_div_lt_of_lt_mul {p m : Nat} (h : p < m * m) : p / m < m :=
  Decidable.byContradiction fun hge =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left m (Nat.le_of_not_lt hge)) (Nat.mul_div_le p m)) h

/-- **THEOREM 4C — Complete Constructive Rational Farkas Lemma (ALL `n m : Nat`)**:
    For EVERY `m × n` rational system `A x ≤ b`, EITHER there exists a constructive
    solution `x ∈ Q^n` satisfying `A x ≤ b`, OR there exists a constructive Farkas
    infeasibility certificate `y ∈ Q^m` with `y ≥ 0`, `y^T A = 0`, and `y · b < 0`.
    Proved by constructive Fourier-Motzkin elimination on `n` (zero `Classical.choice`). -/
theorem farkas_ineq_complete_all_mn :
    ∀ (n m : Nat) (A : Fin m → Fin n → Q) (b : Fin m → Q),
      (∃ x : Fin n → Q, ∀ i : Fin m, Q.sumFin (fun j => A i j * x j) ≤ b i) ∨
      (∃ y : Fin m → Q,
        (∀ i : Fin m, 0 ≤ y i) ∧
        (∀ j : Fin n, Q.sumFin (fun i => y i * A i j) = 0) ∧
        Q.sumFin (fun i => y i * b i) < 0) := by
  intro n
  induction n with
  | zero =>
    intro m _A b
    rcases Q.fin_exists_neg_or_all_nonneg b with ⟨i0, hi0⟩ | hall
    · right
      refine ⟨fun i => if i = i0 then 1 else 0, ?_, fun j => j.elim0, ?_⟩
      · intro i
        by_cases hi : i = i0
        · simp only [hi, ite_true]; exact Q.le_of_lt Q.zero_lt_one
        · simp only [hi, ite_false]; exact Q.le_refl 0
      · have h1 : Q.sumFin (fun i : Fin m => (if i = i0 then (1 : Q) else 0) * b i) =
                  Q.sumFin (fun i : Fin m => if i = i0 then b i0 else 0) := by
          apply Q.sumFin_congr
          intro i
          by_cases hi : i = i0
          · subst hi; simp only [ite_true, Q.one_mul]
          · simp only [hi, ite_false, Q.zero_mul]
        rw [h1, Q.sumFin_single]
        exact hi0
    · left
      exact ⟨Fin.elim0, fun i => hall i⟩
  | succ n ih =>
    intro m A b
    let a : Fin m → Q := fun i => A i (Fin.last n)
    let Ainit : Fin m → Fin n → Q := fun i j => A i j.castSucc
    -- Build the eliminated system of size m' = m + m * m on n variables
    let m' : Nat := m + m * m
    let Aelim : Fin m' → Fin n → Q := fun idx j =>
      if h : idx.val < m then
        let i : Fin m := ⟨idx.val, h⟩
        if a i = 0 then Ainit i j else 0
      else
        let p : Nat := idx.val - m
        have hmpos : 0 < m := by
          by_cases hm0 : m = 0
          · subst hm0; have := idx.isLt; simp [m'] at this
          · exact Nat.pos_of_ne_zero hm0
        let i : Fin m := ⟨p / m, by
          have hp : p < m * m := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt
          exact nat_div_lt_of_lt_mul hp⟩
        let k : Fin m := ⟨p % m, Nat.mod_lt p hmpos⟩
        if 0 < a i ∧ a k < 0 then (-a k) * Ainit i j + a i * Ainit k j else 0
    let belim : Fin m' → Q := fun idx =>
      if h : idx.val < m then
        let i : Fin m := ⟨idx.val, h⟩
        if a i = 0 then b i else 0
      else
        let p : Nat := idx.val - m
        have hmpos : 0 < m := by
          by_cases hm0 : m = 0
          · subst hm0; have := idx.isLt; simp [m'] at this
          · exact Nat.pos_of_ne_zero hm0
        let i : Fin m := ⟨p / m, by
          have hp : p < m * m := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt
          exact nat_div_lt_of_lt_mul hp⟩
        let k : Fin m := ⟨p % m, Nat.mod_lt p hmpos⟩
        if 0 < a i ∧ a k < 0 then (-a k) * b i + a i * b k else 0
    have hAelim_Z : ∀ (i : Fin m) (j : Fin n),
        Aelim (Fin.castAdd (m * m) i) j = if a i = 0 then Ainit i j else 0 := by
      intro i j
      unfold Aelim
      simp only [Fin.val_castAdd, i.isLt, dite_true]
    have hbelim_Z : ∀ (i : Fin m),
        belim (Fin.castAdd (m * m) i) = if a i = 0 then b i else 0 := by
      intro i
      unfold belim
      simp only [Fin.val_castAdd, i.isLt, dite_true]
    have hAelim_PN : ∀ (i k : Fin m) (j : Fin n),
        Aelim (Fin.natAdd m (finPair i k)) j =
          if 0 < a i ∧ a k < 0 then (-a k) * Ainit i j + a i * Ainit k j else 0 := by
      intro i k j
      unfold Aelim
      have hge : ¬ ((Fin.natAdd m (finPair i k)).val < m) := by
        simp [Fin.val_natAdd]
      simp only [hge, dite_false]
      have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hsub : (Fin.natAdd m (finPair i k)).val - m = i.val * m + k.val := by
        simp [finPair]
      have hdiv : (i.val * m + k.val) / m = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
      have hmod : (i.val * m + k.val) % m = k.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      have hi_lt : ((Fin.natAdd m (finPair i k)).val - m) / m < m := by
        rw [hsub, hdiv]; exact i.isLt
      have hk_lt : ((Fin.natAdd m (finPair i k)).val - m) % m < m := by
        rw [hsub, hmod]; exact k.isLt
      have hi_eq : (⟨((Fin.natAdd m (finPair i k)).val - m) / m, hi_lt⟩ : Fin m) = i := by
        apply Fin.ext; simp only [hsub, hdiv]
      have hk_eq : (⟨((Fin.natAdd m (finPair i k)).val - m) % m, hk_lt⟩ : Fin m) = k := by
        apply Fin.ext; simp only [hsub, hmod]
      simp only [hi_eq, hk_eq]
    have hbelim_PN : ∀ (i k : Fin m),
        belim (Fin.natAdd m (finPair i k)) =
          if 0 < a i ∧ a k < 0 then (-a k) * b i + a i * b k else 0 := by
      intro i k
      unfold belim
      have hge : ¬ ((Fin.natAdd m (finPair i k)).val < m) := by
        simp [Fin.val_natAdd]
      simp only [hge, dite_false]
      have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hsub : (Fin.natAdd m (finPair i k)).val - m = i.val * m + k.val := by
        simp [finPair]
      have hdiv : (i.val * m + k.val) / m = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
      have hmod : (i.val * m + k.val) % m = k.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      have hi_lt : ((Fin.natAdd m (finPair i k)).val - m) / m < m := by
        rw [hsub, hdiv]; exact i.isLt
      have hk_lt : ((Fin.natAdd m (finPair i k)).val - m) % m < m := by
        rw [hsub, hmod]; exact k.isLt
      have hi_eq : (⟨((Fin.natAdd m (finPair i k)).val - m) / m, hi_lt⟩ : Fin m) = i := by
        apply Fin.ext; simp only [hsub, hdiv]
      have hk_eq : (⟨((Fin.natAdd m (finPair i k)).val - m) % m, hk_lt⟩ : Fin m) = k := by
        apply Fin.ext; simp only [hsub, hmod]
      simp only [hi_eq, hk_eq]
    rcases ih m' Aelim belim with ⟨x', hx'⟩ | ⟨y', hy'_nonneg, hy'_zero, hy'_neg⟩
    · -- Feasible x' lifts to feasible x = (x', t)
      left
      let r : Fin m → Q := fun i => b i - Q.sumFin (fun j : Fin n => Ainit i j * x' j)
      have hpair : ∀ i k : Fin m, 0 < a i → a k < 0 → (-a k) * (-r i) + a i * (-r k) ≤ 0 := by
        intro i k hai hak
        have hrow := hx' (Fin.natAdd m (finPair i k))
        rw [hbelim_PN i k] at hrow
        have hcond : 0 < a i ∧ a k < 0 := ⟨hai, hak⟩
        simp only [hcond, and_self, ite_true] at hrow
        have hdot : Q.sumFin (fun j : Fin n => Aelim (Fin.natAdd m (finPair i k)) j * x' j) =
            (-a k) * Q.sumFin (fun j : Fin n => Ainit i j * x' j) +
            a i * Q.sumFin (fun j : Fin n => Ainit k j * x' j) := by
          have hc : Q.sumFin (fun j : Fin n => Aelim (Fin.natAdd m (finPair i k)) j * x' j) =
              Q.sumFin (fun j : Fin n => ((-a k) * (Ainit i j * x' j)) + (a i * (Ainit k j * x' j))) := by
            apply Q.sumFin_congr
            intro j
            rw [hAelim_PN i k j]
            simp only [hcond, and_self, ite_true, Q.right_distrib, Q.mul_assoc]
          rw [hc, Q.sumFin_add, Q.sumFin_const_mul, Q.sumFin_const_mul]
        rw [hdot] at hrow
        have hsub : ((-a k) * Q.sumFin (fun j => Ainit i j * x' j) +
                     a i * Q.sumFin (fun j => Ainit k j * x' j)) -
                    ((-a k) * b i + a i * b k) ≤ 0 := by
          have h1 : 0 ≤ ((-a k) * b i + a i * b k) -
                        ((-a k) * Q.sumFin (fun j => Ainit i j * x' j) +
                         a i * Q.sumFin (fun j => Ainit k j * x' j)) := Q.sub_nonneg.mpr hrow
          rw [← Q.neg_sub] at h1
          exact Q.neg_nonneg.mp h1
        have hrewrite : (-a k) * (-r i) + a i * (-r k) =
            ((-a k) * Q.sumFin (fun j => Ainit i j * x' j) +
             a i * Q.sumFin (fun j => Ainit k j * x' j)) -
            ((-a k) * b i + a i * b k) := by
          dsimp only [r]
          rw [Q.neg_sub, Q.neg_sub, Q.mul_sub, Q.mul_sub]
          simp only [Q.sub_eq_add_neg, Q.neg_add]
          ac_rfl
        rwa [hrewrite]
      rcases fm_exists_scalar a r hpair with ⟨t, ht⟩
      let x : Fin (n + 1) → Q := Q.finLastCases t x'
      refine ⟨x, ?_⟩
      intro i
      rw [Q.sumFin_succ_last]
      have hinit_sum : Q.sumFin (fun j : Fin n => A i j.castSucc * x j.castSucc) =
                       Q.sumFin (fun j : Fin n => Ainit i j * x' j) := by
        apply Q.sumFin_congr
        intro j
        change A i j.castSucc * Q.finLastCases t x' j.castSucc = Ainit i j * x' j
        rw [Q.finLastCases_castSucc]
      have hlast_term : A i (Fin.last n) * x (Fin.last n) = a i * t := by
        change A i (Fin.last n) * Q.finLastCases t x' (Fin.last n) = a i * t
        rw [Q.finLastCases_last]
      rw [hinit_sum, hlast_term]
      by_cases hai0 : a i = 0
      · rw [hai0, Q.zero_mul, Q.add_zero]
        have hz := hx' (Fin.castAdd (m * m) i)
        rw [hbelim_Z i] at hz
        simp only [hai0, ite_true] at hz
        have hdotZ : Q.sumFin (fun j : Fin n => Aelim (Fin.castAdd (m * m) i) j * x' j) =
                     Q.sumFin (fun j : Fin n => Ainit i j * x' j) := by
          apply Q.sumFin_congr
          intro j
          rw [hAelim_Z i j]
          simp only [hai0, ite_true]
        rwa [hdotZ] at hz
      · have hti := ht i hai0
        dsimp only [r] at hti
        have hadd := Q.add_le_add_left hti (Q.sumFin (fun j : Fin n => Ainit i j * x' j))
        have hrhs : Q.sumFin (fun j : Fin n => Ainit i j * x' j) +
                    (b i - Q.sumFin (fun j : Fin n => Ainit i j * x' j)) = b i := by
          rw [Q.add_comm, Q.sub_add_cancel]
        rwa [hrhs] at hadd
    · -- Infeasible: pull back Farkas certificate y' : Fin m' → Q to y : Fin m → Q
      right
      let yZ : Fin m → Q := fun i => y' (Fin.castAdd (m * m) i)
      let yPN : Fin m → Fin m → Q := fun i k => y' (Fin.natAdd m (finPair i k))
      let y : Fin m → Q := fun r =>
        (if a r = 0 then yZ r else 0) +
        (if 0 < a r then Q.sumFin (fun k : Fin m => if a k < 0 then yPN r k * (-a k) else 0) else 0) +
        (if a r < 0 then Q.sumFin (fun i : Fin m => if 0 < a i then yPN i r * a i else 0) else 0)
      have hy_nonneg : ∀ r : Fin m, 0 ≤ y r := by
        intro r
        dsimp only [y]
        refine Q.add_nonneg (Q.add_nonneg ?_ ?_) ?_
        · by_cases h : a r = 0
          · simp only [h, ite_true]; exact hy'_nonneg _
          · simp only [h, ite_false]; exact Q.le_refl 0
        · by_cases h : 0 < a r
          · simp only [h, ite_true]
            refine Q.sumFin_nonneg (fun k => ?_)
            by_cases hk : a k < 0
            · simp only [hk, ite_true]
              exact Q.mul_nonneg (hy'_nonneg _) (Q.le_of_lt (Q.neg_pos.mpr hk))
            · simp only [hk, ite_false]; exact Q.le_refl 0
          · simp only [h, ite_false]; exact Q.le_refl 0
        · by_cases h : a r < 0
          · simp only [h, ite_true]
            refine Q.sumFin_nonneg (fun i => ?_)
            by_cases hi : 0 < a i
            · simp only [hi, ite_true]
              exact Q.mul_nonneg (hy'_nonneg _) (Q.le_of_lt hi)
            · simp only [hi, ite_false]; exact Q.le_refl 0
          · simp only [h, ite_false]; exact Q.le_refl 0
      refine ⟨y, hy_nonneg, ?_, ?_⟩
      · intro j
        refine Q.finLastCases ?_ (fun j' => ?_) j
        · -- Column Fin.last n: a_i coefficients cancel identically!
          change Q.sumFin (fun r => y r * a r) = 0
          rw [fm_pullback_dot a yZ yPN a]
          have h1 : Q.sumFin (fun i : Fin m => yZ i * (if a i = 0 then a i else 0)) =
                    Q.sumFin (fun _ : Fin m => (0 : Q)) := by
            apply Q.sumFin_congr
            intro i
            by_cases hi : a i = 0
            · simp only [hi, ite_true, Q.mul_zero]
            · simp only [hi, ite_false, Q.mul_zero]
          have h2 : Q.sumFin (fun i : Fin m => Q.sumFin (fun k : Fin m =>
              yPN i k * (if 0 < a i ∧ a k < 0 then (-a k) * a i + a i * a k else 0))) =
              Q.sumFin (fun _ : Fin m => (0 : Q)) := by
            apply Q.sumFin_congr
            intro i
            have hi0 : Q.sumFin (fun k : Fin m =>
                yPN i k * (if 0 < a i ∧ a k < 0 then (-a k) * a i + a i * a k else 0)) =
                Q.sumFin (fun _ : Fin m => (0 : Q)) := by
              apply Q.sumFin_congr
              intro k
              by_cases hik : 0 < a i ∧ a k < 0
              · simp only [hik, and_self, ite_true]
                have hcancel : (-a k) * a i + a i * a k = 0 := by
                  rw [Q.neg_mul, Q.mul_comm (a k) (a i), Q.neg_add_cancel]
                rw [hcancel, Q.mul_zero]
              · simp only [hik, ite_false, Q.mul_zero]
            rw [hi0, Q.sumFin_zero]
          rw [h1, h2, Q.sumFin_zero, Q.add_zero]
        · -- Column j'.castSucc: equals ∑ y' * Aelim _ j' = 0
          change Q.sumFin (fun r => y r * Ainit r j') = 0
          rw [fm_pullback_dot a yZ yPN (fun r => Ainit r j')]
          have hsplit' := Q.sumFin_add_split (fun idx : Fin m' => y' idx * Aelim idx j')
          rw [hy'_zero j'] at hsplit'
          rw [sumFin_flatten] at hsplit'
          have hZeq : Q.sumFin (fun i : Fin m => y' (Fin.castAdd (m * m) i) * Aelim (Fin.castAdd (m * m) i) j') =
                      Q.sumFin (fun i : Fin m => yZ i * (if a i = 0 then Ainit i j' else 0)) :=
            Q.sumFin_congr (fun i => by rw [hAelim_Z i j'])
          have hPNeq : Q.sumFin (fun i : Fin m => Q.sumFin (fun k : Fin m =>
              y' (Fin.natAdd m (finPair i k)) * Aelim (Fin.natAdd m (finPair i k)) j')) =
              Q.sumFin (fun i : Fin m => Q.sumFin (fun k : Fin m =>
                yPN i k * (if 0 < a i ∧ a k < 0 then (-a k) * Ainit i j' + a i * Ainit k j' else 0))) :=
            Q.sumFin_congr (fun i => Q.sumFin_congr (fun k => by rw [hAelim_PN i k j']))
          rw [← hZeq, ← hPNeq]
          exact hsplit'.symm
      · -- RHS: ∑ y r * b r = ∑ y' idx * belim idx < 0
        rw [fm_pullback_dot a yZ yPN b]
        have hsplit' := Q.sumFin_add_split (fun idx : Fin m' => y' idx * belim idx)
        rw [sumFin_flatten] at hsplit'
        have hZeq : Q.sumFin (fun i : Fin m => y' (Fin.castAdd (m * m) i) * belim (Fin.castAdd (m * m) i)) =
                    Q.sumFin (fun i : Fin m => yZ i * (if a i = 0 then b i else 0)) :=
          Q.sumFin_congr (fun i => by rw [hbelim_Z i])
        have hPNeq : Q.sumFin (fun i : Fin m => Q.sumFin (fun k : Fin m =>
            y' (Fin.natAdd m (finPair i k)) * belim (Fin.natAdd m (finPair i k)))) =
            Q.sumFin (fun i : Fin m => Q.sumFin (fun k : Fin m =>
              yPN i k * (if 0 < a i ∧ a k < 0 then (-a k) * b i + a i * b k else 0))) :=
          Q.sumFin_congr (fun i => Q.sumFin_congr (fun k => by rw [hbelim_PN i k]))
        rw [← hZeq, ← hPNeq, ← hsplit']
        exact hy'_neg

-- ============================================================================
-- PART 4: Universal Constructive Strong LP Duality (ALL m, n : Nat)
-- ============================================================================

/-- **THEOREM 4D — Universal Constructive Strong LP Duality over `Q` (ALL `m n : Nat`)**:
    Whenever the primal LP (`max c · x` s.t. `A x ≤ b, x ≥ 0`) and dual LP
    (`min b · y` s.t. `A^T y ≥ c, y ≥ 0`) are both feasible, there exist constructive
    rational optimal solutions `x* ∈ Q^n` and `y* ∈ Q^m` achieving zero duality gap
    `c · x* = b · y*` (and hence globally optimal over all feasible solutions). -/
theorem lp_strong_duality_all_mn (m n : Nat)
    (A : Fin m → Fin n → Q) (b : Fin m → Q) (c : Fin n → Q)
    (x0 : Fin n → Q) (hx0_nn : ∀ j, 0 ≤ x0 j) (hx0_f : ∀ i, Q.sumFin (fun j => A i j * x0 j) ≤ b i)
    (y0 : Fin m → Q) (hy0_nn : ∀ i, 0 ≤ y0 i) (hy0_f : ∀ j, c j ≤ Q.sumFin (fun i => y0 i * A i j)) :
    ∃ (xStar : Fin n → Q) (yStar : Fin m → Q),
      (∀ j, 0 ≤ xStar j) ∧
      (∀ i, Q.sumFin (fun j => A i j * xStar j) ≤ b i) ∧
      (∀ i, 0 ≤ yStar i) ∧
      (∀ j, c j ≤ Q.sumFin (fun i => yStar i * A i j)) ∧
      Vec.vDot c xStar = Vec.vDot b yStar := by
  -- Combined inequality system M z ≤ rhs in z = (x, y) ∈ Q^{n + m},
  -- with 5 blocks of rows: m + n + n + m + 1
  -- Block 1 (m rows):   A x ≤ b
  -- Block 2 (n rows):  -x ≤ 0
  -- Block 3 (n rows):  -A^T y ≤ -c
  -- Block 4 (m rows):  -y ≤ 0
  -- Block 5 (1 row):   -c · x + b · y ≤ 0
  let R : Nat := (((m + n) + n) + m) + 1
  let V : Nat := n + m
  let M : Fin R → Fin V → Q := fun row col =>
    Q.finLastCases
      -- Block 5: (-c, b)
      (Fin.addCases (fun j => -c j) (fun i => b i) col)
      (Fin.addCases
        (Fin.addCases
          (Fin.addCases
            -- Block 1: (A i _, 0)
            (fun i => Fin.addCases (fun j => A i j) (fun _ => 0) col)
            -- Block 2: (-e_j, 0)
            (fun j0 => Fin.addCases (fun j => if j = j0 then -(1 : Q) else 0) (fun _ => 0) col))
          -- Block 3: (0, -A _ j)
          (fun j0 => Fin.addCases (fun _ => 0) (fun i => -A i j0) col))
        -- Block 4: (0, -e_i)
        (fun i0 => Fin.addCases (fun _ => 0) (fun i => if i = i0 then -(1 : Q) else 0) col))
      row
  let rhs : Fin R → Q := fun row =>
    Q.finLastCases
      (0 : Q)
      (Fin.addCases
        (Fin.addCases
          (Fin.addCases b (fun _ => 0))
          (fun j => -c j))
        (fun _ => 0))
      row
  rcases farkas_ineq_complete_all_mn V R M rhs with ⟨z, hz⟩ | ⟨w, hw_nn, hw_zero, hw_neg⟩
  · -- Feasible z = (xStar, yStar)!
    let xStar : Fin n → Q := fun j => z (Fin.castAdd m j)
    let yStar : Fin m → Q := fun i => z (Fin.natAdd n i)
    have hAx : ∀ i : Fin m, Q.sumFin (fun j => A i j * xStar j) ≤ b i := by
      intro i
      let r1 : Fin R := (Fin.castAdd m (Fin.castAdd n (Fin.castAdd n i))).castSucc
      have hrow := hz r1
      rw [Q.sumFin_add_split] at hrow
      have h1 : Q.sumFin (fun j : Fin n => M r1 (Fin.castAdd m j) * z (Fin.castAdd m j)) =
                Q.sumFin (fun j : Fin n => A i j * xStar j) := by
        apply Q.sumFin_congr; intro j
        change Q.finLastCases _ _ (Fin.castSucc _) * xStar j = A i j * xStar j
        simp only [Q.finLastCases_castSucc, Fin.addCases_left]
      have h2 : Q.sumFin (fun k : Fin m => M r1 (Fin.natAdd n k) * z (Fin.natAdd n k)) =
                Q.sumFin (fun _ : Fin m => (0 : Q)) := by
        apply Q.sumFin_congr; intro k
        change Q.finLastCases _ _ (Fin.castSucc _) * z (Fin.natAdd n k) = 0
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.zero_mul]
      have hr : rhs r1 = b i := by
        change Q.finLastCases _ _ (Fin.castSucc _) = b i
        simp only [Q.finLastCases_castSucc, Fin.addCases_left]
      rw [h1, h2, Q.sumFin_zero, Q.add_zero, hr] at hrow
      exact hrow
    have hx_nn : ∀ j : Fin n, 0 ≤ xStar j := by
      intro j0
      let r2 : Fin R := (Fin.castAdd m (Fin.castAdd n (Fin.natAdd m j0))).castSucc
      have hrow := hz r2
      rw [Q.sumFin_add_split] at hrow
      have h1 : Q.sumFin (fun j : Fin n => M r2 (Fin.castAdd m j) * z (Fin.castAdd m j)) =
                -xStar j0 := by
        have hc : Q.sumFin (fun j : Fin n => M r2 (Fin.castAdd m j) * z (Fin.castAdd m j)) =
                  Q.sumFin (fun j : Fin n => if j = j0 then -xStar j0 else 0) := by
          apply Q.sumFin_congr; intro j
          change Q.finLastCases _ _ (Fin.castSucc _) * xStar j = _
          simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right]
          by_cases hjj : j = j0
          · subst hjj; simp only [ite_true, Q.neg_mul, Q.one_mul]
          · simp only [hjj, ite_false, Q.zero_mul]
        rw [hc, Q.sumFin_single]
      have h2 : Q.sumFin (fun k : Fin m => M r2 (Fin.natAdd n k) * z (Fin.natAdd n k)) =
                Q.sumFin (fun _ : Fin m => (0 : Q)) := by
        apply Q.sumFin_congr; intro k
        change Q.finLastCases _ _ (Fin.castSucc _) * z (Fin.natAdd n k) = 0
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.zero_mul]
      have hr : rhs r2 = 0 := by
        change (Q.finLastCases _ _ (Fin.castSucc _) : Q) = 0
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right]
      rw [h1, h2, Q.sumFin_zero, Q.add_zero, hr] at hrow
      have := Q.neg_le_neg hrow
      rwa [Q.neg_neg, Q.neg_zero] at this
    have hATy : ∀ j0 : Fin n, c j0 ≤ Q.sumFin (fun i => yStar i * A i j0) := by
      intro j0
      let r3 : Fin R := (Fin.castAdd m (Fin.natAdd (m + n) j0)).castSucc
      have hrow := hz r3
      rw [Q.sumFin_add_split] at hrow
      have h1 : Q.sumFin (fun j : Fin n => M r3 (Fin.castAdd m j) * z (Fin.castAdd m j)) =
                Q.sumFin (fun _ : Fin n => (0 : Q)) := by
        apply Q.sumFin_congr; intro j
        change Q.finLastCases _ _ (Fin.castSucc _) * z (Fin.castAdd m j) = 0
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.zero_mul]
      have h2 : Q.sumFin (fun i : Fin m => M r3 (Fin.natAdd n i) * z (Fin.natAdd n i)) =
                -Q.sumFin (fun i : Fin m => yStar i * A i j0) := by
        rw [← Q.sumFin_neg]
        apply Q.sumFin_congr; intro i
        change Q.finLastCases _ _ (Fin.castSucc _) * yStar i = -(yStar i * A i j0)
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.neg_mul]
        rw [Q.mul_comm (A i j0)]
      have hr : rhs r3 = -c j0 := by
        change Q.finLastCases _ _ (Fin.castSucc _) = -c j0
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right]
      rw [h1, h2, Q.sumFin_zero, Q.zero_add, hr] at hrow
      have := Q.neg_le_neg hrow
      rwa [Q.neg_neg, Q.neg_neg] at this
    have hy_nn : ∀ i0 : Fin m, 0 ≤ yStar i0 := by
      intro i0
      let r4 : Fin R := (Fin.natAdd ((m + n) + n) i0).castSucc
      have hrow := hz r4
      rw [Q.sumFin_add_split] at hrow
      have h1 : Q.sumFin (fun j : Fin n => M r4 (Fin.castAdd m j) * z (Fin.castAdd m j)) =
                Q.sumFin (fun _ : Fin n => (0 : Q)) := by
        apply Q.sumFin_congr; intro j
        change Q.finLastCases _ _ (Fin.castSucc _) * z (Fin.castAdd m j) = 0
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.zero_mul]
      have h2 : Q.sumFin (fun i : Fin m => M r4 (Fin.natAdd n i) * z (Fin.natAdd n i)) =
                -yStar i0 := by
        have hc : Q.sumFin (fun i : Fin m => M r4 (Fin.natAdd n i) * z (Fin.natAdd n i)) =
                  Q.sumFin (fun i : Fin m => if i = i0 then -yStar i0 else 0) := by
          apply Q.sumFin_congr; intro i
          change Q.finLastCases _ _ (Fin.castSucc _) * yStar i = _
          simp only [Q.finLastCases_castSucc, Fin.addCases_right]
          by_cases hii : i = i0
          · subst hii; simp only [ite_true, Q.neg_mul, Q.one_mul]
          · simp only [hii, ite_false, Q.zero_mul]
        rw [hc, Q.sumFin_single]
      have hr : rhs r4 = 0 := by
        change (Q.finLastCases _ _ (Fin.castSucc _) : Q) = 0
        simp only [Q.finLastCases_castSucc, Fin.addCases_right]
      rw [h1, h2, Q.sumFin_zero, Q.zero_add, hr] at hrow
      have := Q.neg_le_neg hrow
      rwa [Q.neg_neg, Q.neg_zero] at this
    have hgap_ge : Vec.vDot b yStar ≤ Vec.vDot c xStar := by
      let r5 : Fin R := Fin.last (((m + n) + n) + m)
      have hrow := hz r5
      rw [Q.sumFin_add_split] at hrow
      have h1 : Q.sumFin (fun j : Fin n => M r5 (Fin.castAdd m j) * z (Fin.castAdd m j)) =
                -Vec.vDot c xStar := by
        unfold Vec.vDot
        rw [← Q.sumFin_neg]
        apply Q.sumFin_congr; intro j
        change Q.finLastCases _ _ (Fin.last _) * xStar j = -(c j * xStar j)
        simp only [Q.finLastCases_last, Fin.addCases_left, Q.neg_mul]
      have h2 : Q.sumFin (fun i : Fin m => M r5 (Fin.natAdd n i) * z (Fin.natAdd n i)) =
                Vec.vDot b yStar := by
        unfold Vec.vDot
        apply Q.sumFin_congr; intro i
        change Q.finLastCases _ _ (Fin.last _) * yStar i = b i * yStar i
        simp only [Q.finLastCases_last, Fin.addCases_right]
      have hr : rhs r5 = 0 := by
        change (Q.finLastCases _ _ (Fin.last _) : Q) = 0
        simp only [Q.finLastCases_last]
      rw [h1, h2, hr] at hrow
      have hadd := Q.add_le_add_left hrow (Vec.vDot c xStar)
      rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add, Q.add_zero] at hadd
      exact hadd
    have hgap_le := lp_weak_duality_all_mn m n A b c xStar yStar hx_nn hAx hy_nn hATy
    exact ⟨xStar, yStar, hx_nn, hAx, hy_nn, hATy, Q.le_antisymm hgap_le hgap_ge⟩
  · -- Infeasible branch: derive contradiction from Farkas certificate w = (u, p, v, q, t)
    let u : Fin m → Q := fun i => w (Fin.castAdd m (Fin.castAdd n (Fin.castAdd n i))).castSucc
    let p : Fin n → Q := fun j => w (Fin.castAdd m (Fin.castAdd n (Fin.natAdd m j))).castSucc
    let v : Fin n → Q := fun j => w (Fin.castAdd m (Fin.natAdd (m + n) j)).castSucc
    let q : Fin m → Q := fun i => w (Fin.natAdd ((m + n) + n) i).castSucc
    let t : Q := w (Fin.last (((m + n) + n) + m))
    have hu_nn : ∀ i, 0 ≤ u i := fun i => hw_nn _
    have hp_nn : ∀ j, 0 ≤ p j := fun j => hw_nn _
    have hv_nn : ∀ j, 0 ≤ v j := fun j => hw_nn _
    have hq_nn : ∀ i, 0 ≤ q i := fun i => hw_nn _
    have ht_nn : 0 ≤ t := hw_nn _
    -- Decompose sum over Fin R into the 5 blocks
    have hsumR : ∀ f : Fin R → Q,
        Q.sumFin f =
          Q.sumFin (fun i : Fin m => f (Fin.castAdd m (Fin.castAdd n (Fin.castAdd n i))).castSucc) +
          Q.sumFin (fun j : Fin n => f (Fin.castAdd m (Fin.castAdd n (Fin.natAdd m j))).castSucc) +
          Q.sumFin (fun j : Fin n => f (Fin.castAdd m (Fin.natAdd (m + n) j)).castSucc) +
          Q.sumFin (fun i : Fin m => f (Fin.natAdd ((m + n) + n) i).castSucc) +
          f (Fin.last (((m + n) + n) + m)) := by
      intro f
      rw [Q.sumFin_succ_last]
      congr 1
      rw [Q.sumFin_add_split]
      congr 1
      rw [Q.sumFin_add_split]
      congr 1
      rw [Q.sumFin_add_split]
    -- Column x_j gives: (A^T u)_j = p_j + t * c_j
    have hcol_x : ∀ j0 : Fin n, Q.sumFin (fun i => u i * A i j0) = p j0 + t * c j0 := by
      intro j0
      have h0 := hw_zero (Fin.castAdd m j0)
      rw [hsumR] at h0
      have hb1 : Q.sumFin (fun i : Fin m => u i * M (Fin.castAdd m (Fin.castAdd n (Fin.castAdd n i))).castSucc (Fin.castAdd m j0)) =
                 Q.sumFin (fun i : Fin m => u i * A i j0) := by
        apply Q.sumFin_congr; intro i
        change u i * Q.finLastCases _ _ (Fin.castSucc _) = _
        simp only [Q.finLastCases_castSucc, Fin.addCases_left]
      have hb2 : Q.sumFin (fun j : Fin n => p j * M (Fin.castAdd m (Fin.castAdd n (Fin.natAdd m j))).castSucc (Fin.castAdd m j0)) =
                 -p j0 := by
        have hc : Q.sumFin (fun j : Fin n => p j * M (Fin.castAdd m (Fin.castAdd n (Fin.natAdd m j))).castSucc (Fin.castAdd m j0)) =
                  Q.sumFin (fun j : Fin n => if j = j0 then -p j0 else 0) := by
          apply Q.sumFin_congr; intro j
          change p j * Q.finLastCases _ _ (Fin.castSucc _) = _
          simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right]
          by_cases hjj : j = j0
          · subst hjj; simp only [ite_true, Q.mul_neg, Q.mul_one]
          · have hne : j0 ≠ j := fun he => hjj he.symm
            simp only [hjj, hne, ite_false, Q.mul_zero]
        rw [hc, Q.sumFin_single]
      have hb3 : Q.sumFin (fun j : Fin n => v j * M (Fin.castAdd m (Fin.natAdd (m + n) j)).castSucc (Fin.castAdd m j0)) = 0 := by
        have hc : Q.sumFin (fun j : Fin n => v j * M (Fin.castAdd m (Fin.natAdd (m + n) j)).castSucc (Fin.castAdd m j0)) =
                  Q.sumFin (fun _ : Fin n => (0 : Q)) := by
          apply Q.sumFin_congr; intro j
          change v j * Q.finLastCases _ _ (Fin.castSucc _) = 0
          simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.mul_zero]
        rw [hc, Q.sumFin_zero]
      have hb4 : Q.sumFin (fun i : Fin m => q i * M (Fin.natAdd ((m + n) + n) i).castSucc (Fin.castAdd m j0)) = 0 := by
        have hc : Q.sumFin (fun i : Fin m => q i * M (Fin.natAdd ((m + n) + n) i).castSucc (Fin.castAdd m j0)) =
                  Q.sumFin (fun _ : Fin m => (0 : Q)) := by
          apply Q.sumFin_congr; intro i
          change q i * Q.finLastCases _ _ (Fin.castSucc _) = 0
          simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.mul_zero]
        rw [hc, Q.sumFin_zero]
      have hb5 : t * M (Fin.last (((m + n) + n) + m)) (Fin.castAdd m j0) = -(t * c j0) := by
        change t * Q.finLastCases _ _ (Fin.last _) = _
        simp only [Q.finLastCases_last, Fin.addCases_left, Q.mul_neg]
      change Q.sumFin (fun i : Fin m => u i * M _ _) +
             Q.sumFin (fun j : Fin n => p j * M _ _) +
             Q.sumFin (fun j : Fin n => v j * M _ _) +
             Q.sumFin (fun i : Fin m => q i * M _ _) +
             t * M _ _ = 0 at h0
      rw [hb1, hb2, hb3, hb4, hb5, Q.add_zero, Q.add_zero] at h0
      have h1 : Q.sumFin (fun i => u i * A i j0) - (p j0 + t * c j0) = 0 := by
        rw [Q.sub_eq_add_neg, Q.neg_add, ← Q.add_assoc]
        exact h0
      have h2 := congrArg (· + (p j0 + t * c j0)) h1
      simpa only [Q.sub_add_cancel, Q.zero_add] using h2
    -- Column y_i gives: (A v)_i + q_i = t * b_i
    have hcol_y : ∀ i0 : Fin m, Q.sumFin (fun j => A i0 j * v j) + q i0 = t * b i0 := by
      intro i0
      have h0 := hw_zero (Fin.natAdd n i0)
      rw [hsumR] at h0
      have hb1 : Q.sumFin (fun i : Fin m => u i * M (Fin.castAdd m (Fin.castAdd n (Fin.castAdd n i))).castSucc (Fin.natAdd n i0)) = 0 := by
        have hc : Q.sumFin (fun i : Fin m => u i * M (Fin.castAdd m (Fin.castAdd n (Fin.castAdd n i))).castSucc (Fin.natAdd n i0)) =
                  Q.sumFin (fun _ : Fin m => (0 : Q)) := by
          apply Q.sumFin_congr; intro i
          change u i * Q.finLastCases _ _ (Fin.castSucc _) = 0
          simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.mul_zero]
        rw [hc, Q.sumFin_zero]
      have hb2 : Q.sumFin (fun j : Fin n => p j * M (Fin.castAdd m (Fin.castAdd n (Fin.natAdd m j))).castSucc (Fin.natAdd n i0)) = 0 := by
        have hc : Q.sumFin (fun j : Fin n => p j * M (Fin.castAdd m (Fin.castAdd n (Fin.natAdd m j))).castSucc (Fin.natAdd n i0)) =
                  Q.sumFin (fun _ : Fin n => (0 : Q)) := by
          apply Q.sumFin_congr; intro j
          change p j * Q.finLastCases _ _ (Fin.castSucc _) = 0
          simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.mul_zero]
        rw [hc, Q.sumFin_zero]
      have hb3 : Q.sumFin (fun j : Fin n => v j * M (Fin.castAdd m (Fin.natAdd (m + n) j)).castSucc (Fin.natAdd n i0)) =
                 -Q.sumFin (fun j : Fin n => A i0 j * v j) := by
        rw [← Q.sumFin_neg]
        apply Q.sumFin_congr; intro j
        change v j * Q.finLastCases _ _ (Fin.castSucc _) = _
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.mul_neg]
        rw [Q.mul_comm (v j) (A i0 j)]
      have hb4 : Q.sumFin (fun i : Fin m => q i * M (Fin.natAdd ((m + n) + n) i).castSucc (Fin.natAdd n i0)) =
                 -q i0 := by
        have hc : Q.sumFin (fun i : Fin m => q i * M (Fin.natAdd ((m + n) + n) i).castSucc (Fin.natAdd n i0)) =
                  Q.sumFin (fun i : Fin m => if i = i0 then -q i0 else 0) := by
          apply Q.sumFin_congr; intro i
          change q i * Q.finLastCases _ _ (Fin.castSucc _) = _
          simp only [Q.finLastCases_castSucc, Fin.addCases_right]
          by_cases hii : i = i0
          · subst hii; simp only [ite_true, Q.mul_neg, Q.mul_one]
          · have hne : i0 ≠ i := fun he => hii he.symm
            simp only [hii, hne, ite_false, Q.mul_zero]
        rw [hc, Q.sumFin_single]
      have hb5 : t * M (Fin.last (((m + n) + n) + m)) (Fin.natAdd n i0) = t * b i0 := by
        change t * Q.finLastCases _ _ (Fin.last _) = _
        simp only [Q.finLastCases_last, Fin.addCases_right]
      change Q.sumFin (fun i : Fin m => u i * M _ _) +
             Q.sumFin (fun j : Fin n => p j * M _ _) +
             Q.sumFin (fun j : Fin n => v j * M _ _) +
             Q.sumFin (fun i : Fin m => q i * M _ _) +
             t * M _ _ = 0 at h0
      rw [hb1, hb2, hb3, hb4, hb5, Q.zero_add, Q.zero_add] at h0
      have h1 : t * b i0 - (Q.sumFin (fun j => A i0 j * v j) + q i0) = 0 := by
        rw [Q.sub_eq_add_neg, Q.neg_add, Q.add_comm (t * b i0)]
        exact h0
      have h2 := congrArg (· + (Q.sumFin (fun j => A i0 j * v j) + q i0)) h1
      simpa only [Q.sub_add_cancel, Q.zero_add] using h2.symm
    -- RHS < 0 gives: b · u < c · v
    have hbu_lt_cv : Vec.vDot b u < Vec.vDot c v := by
      rw [hsumR] at hw_neg
      have hr1 : Q.sumFin (fun i : Fin m => u i * rhs (Fin.castAdd m (Fin.castAdd n (Fin.castAdd n i))).castSucc) =
                 Vec.vDot b u := by
        unfold Vec.vDot
        apply Q.sumFin_congr; intro i
        change u i * Q.finLastCases _ _ (Fin.castSucc _) = b i * u i
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Q.mul_comm]
      have hr2 : Q.sumFin (fun j : Fin n => p j * rhs (Fin.castAdd m (Fin.castAdd n (Fin.natAdd m j))).castSucc) = 0 := by
        have hc : Q.sumFin (fun j : Fin n => p j * rhs (Fin.castAdd m (Fin.castAdd n (Fin.natAdd m j))).castSucc) =
                  Q.sumFin (fun _ : Fin n => (0 : Q)) := by
          apply Q.sumFin_congr; intro j
          change p j * Q.finLastCases _ _ (Fin.castSucc _) = 0
          simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.mul_zero]
        rw [hc, Q.sumFin_zero]
      have hr3 : Q.sumFin (fun j : Fin n => v j * rhs (Fin.castAdd m (Fin.natAdd (m + n) j)).castSucc) =
                 -Vec.vDot c v := by
        unfold Vec.vDot
        rw [← Q.sumFin_neg]
        apply Q.sumFin_congr; intro j
        change v j * Q.finLastCases _ _ (Fin.castSucc _) = -(c j * v j)
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.mul_neg]
        rw [Q.mul_comm (v j) (c j)]
      have hr4 : Q.sumFin (fun i : Fin m => q i * rhs (Fin.natAdd ((m + n) + n) i).castSucc) = 0 := by
        have hc : Q.sumFin (fun i : Fin m => q i * rhs (Fin.natAdd ((m + n) + n) i).castSucc) =
                  Q.sumFin (fun _ : Fin m => (0 : Q)) := by
          apply Q.sumFin_congr; intro i
          change q i * Q.finLastCases _ _ (Fin.castSucc _) = 0
          simp only [Q.finLastCases_castSucc, Fin.addCases_right, Q.mul_zero]
        rw [hc, Q.sumFin_zero]
      have hr5 : t * rhs (Fin.last (((m + n) + n) + m)) = 0 := by
        change t * Q.finLastCases _ _ (Fin.last _) = 0
        simp only [Q.finLastCases_last, Q.mul_zero]
      change Q.sumFin (fun i : Fin m => u i * rhs _) +
             Q.sumFin (fun j : Fin n => p j * rhs _) +
             Q.sumFin (fun j : Fin n => v j * rhs _) +
             Q.sumFin (fun i : Fin m => q i * rhs _) +
             t * rhs _ < 0 at hw_neg
      rw [hr1, hr2, hr3, hr4, hr5, Q.add_zero, Q.add_zero, Q.add_zero, ← Q.sub_eq_add_neg] at hw_neg
      have hpos : 0 < Vec.vDot c v - Vec.vDot b u := by
        rw [← Q.neg_sub]
        exact Q.neg_pos.mpr hw_neg
      exact Q.sub_pos.mp hpos
    -- Split on t = 0 vs t > 0
    by_cases ht0 : t = 0
    · -- t = 0: use primal feasible x0 and dual feasible y0 to prove 0 ≤ b · u < c · v ≤ 0
      have hATu_nn : ∀ j, 0 ≤ Q.sumFin (fun i => u i * A i j) := by
        intro j
        rw [hcol_x j, ht0, Q.zero_mul, Q.add_zero]
        exact hp_nn j
      have hAv_np : ∀ i, Q.sumFin (fun j => A i j * v j) ≤ 0 := by
        intro i
        have hi := hcol_y i
        rw [ht0, Q.zero_mul] at hi
        have hq := hq_nn i
        have hle : Q.sumFin (fun j => A i j * v j) ≤ Q.sumFin (fun j => A i j * v j) + q i := by
          have := Q.add_le_add_left hq (Q.sumFin (fun j => A i j * v j))
          rwa [Q.add_zero] at this
        rwa [hi] at hle
      have hbu_nn : 0 ≤ Vec.vDot b u := by
        have hwd := lp_weak_duality_all_mn m n A b (fun _ => 0) x0 u hx0_nn hx0_f hu_nn hATu_nn
        have h0 : Vec.vDot (fun _ : Fin n => (0 : Q)) x0 = 0 := by
          unfold Vec.vDot
          have hc : Q.sumFin (fun j : Fin n => (0 : Q) * x0 j) = Q.sumFin (fun _ : Fin n => (0 : Q)) :=
            Q.sumFin_congr (fun j => Q.zero_mul (x0 j))
          rw [hc, Q.sumFin_zero]
        rwa [h0] at hwd
      have hcv_np : Vec.vDot c v ≤ 0 := by
        have hwd := lp_weak_duality_all_mn m n A (fun _ => 0) c v y0 hv_nn hAv_np hy0_nn hy0_f
        have h0 : Vec.vDot (fun _ : Fin m => (0 : Q)) y0 = 0 := by
          unfold Vec.vDot
          have hc : Q.sumFin (fun i : Fin m => (0 : Q) * y0 i) = Q.sumFin (fun _ : Fin m => (0 : Q)) :=
            Q.sumFin_congr (fun i => Q.zero_mul (y0 i))
          rw [hc, Q.sumFin_zero]
        rwa [h0] at hwd
      have h0lt0 : (0 : Q) < 0 := Q.lt_of_le_of_lt hbu_nn (Q.lt_of_lt_of_le hbu_lt_cv hcv_np)
      exact False.elim (Q.lt_irrefl 0 h0lt0)
    · -- t > 0: scale by 1/t and contradict weak duality!
      have ht_pos : 0 < t := Q.lt_of_le_of_ne ht_nn (Ne.symm ht0)
      have hATu_ge : ∀ j, t * c j ≤ Q.sumFin (fun i => u i * A i j) := by
        intro j
        rw [hcol_x j]
        have := Q.add_le_add_right (hp_nn j) (t * c j)
        rwa [Q.zero_add] at this
      have hAv_le : ∀ i, Q.sumFin (fun j => A i j * v j) ≤ t * b i := by
        intro i
        rw [← hcol_y i]
        have := Q.add_le_add_left (hq_nn i) (Q.sumFin (fun j => A i j * v j))
        rwa [Q.add_zero] at this
      have hwd := lp_weak_duality_all_mn m n A (fun i => t * b i) (fun j => t * c j) v u
        hv_nn hAv_le hu_nn hATu_ge
      have hl : Vec.vDot (fun j => t * c j) v = t * Vec.vDot c v :=
        Vec.vDot_smul_left t c v
      have hr : Vec.vDot (fun i => t * b i) u = t * Vec.vDot b u :=
        Vec.vDot_smul_left t b u
      rw [hl, hr] at hwd
      have hcv_le_bu : Vec.vDot c v ≤ Vec.vDot b u := Q.le_of_mul_le_mul_left hwd ht_pos
      exact False.elim ((Q.not_lt.mpr hcv_le_bu) hbu_lt_cv)

-- ============================================================================
-- PART 5: Constructive Separating Hyperplane Theorem for Finite Convex Hulls
-- ============================================================================

/-- **THEOREM 4E — Constructive Hyperplane Separation for Finite Convex Hulls (ALL `d m : Nat`)**:
    For ANY finite point family `p : Fin m → Vec d` and query point `x ∈ Q^d`,
    EITHER `x ∈ conv_Q(p)` OR there exists a constructive strict separating hyperplane
    `(a, β) ∈ Q^d × Q` with `a · p_i ≤ β` for all `i` and `β < a · x`. -/
theorem convex_hull_separation_all_d (d m : Nat) (p : Fin m → Vec d) (x : Vec d) :
    InConvHull p x ∨
      ∃ (a : Vec d) (β : Q),
        (∀ i : Fin m, Vec.vDot a (p i) ≤ β) ∧ β < Vec.vDot a x := by
  -- Express `InConvHull p x` as linear inequalities M w ≤ rhs in w : Fin m → Q:
  -- Block 1 (d rows):   ∑ w_i p_i k ≤ x k
  -- Block 2 (d rows):  -∑ w_i p_i k ≤ -x k
  -- Block 3 (m rows):  -w_i ≤ 0
  -- Block 4 (1 row):    ∑ w_i ≤ 1
  -- Block 5 (1 row):   -∑ w_i ≤ -1
  let R : Nat := (((d + d) + m) + 1) + 1
  let M : Fin R → Fin m → Q := fun row j =>
    Q.finLastCases
      (-(1 : Q))
      (Q.finLastCases
        (1 : Q)
        (Fin.addCases
          (Fin.addCases
            (fun k => p j k)
            (fun k => -p j k))
          (fun j0 => if j = j0 then -(1 : Q) else 0)))
      row
  let rhs : Fin R → Q := fun row =>
    Q.finLastCases
      (-(1 : Q))
      (Q.finLastCases
        (1 : Q)
        (Fin.addCases
          (Fin.addCases x (fun k => -x k))
          (fun _ => 0)))
      row
  rcases farkas_ineq_complete_all_mn m R M rhs with ⟨w, hw⟩ | ⟨y, hy_nn, hy_zero, hy_neg⟩
  · left
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · intro j0
      let r3 : Fin R := (Fin.natAdd (d + d) j0).castSucc.castSucc
      have hrow := hw r3
      have hl : Q.sumFin (fun j : Fin m => M r3 j * w j) = -w j0 := by
        have hc : Q.sumFin (fun j : Fin m => M r3 j * w j) =
                  Q.sumFin (fun j : Fin m => if j = j0 then -w j0 else 0) := by
          apply Q.sumFin_congr; intro j
          change Q.finLastCases _ _ (Fin.castSucc _) * w j = _
          simp only [Q.finLastCases_castSucc, Fin.addCases_right]
          by_cases hjj : j = j0
          · subst hjj; simp only [ite_true, Q.neg_mul, Q.one_mul]
          · simp only [hjj, ite_false, Q.zero_mul]
        rw [hc, Q.sumFin_single]
      have hr : rhs r3 = 0 := by
        change (Q.finLastCases _ _ (Fin.castSucc _) : Q) = 0
        simp only [Q.finLastCases_castSucc, Fin.addCases_right]
      rw [hl, hr] at hrow
      have := Q.neg_le_neg hrow
      rwa [Q.neg_neg, Q.neg_zero] at this
    · have hle1 : Q.sumFin w ≤ 1 := by
        let r4 : Fin R := (Fin.last ((d + d) + m)).castSucc
        have hrow := hw r4
        have hl : Q.sumFin (fun j : Fin m => M r4 j * w j) = Q.sumFin w := by
          apply Q.sumFin_congr; intro j
          change Q.finLastCases _ _ (Fin.castSucc _) * w j = w j
          simp only [Q.finLastCases_castSucc, Q.finLastCases_last, Q.one_mul]
        have hr : rhs r4 = 1 := by
          change (Q.finLastCases _ _ (Fin.castSucc _) : Q) = 1
          simp only [Q.finLastCases_castSucc, Q.finLastCases_last]
        rwa [hl, hr] at hrow
      have hge1 : 1 ≤ Q.sumFin w := by
        let r5 : Fin R := Fin.last (((d + d) + m) + 1)
        have hrow := hw r5
        have hl : Q.sumFin (fun j : Fin m => M r5 j * w j) = -Q.sumFin w := by
          rw [← Q.sumFin_neg]
          apply Q.sumFin_congr; intro j
          change Q.finLastCases _ _ (Fin.last _) * w j = -w j
          simp only [Q.finLastCases_last, Q.neg_mul, Q.one_mul]
        have hr : rhs r5 = -(1 : Q) := by
          change Q.finLastCases _ _ (Fin.last _) = -(1 : Q)
          simp only [Q.finLastCases_last]
        rw [hl, hr] at hrow
        have := Q.neg_le_neg hrow
        rwa [Q.neg_neg, Q.neg_neg] at this
      exact Q.le_antisymm hle1 hge1
    · funext k
      have hle : Q.sumFin (fun j : Fin m => w j * p j k) ≤ x k := by
        let r1 : Fin R := (Fin.castAdd m (Fin.castAdd d k)).castSucc.castSucc
        have hrow := hw r1
        have hl : Q.sumFin (fun j : Fin m => M r1 j * w j) = Q.sumFin (fun j : Fin m => w j * p j k) := by
          apply Q.sumFin_congr; intro j
          change Q.finLastCases _ _ (Fin.castSucc _) * w j = w j * p j k
          simp only [Q.finLastCases_castSucc, Fin.addCases_left, Q.mul_comm]
        have hr : rhs r1 = x k := by
          change Q.finLastCases _ _ (Fin.castSucc _) = x k
          simp only [Q.finLastCases_castSucc, Fin.addCases_left]
        rwa [hl, hr] at hrow
      have hge : x k ≤ Q.sumFin (fun j : Fin m => w j * p j k) := by
        let r2 : Fin R := (Fin.castAdd m (Fin.natAdd d k)).castSucc.castSucc
        have hrow := hw r2
        have hl : Q.sumFin (fun j : Fin m => M r2 j * w j) = -Q.sumFin (fun j : Fin m => w j * p j k) := by
          rw [← Q.sumFin_neg]
          apply Q.sumFin_congr; intro j
          change Q.finLastCases _ _ (Fin.castSucc _) * w j = -(w j * p j k)
          simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right]
          rw [Q.neg_mul, Q.mul_comm]
        have hr : rhs r2 = -x k := by
          change Q.finLastCases _ _ (Fin.castSucc _) = -x k
          simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right]
        rw [hl, hr] at hrow
        have := Q.neg_le_neg hrow
        rwa [Q.neg_neg, Q.neg_neg] at this
      exact Q.le_antisymm hle hge
  · -- Extract separating hyperplane (a, β) from Farkas certificate y
    right
    let uPos : Vec d := fun k => y (Fin.castAdd m (Fin.castAdd d k)).castSucc.castSucc
    let uNeg : Vec d := fun k => y (Fin.castAdd m (Fin.natAdd d k)).castSucc.castSucc
    let rW : Fin m → Q := fun j => y (Fin.natAdd (d + d) j).castSucc.castSucc
    let sPos : Q := y (Fin.last ((d + d) + m)).castSucc
    let sNeg : Q := y (Fin.last (((d + d) + m) + 1))
    let a : Vec d := fun k => uNeg k - uPos k
    let β : Q := sPos - sNeg
    have hsumR : ∀ f : Fin R → Q,
        Q.sumFin f =
          Q.sumFin (fun k : Fin d => f (Fin.castAdd m (Fin.castAdd d k)).castSucc.castSucc) +
          Q.sumFin (fun k : Fin d => f (Fin.castAdd m (Fin.natAdd d k)).castSucc.castSucc) +
          Q.sumFin (fun j : Fin m => f (Fin.natAdd (d + d) j).castSucc.castSucc) +
          f (Fin.last ((d + d) + m)).castSucc +
          f (Fin.last (((d + d) + m) + 1)) := by
      intro f
      rw [Q.sumFin_succ_last]
      congr 1
      rw [Q.sumFin_succ_last]
      congr 1
      rw [Q.sumFin_add_split]
      congr 1
      rw [Q.sumFin_add_split]
    refine ⟨a, β, ?_, ?_⟩
    · intro j0
      have h0 := hy_zero j0
      rw [hsumR] at h0
      have h1 : Q.sumFin (fun k : Fin d => uPos k * M (Fin.castAdd m (Fin.castAdd d k)).castSucc.castSucc j0) =
                Vec.vDot uPos (p j0) := by
        unfold Vec.vDot
        apply Q.sumFin_congr; intro k
        change uPos k * Q.finLastCases _ _ (Fin.castSucc _) = uPos k * p j0 k
        simp only [Q.finLastCases_castSucc, Fin.addCases_left]
      have h2 : Q.sumFin (fun k : Fin d => uNeg k * M (Fin.castAdd m (Fin.natAdd d k)).castSucc.castSucc j0) =
                -Vec.vDot uNeg (p j0) := by
        unfold Vec.vDot
        rw [← Q.sumFin_neg]
        apply Q.sumFin_congr; intro k
        change uNeg k * Q.finLastCases _ _ (Fin.castSucc _) = -(uNeg k * p j0 k)
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.mul_neg]
      have h3 : Q.sumFin (fun j : Fin m => rW j * M (Fin.natAdd (d + d) j).castSucc.castSucc j0) =
                -rW j0 := by
        have hc : Q.sumFin (fun j : Fin m => rW j * M (Fin.natAdd (d + d) j).castSucc.castSucc j0) =
                  Q.sumFin (fun j : Fin m => if j = j0 then -rW j0 else 0) := by
          apply Q.sumFin_congr; intro j
          change rW j * Q.finLastCases _ _ (Fin.castSucc _) = _
          simp only [Q.finLastCases_castSucc, Fin.addCases_right]
          by_cases hjj : j = j0
          · subst hjj; simp only [ite_true, Q.mul_neg, Q.mul_one]
          · have hne : j0 ≠ j := fun he => hjj he.symm
            simp only [hjj, hne, ite_false, Q.mul_zero]
        rw [hc, Q.sumFin_single]
      have h4 : sPos * M (Fin.last ((d + d) + m)).castSucc j0 = sPos := by
        change sPos * Q.finLastCases _ _ (Fin.castSucc _) = sPos
        simp only [Q.finLastCases_castSucc, Q.finLastCases_last, Q.mul_one]
      have h5 : sNeg * M (Fin.last (((d + d) + m) + 1)) j0 = -sNeg := by
        change sNeg * Q.finLastCases _ _ (Fin.last _) = -sNeg
        simp only [Q.finLastCases_last, Q.mul_neg, Q.mul_one]
      change Q.sumFin (fun k : Fin d => uPos k * M _ _) +
             Q.sumFin (fun k : Fin d => uNeg k * M _ _) +
             Q.sumFin (fun j : Fin m => rW j * M _ _) +
             sPos * M _ _ + sNeg * M _ _ = 0 at h0
      rw [h1, h2, h3, h4, h5] at h0
      have ha_dot : Vec.vDot a (p j0) = Vec.vDot uNeg (p j0) - Vec.vDot uPos (p j0) := by
        unfold Vec.vDot a
        rw [← Q.sumFin_sub]
        exact Q.sumFin_congr (fun k => Q.sub_mul (uNeg k) (uPos k) (p j0 k))
      have heq : β - Vec.vDot a (p j0) = rW j0 := by
        rw [ha_dot]
        dsimp only [β]
        have hre : (sPos - sNeg) - (Vec.vDot uNeg (p j0) - Vec.vDot uPos (p j0)) - rW j0 = 0 := by
          simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg] at h0 ⊢
          rw [← h0]
          ac_rfl
        have hadd := congrArg (· + rW j0) hre
        simpa only [Q.sub_add_cancel, Q.zero_add] using hadd
      have hr_nn : 0 ≤ rW j0 := hy_nn _
      exact Q.sub_nonneg.mp (heq ▸ hr_nn)
    · rw [hsumR] at hy_neg
      have h1 : Q.sumFin (fun k : Fin d => uPos k * rhs (Fin.castAdd m (Fin.castAdd d k)).castSucc.castSucc) =
                Vec.vDot uPos x := by
        unfold Vec.vDot
        apply Q.sumFin_congr; intro k
        change uPos k * Q.finLastCases _ _ (Fin.castSucc _) = uPos k * x k
        simp only [Q.finLastCases_castSucc, Fin.addCases_left]
      have h2 : Q.sumFin (fun k : Fin d => uNeg k * rhs (Fin.castAdd m (Fin.natAdd d k)).castSucc.castSucc) =
                -Vec.vDot uNeg x := by
        unfold Vec.vDot
        rw [← Q.sumFin_neg]
        apply Q.sumFin_congr; intro k
        change uNeg k * Q.finLastCases _ _ (Fin.castSucc _) = -(uNeg k * x k)
        simp only [Q.finLastCases_castSucc, Fin.addCases_left, Fin.addCases_right, Q.mul_neg]
      have h3 : Q.sumFin (fun j : Fin m => rW j * rhs (Fin.natAdd (d + d) j).castSucc.castSucc) = 0 := by
        have hc : Q.sumFin (fun j : Fin m => rW j * rhs (Fin.natAdd (d + d) j).castSucc.castSucc) =
                  Q.sumFin (fun _ : Fin m => (0 : Q)) := by
          apply Q.sumFin_congr; intro j
          change rW j * Q.finLastCases _ _ (Fin.castSucc _) = 0
          simp only [Q.finLastCases_castSucc, Fin.addCases_right, Q.mul_zero]
        rw [hc, Q.sumFin_zero]
      have h4 : sPos * rhs (Fin.last ((d + d) + m)).castSucc = sPos := by
        change sPos * Q.finLastCases _ _ (Fin.castSucc _) = sPos
        simp only [Q.finLastCases_castSucc, Q.finLastCases_last, Q.mul_one]
      have h5 : sNeg * rhs (Fin.last (((d + d) + m) + 1)) = -sNeg := by
        change sNeg * Q.finLastCases _ _ (Fin.last _) = -sNeg
        simp only [Q.finLastCases_last, Q.mul_neg, Q.mul_one]
      change Q.sumFin (fun k : Fin d => uPos k * rhs _) +
             Q.sumFin (fun k : Fin d => uNeg k * rhs _) +
             Q.sumFin (fun j : Fin m => rW j * rhs _) +
             sPos * rhs _ + sNeg * rhs _ < 0 at hy_neg
      rw [h1, h2, h3, h4, h5, Q.add_zero] at hy_neg
      have ha_dot : Vec.vDot a x = Vec.vDot uNeg x - Vec.vDot uPos x := by
        unfold Vec.vDot a
        rw [← Q.sumFin_sub]
        exact Q.sumFin_congr (fun k => Q.sub_mul (uNeg k) (uPos k) (x k))
      have hdiff : β - Vec.vDot a x = Vec.vDot uPos x + -Vec.vDot uNeg x + sPos + -sNeg := by
        rw [ha_dot]
        dsimp only [β]
        simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
        ac_rfl
      have hneg : β - Vec.vDot a x < 0 := hdiff ▸ hy_neg
      have hpos : 0 < Vec.vDot a x - β := by
        rw [← Q.neg_sub]
        exact Q.neg_pos.mpr hneg
      exact Q.sub_pos.mp hpos

end ConvexGeom
