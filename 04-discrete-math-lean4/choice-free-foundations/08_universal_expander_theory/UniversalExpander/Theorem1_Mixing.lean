-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import UniversalExpander.Rat
import UniversalExpander.Graph

/-!
# Theorem 1: Sharpened Alon–Chung Expander Mixing Lemma & Hoffman–Alon Independent Set Bound

100% choice-free `Init`-only Lean 4 proof for ALL finite `d`-regular graphs `G` on `n > 0`
vertices over exact rationals `Q` (zero square roots, zero real numbers, zero `Classical.choice`).

Main results:
- `spectral_bilinear_bound`: Constructive zero-sqrt rational polarization lifting the
  quadratic-form bound `|⟨h, A h⟩| ≤ λ ‖h‖²` on `1^⊥` to `⟨f, A g⟩² ≤ λ² ‖f‖² ‖g‖²`.
- `spectral_opnorm_implies_quad`: Operator-norm bound `‖A f‖² ≤ λ² ‖f‖²` implies quadratic bound.
- `expander_mixing_lemma_sharp`:
    `(n · e(S, T) - d |S| |T|)² ≤ λ² |S|(n - |S|) |T|(n - |T|)`.
- `expander_mixing_lemma_opnorm`: Same theorem from the operator-norm spectral bound.
- `expander_mixing_upper_same`: One-sided upper bound `n · e(S, S) - d |S|² ≤ λ |S|(n - |S|)`.
- `hoffman_alon_independent_set`: If `e(S, S) = 0`, then `(d + λ) |S| ≤ λ n`.
-/

namespace UniversalExpander
namespace RegGraph

variable {n d : Nat}

/-- Zero-mean predicate `f ⊥ 1`: `Σ_v f(v) ≈ 0`. -/
def ZeroMean (f : Fin n → Q) : Prop :=
  sumFinQ n f ≈ 0

/-- Constructive one-sided upper spectral-gap bound on `1^⊥`: `⟨f, A f⟩ ≤ λ ‖f‖²`. -/
def HasUpperSpectralBound (G : RegGraph n d) (lam : Q) : Prop :=
  ∀ f : Fin n → Q, ZeroMean f → quadFormQ G f f ≤q lam * normSqQ f

/-- Constructive one-sided lower spectral bound on `1^⊥`: `-λ ‖f‖² ≤ ⟨f, A f⟩`. -/
def HasLowerSpectralBound (G : RegGraph n d) (lam : Q) : Prop :=
  ∀ f : Fin n → Q, ZeroMean f → -(lam * normSqQ f) ≤q quadFormQ G f f

/-- Constructive two-sided quadratic-form spectral bound on `1^⊥`: `|⟨f, A f⟩| ≤ λ ‖f‖²`. -/
def HasSpectralGapQuad (G : RegGraph n d) (lam : Q) : Prop :=
  HasUpperSpectralBound G lam ∧ HasLowerSpectralBound G lam

/-- Constructive operator-norm spectral bound on `1^⊥`: `‖A f‖² ≤ λ² ‖f‖²`. -/
def HasSpectralGapOpNorm (G : RegGraph n d) (lam : Q) : Prop :=
  ∀ f : Fin n → Q, ZeroMean f → normSqQ (adjOpQ G f) ≤q (lam * lam) * normSqQ f

/-- Squared-bound equivalence helper: for `0 ≤ B`, `A^2 ≤ B^2 → -B ≤ A ∧ A ≤ B`. -/
private theorem abs_le_of_sq_le_sq {A B : Q} (hB : (0 : Q) ≤q B) (hsq : A * A ≤q B * B) :
    -B ≤q A ∧ A ≤q B := by
  have hdiff : (0 : Q) ≤q (B - A) * (B + A) :=
    Q.le_congr (Q.eq_refl 0) (Q.eq_symm (Q.diff_sq B A)) (Q.sub_nonneg_of_le hsq)
  constructor
  · by_cases h1 : -B ≤q A
    · exact h1
    · exfalso
      have hlt : A <q -B := by
        cases Q.lt_or_le A (-B) with
        | inl h => exact h
        | inr h => exact False.elim (h1 h)
      have hBpos : (0 : Q) <q B - A := by
        have hlt' : A.num * B.denI < (-B.num) * A.denI := by
          unfold Q.lt at hlt; simp only [Q.neg_num, Q.neg_denI] at hlt; exact hlt
        have hB' : 0 ≤ B.num := (Q.nonneg_iff B).1 hB
        unfold Q.lt
        simp only [Q.zero_num, Q.zero_denI, Q.sub_num, Q.sub_denI, Int.zero_mul, Int.mul_one, Int.neg_mul]
        have h1 : 0 ≤ B.num * A.denI := Q.int_mul_nonneg hB' A.denI_nonneg
        rw [Int.neg_mul] at hlt'
        omega
      have hBA_neg : B + A <q 0 := by
        unfold Q.lt at hlt ⊢
        simp only [Q.add_num, Q.add_denI, Q.zero_num, Q.zero_denI, Q.neg_num, Q.neg_denI,
                   Int.mul_one, Int.zero_mul, Int.neg_mul] at hlt ⊢
        omega
      have hprod_neg : (B - A) * (B + A) <q 0 := by
        rw [Q.pos_iff] at hBpos
        unfold Q.lt at hBA_neg ⊢
        simp only [Q.mul_num, Q.mul_denI, Q.zero_num, Q.zero_denI, Int.mul_one, Int.zero_mul] at hBA_neg ⊢
        have h1 : (B - A).num * (-(B + A).num) > 0 := Q.int_mul_pos hBpos (by omega)
        rw [Int.mul_neg] at h1; omega
      exact Q.not_lt_of_le hdiff hprod_neg
  · by_cases h1 : A ≤q B
    · exact h1
    · exfalso
      have hlt : B <q A := by
        cases Q.lt_or_le B A with
        | inl h => exact h
        | inr h => exact False.elim (h1 h)
      have hBA_pos : (0 : Q) <q B + A := by
        have hposA : (0 : Q) <q A := Q.lt_of_le_of_lt hB hlt
        unfold Q.lt at hposA ⊢
        have hB' : 0 ≤ B.num := (Q.nonneg_iff B).1 hB
        simp only [Q.add_num, Q.add_denI, Q.zero_num, Q.zero_denI, Int.zero_mul, Int.mul_one] at hposA ⊢
        have t1 : 0 ≤ B.num * A.denI := Q.int_mul_nonneg hB' A.denI_nonneg
        have t2 : 0 < A.num * B.denI := Q.int_mul_pos hposA B.denI_pos
        omega
      have hsub_neg : B - A <q 0 := by
        unfold Q.lt at hlt ⊢
        simp only [Q.sub_num, Q.sub_denI, Q.zero_num, Q.zero_denI, Int.mul_one, Int.zero_mul, Int.neg_mul] at hlt ⊢
        omega
      have hprod_neg : (B - A) * (B + A) <q 0 := by
        rw [Q.pos_iff] at hBA_pos
        unfold Q.lt at hsub_neg ⊢
        simp only [Q.mul_num, Q.mul_denI, Q.zero_num, Q.zero_denI, Int.mul_one, Int.zero_mul] at hsub_neg ⊢
        have h1 : (-(B - A).num) * (B + A).num > 0 := Q.int_mul_pos (by omega) hBA_pos
        rw [Int.neg_mul] at h1; omega
      exact Q.not_lt_of_le hdiff hprod_neg

/-- Operator-norm spectral bound implies the two-sided quadratic-form spectral bound (via Cauchy–Schwarz). -/
theorem spectral_opnorm_implies_quad (G : RegGraph n d) {lam : Q}
    (hlam : (0 : Q) ≤q lam) (hop : HasSpectralGapOpNorm G lam) :
    HasSpectralGapQuad G lam := by
  have hboth : ∀ f : Fin n → Q, ZeroMean f →
      -(lam * normSqQ f) ≤q quadFormQ G f f ∧ quadFormQ G f f ≤q lam * normSqQ f := by
    intro f hf
    have hcs : quadFormQ G f f * quadFormQ G f f ≤q normSqQ f * normSqQ (adjOpQ G f) :=
      SumFinQ.cauchy_schwarz f (adjOpQ G f)
    have hbound : normSqQ f * normSqQ (adjOpQ G f) ≤q normSqQ f * ((lam * lam) * normSqQ f) :=
      Q.mul_le_mul_of_nonneg_left (hop f hf) (normSqQ_nonneg f)
    have hrearr : normSqQ f * ((lam * lam) * normSqQ f) ≈ (lam * normSqQ f) * (lam * normSqQ f) := by
      calc normSqQ f * ((lam * lam) * normSqQ f)
          ≈ (normSqQ f * (lam * lam)) * normSqQ f := Q.eq_symm (Q.mul_assoc _ _ _)
        _ ≈ ((lam * lam) * normSqQ f) * normSqQ f := Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)
        _ ≈ (lam * (lam * normSqQ f)) * normSqQ f := Q.mul_congr (Q.mul_assoc _ _ _) (Q.eq_refl _)
        _ ≈ (lam * (normSqQ f * lam)) * normSqQ f := Q.mul_congr (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)) (Q.eq_refl _)
        _ ≈ ((lam * normSqQ f) * lam) * normSqQ f := Q.mul_congr (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.eq_refl _)
        _ ≈ (lam * normSqQ f) * (lam * normSqQ f) := Q.mul_assoc _ _ _
    exact abs_le_of_sq_le_sq (Q.mul_nonneg hlam (normSqQ_nonneg f))
      (Q.le_trans hcs (Q.le_congr (Q.eq_refl _) hrearr hbound))
  exact ⟨fun f hf => (hboth f hf).2, fun f hf => (hboth f hf).1⟩

/-- Constructive Zero-Sqrt Rational Polarization:
From the two-sided quadratic-form bound `|⟨h, A h⟩| ≤ λ ‖h‖²` on `1^⊥`, we obtain
`⟨f, A g⟩² ≤ λ² ‖f‖² ‖g‖²` for all `f, g ⊥ 1`, with ZERO square roots and ZERO `Classical.choice`! -/
theorem spectral_bilinear_bound (G : RegGraph n d) {lam : Q}
    (hlam : (0 : Q) ≤q lam) (hspec : HasSpectralGapQuad G lam)
    {f g : Fin n → Q} (hf : ZeroMean f) (hg : ZeroMean g) :
    quadFormQ G f g * quadFormQ G f g ≤q (lam * lam) * (normSqQ f * normSqQ g) := by
  let a := normSqQ f
  let b := normSqQ g
  let c := quadFormQ G f g
  have ha : (0 : Q) ≤q a := normSqQ_nonneg f
  have hb : (0 : Q) ≤q b := normSqQ_nonneg g
  -- For any rationals x, y ≥ 0: 2 * x * y * |c| ≤ lam * (x^2 * a + y^2 * b)
  have hpol : ∀ x y : Q, (0 : Q) ≤q x → (0 : Q) ≤q y →
      (Q.ofInt 2) * ((x * y) * c.abs) ≤q lam * ((x * x) * a + (y * y) * b) := by
    intro x y hx hy
    let hp : Fin n → Q := fun u => x * f u + y * g u
    let hm : Fin n → Q := fun u => x * f u - y * g u
    have hzm_p : ZeroMean hp := by
      unfold ZeroMean
      calc sumFinQ n hp
          ≈ sumFinQ n (fun u => x * f u) + sumFinQ n (fun u => y * g u) := SumFinQ.add _ _
        _ ≈ x * sumFinQ n f + y * sumFinQ n g := Q.add_congr (SumFinQ.mul_left x f) (SumFinQ.mul_left y g)
        _ ≈ x * 0 + y * 0 := Q.add_congr (Q.mul_congr (Q.eq_refl x) hf) (Q.mul_congr (Q.eq_refl y) hg)
        _ ≈ (0 : Q) + 0 := Q.add_congr (Q.mul_zero x) (Q.mul_zero y)
        _ ≈ (0 : Q) := Q.add_zero 0
    have hzm_m : ZeroMean hm := by
      unfold ZeroMean
      calc sumFinQ n hm
          ≈ sumFinQ n (fun u => x * f u) - sumFinQ n (fun u => y * g u) := SumFinQ.sub _ _
        _ ≈ x * sumFinQ n f - y * sumFinQ n g := Q.sub_congr (SumFinQ.mul_left x f) (SumFinQ.mul_left y g)
        _ ≈ x * 0 - y * 0 := Q.sub_congr (Q.mul_congr (Q.eq_refl x) hf) (Q.mul_congr (Q.eq_refl y) hg)
        _ ≈ (0 : Q) - 0 := Q.sub_congr (Q.mul_zero x) (Q.mul_zero y)
        _ ≈ (0 : Q) := Q.sub_zero 0
    -- Norm parallelogram identity: ‖hp‖² + ‖hm‖² ≈ 2 * (x² a + y² b)
    have hnorm_sum : normSqQ hp + normSqQ hm ≈ (Q.ofInt 2) * ((x * x) * a + (y * y) * b) := by
      have h1 : normSqQ hp + normSqQ hm ≈
          sumFinQ n (fun u => (x * f u + y * g u) * (x * f u + y * g u) +
                              (x * f u - y * g u) * (x * f u - y * g u)) :=
        Q.eq_symm (SumFinQ.add _ _)
      have h2 : ∀ u : Fin n,
          (x * f u + y * g u) * (x * f u + y * g u) + (x * f u - y * g u) * (x * f u - y * g u) ≈
          (Q.ofInt 2) * ((x * x) * (f u * f u) + (y * y) * (g u * g u)) := by
        intro u
        have s1 := Q.add_congr (Q.sq_add (x * f u) (y * g u)) (Q.sq_sub (x * f u) (y * g u))
        have s2 : (((x * f u) * (x * f u) + (y * g u) * (y * g u)) + (Q.ofInt 2) * ((x * f u) * (y * g u))) +
                  (((x * f u) * (x * f u) + (y * g u) * (y * g u)) - (Q.ofInt 2) * ((x * f u) * (y * g u))) ≈
                  (Q.ofInt 2) * ((x * f u) * (x * f u) + (y * g u) * (y * g u)) :=
          Q.eq_trans (Q.add_add_add_comm _ _ _ _)
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_neg _))
              (Q.eq_trans (Q.add_zero _) (Q.eq_symm (Q.two_mul _))))
        have px : (x * f u) * (x * f u) ≈ (x * x) * (f u * f u) :=
          Q.eq_trans (Q.mul_assoc x (f u) (x * f u))
            (Q.eq_trans (Q.mul_congr (Q.eq_refl x)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc (f u) x (f u)))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm (f u) x) (Q.eq_refl _)) (Q.mul_assoc x (f u) (f u)))))
              (Q.eq_symm (Q.mul_assoc x x (f u * f u))))
        have py : (y * g u) * (y * g u) ≈ (y * y) * (g u * g u) :=
          Q.eq_trans (Q.mul_assoc y (g u) (y * g u))
            (Q.eq_trans (Q.mul_congr (Q.eq_refl y)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc (g u) y (g u)))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm (g u) y) (Q.eq_refl _)) (Q.mul_assoc y (g u) (g u)))))
              (Q.eq_symm (Q.mul_assoc y y (g u * g u))))
        exact Q.eq_trans s1 (Q.eq_trans s2 (Q.mul_congr (Q.eq_refl _) (Q.add_congr px py)))
      calc normSqQ hp + normSqQ hm
          ≈ sumFinQ n (fun u => (Q.ofInt 2) * ((x * x) * (f u * f u) + (y * y) * (g u * g u))) :=
              Q.eq_trans h1 (SumFinQ.congr h2)
        _ ≈ (Q.ofInt 2) * sumFinQ n (fun u => (x * x) * (f u * f u) + (y * y) * (g u * g u)) :=
              SumFinQ.mul_left _ _
        _ ≈ (Q.ofInt 2) * ((x * x) * a + (y * y) * b) :=
              Q.mul_congr (Q.eq_refl _)
                (Q.eq_trans (SumFinQ.add _ _) (Q.add_congr (SumFinQ.mul_left _ _) (SumFinQ.mul_left _ _)))
    -- Polarization identity: ⟨hp, A hp⟩ - ⟨hm, A hm⟩ ≈ 4 x y c
    have hq_diff : quadFormQ G hp hp - quadFormQ G hm hm ≈ (Q.ofInt 2) * ((Q.ofInt 2) * ((x * y) * c)) := by
      have expand_p : quadFormQ G hp hp ≈
          ((x * x) * quadFormQ G f f + (y * y) * quadFormQ G g g) + (Q.ofInt 2) * ((x * y) * c) := by
        have p1 := quadFormQ_add_left G (fun u => x * f u) (fun u => y * g u) hp
        have p2 := Q.add_congr
          (quadFormQ_add_right G (fun u => x * f u) (fun u => x * f u) (fun u => y * g u))
          (quadFormQ_add_right G (fun u => y * g u) (fun u => x * f u) (fun u => y * g u))
        have tff : quadFormQ G (fun u => x * f u) (fun u => x * f u) ≈ (x * x) * quadFormQ G f f :=
          Q.eq_trans (quadFormQ_smul_left G x f _)
            (Q.eq_trans (Q.mul_congr (Q.eq_refl x) (quadFormQ_smul_right G f x f)) (Q.eq_symm (Q.mul_assoc x x _)))
        have tgg : quadFormQ G (fun u => y * g u) (fun u => y * g u) ≈ (y * y) * quadFormQ G g g :=
          Q.eq_trans (quadFormQ_smul_left G y g _)
            (Q.eq_trans (Q.mul_congr (Q.eq_refl y) (quadFormQ_smul_right G g y g)) (Q.eq_symm (Q.mul_assoc y y _)))
        have tfg : quadFormQ G (fun u => x * f u) (fun u => y * g u) ≈ (x * y) * c :=
          Q.eq_trans (quadFormQ_smul_left G x f _)
            (Q.eq_trans (Q.mul_congr (Q.eq_refl x) (quadFormQ_smul_right G f y g)) (Q.eq_symm (Q.mul_assoc x y c)))
        have tgf : quadFormQ G (fun u => y * g u) (fun u => x * f u) ≈ (x * y) * c :=
          Q.eq_trans (quadFormQ_symm G _ _) tfg
        have p3 := Q.add_congr (Q.add_congr tff tfg) (Q.add_congr tgf tgg)
        have p4 := Q.eq_trans (Q.add_add_add_comm ((x * x) * quadFormQ G f f) ((x * y) * c) ((x * y) * c) ((y * y) * quadFormQ G g g))
          (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm ((x * y) * c) ((y * y) * quadFormQ G g g)))
            (Q.eq_trans (Q.add_add_add_comm ((x * x) * quadFormQ G f f) ((x * y) * c) ((y * y) * quadFormQ G g g) ((x * y) * c))
              (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.two_mul ((x * y) * c))))))
        exact Q.eq_trans p1 (Q.eq_trans p2 (Q.eq_trans p3 p4))
      have expand_m : quadFormQ G hm hm ≈
          ((x * x) * quadFormQ G f f + (y * y) * quadFormQ G g g) - (Q.ofInt 2) * ((x * y) * c) := by
        have p1 := quadFormQ_sub_left G (fun u => x * f u) (fun u => y * g u) hm
        have p2 := Q.sub_congr
          (quadFormQ_sub_right G (fun u => x * f u) (fun u => x * f u) (fun u => y * g u))
          (quadFormQ_sub_right G (fun u => y * g u) (fun u => x * f u) (fun u => y * g u))
        have tff : quadFormQ G (fun u => x * f u) (fun u => x * f u) ≈ (x * x) * quadFormQ G f f :=
          Q.eq_trans (quadFormQ_smul_left G x f _)
            (Q.eq_trans (Q.mul_congr (Q.eq_refl x) (quadFormQ_smul_right G f x f)) (Q.eq_symm (Q.mul_assoc x x _)))
        have tgg : quadFormQ G (fun u => y * g u) (fun u => y * g u) ≈ (y * y) * quadFormQ G g g :=
          Q.eq_trans (quadFormQ_smul_left G y g _)
            (Q.eq_trans (Q.mul_congr (Q.eq_refl y) (quadFormQ_smul_right G g y g)) (Q.eq_symm (Q.mul_assoc y y _)))
        have tfg : quadFormQ G (fun u => x * f u) (fun u => y * g u) ≈ (x * y) * c :=
          Q.eq_trans (quadFormQ_smul_left G x f _)
            (Q.eq_trans (Q.mul_congr (Q.eq_refl x) (quadFormQ_smul_right G f y g)) (Q.eq_symm (Q.mul_assoc x y c)))
        have tgf : quadFormQ G (fun u => y * g u) (fun u => x * f u) ≈ (x * y) * c :=
          Q.eq_trans (quadFormQ_symm G _ _) tfg
        have p3 := Q.sub_congr (Q.sub_congr tff tfg) (Q.sub_congr tgf tgg)
        let A := (x * x) * quadFormQ G f f
        let B := (y * y) * quadFormQ G g g
        let K := (x * y) * c
        have p4 : (A - K) - (K - B) ≈ (A + B) - (Q.ofInt 2) * K :=
          Q.eq_trans (Q.add_congr (Q.eq_refl (A - K)) (Q.neg_sub K B))
            (Q.eq_trans (Q.add_add_add_comm A (-K) B (-K))
              (Q.add_congr (Q.eq_refl _)
                (Q.eq_trans (Q.eq_symm (Q.neg_add K K)) (Q.neg_congr (Q.eq_symm (Q.two_mul K))))))
        exact Q.eq_trans p1 (Q.eq_trans p2 (Q.eq_trans p3 p4))
      let S := (x * x) * quadFormQ G f f + (y * y) * quadFormQ G g g
      let K := (Q.ofInt 2) * ((x * y) * c)
      have hsub2 : (S + K) - (S - K) ≈ (Q.ofInt 2) * K := by
        calc (S + K) - (S - K)
            ≈ (S + K) + (K - S) := Q.add_congr (Q.eq_refl _) (Q.neg_sub S K)
          _ ≈ (S + (-S)) + (K + K) := by
              calc (S + K) + (K + (-S))
                  ≈ (S + K) + ((-S) + K) := Q.add_congr (Q.eq_refl _) (Q.add_comm K (-S))
                _ ≈ (S + (-S)) + (K + K) := Q.add_add_add_comm S K (-S) K
          _ ≈ 0 + (K + K) := Q.add_congr (Q.add_neg S) (Q.eq_refl _)
          _ ≈ K + K := Q.zero_add _
          _ ≈ (Q.ofInt 2) * K := Q.eq_symm (Q.two_mul K)
      exact Q.eq_trans (Q.sub_congr expand_p expand_m) hsub2
    -- Upper and lower bounds on ⟨hp, A hp⟩ - ⟨hm, A hm⟩
    have hup1 : quadFormQ G hp hp ≤q lam * normSqQ hp := hspec.1 hp hzm_p
    have hlo1 : -(lam * normSqQ hm) ≤q quadFormQ G hm hm := hspec.2 hm hzm_m
    have hlo1' : -quadFormQ G hm hm ≤q lam * normSqQ hm :=
      Q.le_congr (Q.eq_refl _) (Q.neg_neg _) (Q.neg_le_neg hlo1)
    have hbound_pos : (Q.ofInt 2) * ((Q.ofInt 2) * ((x * y) * c)) ≤q
        (Q.ofInt 2) * (lam * ((x * x) * a + (y * y) * b)) := by
      have h1 : quadFormQ G hp hp - quadFormQ G hm hm ≤q lam * normSqQ hp + lam * normSqQ hm :=
        Q.add_le_add hup1 hlo1'
      have h2 : lam * normSqQ hp + lam * normSqQ hm ≈
          (Q.ofInt 2) * (lam * ((x * x) * a + (y * y) * b)) :=
        Q.eq_trans (Q.eq_symm (Q.left_distrib lam (normSqQ hp) (normSqQ hm)))
          (Q.eq_trans (Q.mul_congr (Q.eq_refl lam) hnorm_sum)
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc lam (Q.ofInt 2) _))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm lam (Q.ofInt 2)) (Q.eq_refl _))
                (Q.mul_assoc (Q.ofInt 2) lam _))))
      exact Q.le_congr hq_diff h2 h1
    have hup2 : quadFormQ G hm hm ≤q lam * normSqQ hm := hspec.1 hm hzm_m
    have hlo2 : -(lam * normSqQ hp) ≤q quadFormQ G hp hp := hspec.2 hp hzm_p
    have hlo2' : -quadFormQ G hp hp ≤q lam * normSqQ hp :=
      Q.le_congr (Q.eq_refl _) (Q.neg_neg _) (Q.neg_le_neg hlo2)
    have hbound_neg : (Q.ofInt 2) * ((Q.ofInt 2) * ((x * y) * (-c))) ≤q
        (Q.ofInt 2) * (lam * ((x * x) * a + (y * y) * b)) := by
      have h1 : quadFormQ G hm hm - quadFormQ G hp hp ≤q lam * normSqQ hm + lam * normSqQ hp :=
        Q.add_le_add hup2 hlo2'
      have hneg_diff : quadFormQ G hm hm - quadFormQ G hp hp ≈ (Q.ofInt 2) * ((Q.ofInt 2) * ((x * y) * (-c))) := by
        calc quadFormQ G hm hm - quadFormQ G hp hp
            ≈ -(quadFormQ G hp hp - quadFormQ G hm hm) := Q.eq_symm (Q.neg_sub _ _)
          _ ≈ -((Q.ofInt 2) * ((Q.ofInt 2) * ((x * y) * c))) := Q.neg_congr hq_diff
          _ ≈ (Q.ofInt 2) * (-((Q.ofInt 2) * ((x * y) * c))) := Q.eq_symm (Q.mul_neg _ _)
          _ ≈ (Q.ofInt 2) * ((Q.ofInt 2) * (-((x * y) * c))) := Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_neg _ _))
          _ ≈ (Q.ofInt 2) * ((Q.ofInt 2) * ((x * y) * (-c))) := Q.mul_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_neg _ _)))
      have h2 : lam * normSqQ hm + lam * normSqQ hp ≈
          (Q.ofInt 2) * (lam * ((x * x) * a + (y * y) * b)) :=
        Q.eq_trans (Q.add_comm _ _)
          (Q.eq_trans (Q.eq_symm (Q.left_distrib lam (normSqQ hp) (normSqQ hm)))
            (Q.eq_trans (Q.mul_congr (Q.eq_refl lam) hnorm_sum)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc lam (Q.ofInt 2) _))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm lam (Q.ofInt 2)) (Q.eq_refl _))
                  (Q.mul_assoc (Q.ofInt 2) lam _)))))
      exact Q.le_congr hneg_diff h2 h1
    have h2pos : (0 : Q) <q Q.ofInt 2 := by rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
    by_cases hc : (0 : Q) ≤q c
    · have habs := Q.abs_eq_self_of_nonneg hc
      have hle := Q.le_of_mul_le_mul_left hbound_pos h2pos
      exact Q.le_congr (Q.mul_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) (Q.eq_symm habs))) (Q.eq_refl _) hle
    · have hc_le : c ≤q 0 := by
        cases Q.le_total c 0 with
        | inl h => exact h
        | inr h => exact False.elim (hc h)
      have habs := Q.abs_eq_neg_of_nonpos hc_le
      have hle := Q.le_of_mul_le_mul_left hbound_neg h2pos
      exact Q.le_congr (Q.mul_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) (Q.eq_symm habs))) (Q.eq_refl _) hle
  -- Now eliminate square roots with the exact rational substitution x = |c|, y = lam * a!
  by_cases hlam0 : (0 : Q) <q lam
  · by_cases ha0 : (0 : Q) <q a
    · have hkey := hpol c.abs (lam * a) (Q.abs_nonneg c) (Q.mul_nonneg hlam ha)
      -- LHS = 2 * |c| * (lam * a) * |c| ≈ (lam * a) * (2 * c^2)
      -- RHS = lam * (|c|^2 * a + (lam * a)^2 * b) ≈ (lam * a) * (c^2 + lam^2 * a * b)
      have hlhs : (Q.ofInt 2) * ((c.abs * (lam * a)) * c.abs) ≈ (lam * a) * (c * c + c * c) := by
        calc (Q.ofInt 2) * ((c.abs * (lam * a)) * c.abs)
            ≈ (Q.ofInt 2) * ((lam * a) * (c.abs * c.abs)) :=
              Q.mul_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_assoc c.abs (lam * a) c.abs)
                (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm (lam * a) c.abs))
                  (Q.eq_trans (Q.eq_symm (Q.mul_assoc c.abs c.abs (lam * a))) (Q.mul_comm _ _))))
          _ ≈ (Q.ofInt 2) * ((lam * a) * (c * c)) :=
              Q.mul_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) (Q.abs_sq c))
          _ ≈ ((lam * a) * (Q.ofInt 2)) * (c * c) :=
              Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _))
          _ ≈ (lam * a) * ((Q.ofInt 2) * (c * c)) := Q.mul_assoc _ _ _
          _ ≈ (lam * a) * (c * c + c * c) := Q.mul_congr (Q.eq_refl _) (Q.two_mul (c * c))
      have hrhs : lam * ((c.abs * c.abs) * a + ((lam * a) * (lam * a)) * b) ≈
          (lam * a) * (c * c + (lam * lam) * (a * b)) := by
        have t1 : (c.abs * c.abs) * a ≈ a * (c * c) :=
          Q.eq_trans (Q.mul_congr (Q.abs_sq c) (Q.eq_refl a)) (Q.mul_comm _ _)
        have t2 : ((lam * a) * (lam * a)) * b ≈ a * ((lam * lam) * (a * b)) := by
          calc ((lam * a) * (lam * a)) * b
              ≈ (lam * (a * (lam * a))) * b := Q.mul_congr (Q.mul_assoc _ _ _) (Q.eq_refl _)
            _ ≈ (lam * ((lam * a) * a)) * b := Q.mul_congr (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)) (Q.eq_refl _)
            _ ≈ (lam * (lam * (a * a))) * b := Q.mul_congr (Q.mul_congr (Q.eq_refl _) (Q.mul_assoc _ _ _)) (Q.eq_refl _)
            _ ≈ ((lam * lam) * (a * a)) * b := Q.mul_congr (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.eq_refl _)
            _ ≈ (lam * lam) * ((a * a) * b) := Q.mul_assoc _ _ _
            _ ≈ (lam * lam) * (a * (a * b)) := Q.mul_congr (Q.eq_refl _) (Q.mul_assoc _ _ _)
            _ ≈ ((lam * lam) * a) * (a * b) := Q.eq_symm (Q.mul_assoc _ _ _)
            _ ≈ (a * (lam * lam)) * (a * b) := Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)
            _ ≈ a * ((lam * lam) * (a * b)) := Q.mul_assoc _ _ _
        calc lam * ((c.abs * c.abs) * a + ((lam * a) * (lam * a)) * b)
            ≈ lam * (a * (c * c) + a * ((lam * lam) * (a * b))) := Q.mul_congr (Q.eq_refl _) (Q.add_congr t1 t2)
          _ ≈ lam * (a * (c * c + (lam * lam) * (a * b))) := Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.left_distrib _ _ _))
          _ ≈ (lam * a) * (c * c + (lam * lam) * (a * b)) := Q.eq_symm (Q.mul_assoc _ _ _)
      have hmul := Q.le_congr hlhs hrhs hkey
      have hcancel := Q.le_of_mul_le_mul_left hmul (Q.mul_pos hlam0 ha0)
      have hsub := Q.add_le_add_right hcancel (-(c * c))
      exact Q.le_congr (Q.add_sub_cancel (c * c) (c * c))
        (Q.eq_trans (Q.add_comm _ _) (Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _))
          (Q.eq_trans (Q.add_congr (Q.neg_add_self (c * c)) (Q.eq_refl _)) (Q.zero_add _)))) hsub
    · -- Case a = 0: then f ≡ 0, so c = 0!
      have ha_zero : a ≈ 0 := by
        cases Q.lt_or_le 0 a with
        | inl h => exact False.elim (ha0 h)
        | inr h => exact Q.le_antisymm h ha
      have hf_zero : ∀ u, f u ≈ 0 := by
        intro u
        have hsq0 := SumFinQ.eq_zero_of_sum_eq_zero (fun v => Q.sq_nonneg (f v)) ha_zero u
        rw [Q.eq_zero_iff] at hsq0 ⊢
        simp only [Q.mul_num] at hsq0
        by_cases hz : (f u).num = 0
        · exact hz
        · have := Q.int_sq_pos_of_ne_zero hz; omega
      have hc0 : c ≈ 0 :=
        Q.eq_trans (SumFinQ.congr (fun u => Q.eq_trans (Q.mul_congr (hf_zero u) (Q.eq_refl _)) (Q.zero_mul _)))
          (SumFinQ.zero n)
      exact Q.le_congr (Q.eq_symm (Q.eq_trans (Q.mul_congr hc0 hc0) (Q.mul_zero 0))) (Q.eq_refl _)
        (Q.mul_nonneg (Q.sq_nonneg lam) (Q.mul_nonneg ha hb))
  · -- Case lam = 0: take x = 1, y = 1 in hpol → 2 * |c| ≤ 0 → c = 0!
    have hlam_zero : lam ≈ 0 := by
      cases Q.lt_or_le 0 lam with
      | inl h => exact False.elim (hlam0 h)
      | inr h => exact Q.le_antisymm h hlam
    have h1 := hpol 1 1 (by rw [Q.nonneg_iff]; simp only [Q.one_num]; omega)
                        (by rw [Q.nonneg_iff]; simp only [Q.one_num]; omega)
    have hlhs : (Q.ofInt 2) * (((1 : Q) * 1) * c.abs) ≈ (Q.ofInt 2) * c.abs :=
      Q.mul_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_congr (Q.mul_one 1) (Q.eq_refl _)) (Q.one_mul _))
    have hrhs : lam * (((1 : Q) * 1) * a + ((1 : Q) * 1) * b) ≈ 0 :=
      Q.eq_trans (Q.mul_congr hlam_zero (Q.eq_refl _)) (Q.zero_mul _)
    have hle0 : (Q.ofInt 2) * c.abs ≤q 0 := Q.le_congr hlhs hrhs h1
    have h2pos : (0 : Q) <q Q.ofInt 2 := by rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
    have hcabs0 : c.abs ≈ 0 :=
      Q.le_antisymm (Q.le_of_mul_le_mul_left (Q.le_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_zero _)) hle0) h2pos)
        (Q.abs_nonneg c)
    have hcsq0 : c * c ≈ 0 :=
      Q.eq_trans (Q.eq_symm (Q.abs_sq c)) (Q.eq_trans (Q.mul_congr hcabs0 hcabs0) (Q.mul_zero 0))
    exact Q.le_congr (Q.eq_symm hcsq0) (Q.eq_refl _)
      (Q.mul_nonneg (Q.sq_nonneg lam) (Q.mul_nonneg ha hb))

/-! ### Exact Identities for Centered Subset Indicators `f_S = n · 1_S - |S| · 1` -/

/-- Centered indicator vector `f_S(u) = n · 1_S(u) - |S|`. -/
def centeredInd (S : Fin n → Bool) (u : Fin n) : Q :=
  Q.ofNat n * indQ S u - cardQ S

theorem centeredInd_zeroMean (S : Fin n → Bool) : ZeroMean (centeredInd S) := by
  unfold ZeroMean centeredInd
  calc sumFinQ n (fun u => Q.ofNat n * indQ S u - cardQ S)
      ≈ sumFinQ n (fun u => Q.ofNat n * indQ S u) - sumFinQ n (fun _ => cardQ S) := SumFinQ.sub _ _
    _ ≈ Q.ofNat n * sumFinQ n (indQ S) - Q.ofNat n * cardQ S :=
        Q.sub_congr (SumFinQ.mul_left _ _) (SumFinQ.const n _)
    _ ≈ Q.ofNat n * cardQ S - Q.ofNat n * cardQ S :=
        Q.sub_congr (Q.mul_congr (Q.eq_refl _) (sumFinQ_indQ S)) (Q.eq_refl _)
    _ ≈ (0 : Q) := Q.sub_self _

theorem centeredInd_normSq (S : Fin n → Bool) :
    normSqQ (centeredInd S) ≈ Q.ofNat n * (cardQ S * (Q.ofNat n - cardQ S)) := by
  unfold normSqQ innerQ centeredInd
  have hsq : ∀ u : Fin n,
      (Q.ofNat n * indQ S u - cardQ S) * (Q.ofNat n * indQ S u - cardQ S) ≈
      (Q.ofNat n * Q.ofNat n) * indQ S u - (Q.ofInt 2) * ((Q.ofNat n * cardQ S) * indQ S u) +
      cardQ S * cardQ S := by
    intro u
    have h1 := Q.sq_sub (Q.ofNat n * indQ S u) (cardQ S)
    have hind : indQ S u * indQ S u ≈ indQ S u := by
      unfold indQ; cases S u
      · exact Q.mul_zero 0
      · exact Q.mul_one 1
    have t1 : (Q.ofNat n * indQ S u) * (Q.ofNat n * indQ S u) ≈ (Q.ofNat n * Q.ofNat n) * indQ S u :=
      Q.eq_trans (Q.mul_assoc _ _ _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))))
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.mul_congr (Q.eq_refl _) hind)))
    have t2 : (Q.ofNat n * indQ S u) * cardQ S ≈ (Q.ofNat n * cardQ S) * indQ S u :=
      Q.eq_trans (Q.mul_assoc _ _ _)
        (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)) (Q.eq_symm (Q.mul_assoc _ _ _)))
    have s1 := Q.eq_trans h1 (Q.sub_congr (Q.add_congr t1 (Q.eq_refl _)) (Q.mul_congr (Q.eq_refl _) t2))
    -- Rearrange `(A + C) - B ≈ (A - B) + C`
    exact Q.eq_trans s1
      (Q.eq_trans (Q.add_assoc _ _ _)
        (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)) (Q.eq_symm (Q.add_assoc _ _ _))))
  have hsum : sumFinQ n (fun u => (Q.ofNat n * indQ S u - cardQ S) * (Q.ofNat n * indQ S u - cardQ S)) ≈
      ((Q.ofNat n * Q.ofNat n) * cardQ S - (Q.ofInt 2) * ((Q.ofNat n * cardQ S) * cardQ S)) +
      Q.ofNat n * (cardQ S * cardQ S) := by
    have s1 := SumFinQ.congr hsq
    have s2 : sumFinQ n (fun u =>
        ((Q.ofNat n * Q.ofNat n) * indQ S u - (Q.ofInt 2) * ((Q.ofNat n * cardQ S) * indQ S u)) +
        cardQ S * cardQ S) ≈
        ((Q.ofNat n * Q.ofNat n) * cardQ S - (Q.ofInt 2) * ((Q.ofNat n * cardQ S) * cardQ S)) +
        Q.ofNat n * (cardQ S * cardQ S) :=
      Q.eq_trans (SumFinQ.add _ _)
        (Q.add_congr (Q.eq_trans (SumFinQ.sub _ _)
          (Q.sub_congr (Q.eq_trans (SumFinQ.mul_left _ _) (Q.mul_congr (Q.eq_refl _) (sumFinQ_indQ S)))
            (Q.eq_trans (SumFinQ.mul_left _ _) (Q.mul_congr (Q.eq_refl _)
              (Q.eq_trans (SumFinQ.mul_left _ _) (Q.mul_congr (Q.eq_refl _) (sumFinQ_indQ S)))))))
          (SumFinQ.const n _))
    exact Q.eq_trans s1 s2
  -- Simplify `(n² s - 2 n s²) + n s² ≈ n (s (n - s))`
  let N := Q.ofNat n
  let s := cardQ S
  have halg : ((N * N) * s - (Q.ofInt 2) * ((N * s) * s)) + N * (s * s) ≈ N * (s * (N - s)) := by
    have t1 : (N * N) * s ≈ N * (s * N) :=
      Q.eq_trans (Q.mul_assoc N N s) (Q.mul_congr (Q.eq_refl N) (Q.mul_comm N s))
    have t2 : (Q.ofInt 2) * ((N * s) * s) ≈ N * (s * s) + N * (s * s) :=
      Q.eq_trans (Q.two_mul ((N * s) * s)) (Q.add_congr (Q.mul_assoc N s s) (Q.mul_assoc N s s))
    have t3 : (N * (s * N) - (N * (s * s) + N * (s * s))) + N * (s * s) ≈ N * (s * N) - N * (s * s) :=
      Q.eq_trans (Q.add_congr (Q.add_congr (Q.eq_refl _) (Q.neg_add _ _)) (Q.eq_refl _))
        (Q.eq_trans (Q.add_assoc _ _ _)
          (Q.eq_trans (Q.add_congr (Q.eq_refl _)
            (Q.eq_trans (Q.add_assoc _ _ _)
              (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.neg_add_self _)) (Q.add_zero _)))) (Q.eq_refl _)))
    have t4 : N * (s * N) - N * (s * s) ≈ N * (s * (N - s)) :=
      Q.eq_trans (Q.eq_symm (Q.left_distrib_sub N (s * N) (s * s)))
        (Q.mul_congr (Q.eq_refl N) (Q.eq_symm (Q.left_distrib_sub s N s)))
    exact Q.eq_trans (Q.add_congr (Q.sub_congr t1 t2) (Q.eq_refl _)) (Q.eq_trans t3 t4)
  exact Q.eq_trans hsum halg

theorem centeredInd_quadForm (G : RegGraph n d) (S T : Fin n → Bool) :
    quadFormQ G (centeredInd S) (centeredInd T) ≈
    Q.ofNat n * (Q.ofNat n * edgeCountQ G S T - Q.ofNat d * (cardQ S * cardQ T)) := by
  unfold centeredInd
  let N := Q.ofNat n
  let D := Q.ofNat d
  let s := cardQ S
  let t := cardQ T
  have h1 := quadFormQ_sub_left G (fun u => N * indQ S u) (fun _ => s) (fun u => N * indQ T u - t)
  have h2 := Q.sub_congr
    (quadFormQ_sub_right G (fun u => N * indQ S u) (fun u => N * indQ T u) (fun _ => t))
    (quadFormQ_sub_right G (fun _ => s) (fun u => N * indQ T u) (fun _ => t))
  have t11 : quadFormQ G (fun u => N * indQ S u) (fun u => N * indQ T u) ≈ (N * N) * edgeCountQ G S T :=
    Q.eq_trans (quadFormQ_smul_left G N (indQ S) _)
      (Q.eq_trans (Q.mul_congr (Q.eq_refl N) (quadFormQ_smul_right G (indQ S) N (indQ T)))
        (Q.eq_trans (Q.eq_symm (Q.mul_assoc N N _)) (Q.mul_congr (Q.eq_refl _) (quadFormQ_ind G S T))))
  have t12 : quadFormQ G (fun u => N * indQ S u) (fun _ => t) ≈ N * (D * (s * t)) :=
    Q.eq_trans (quadFormQ_const_right G (fun u => N * indQ S u) t)
      (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_trans (SumFinQ.mul_left N _) (Q.mul_congr (Q.eq_refl N) (sumFinQ_indQ S))))
        (Q.eq_trans (Q.mul_comm (D * t) (N * s))
          (Q.eq_trans (Q.mul_assoc N s (D * t))
            (Q.mul_congr (Q.eq_refl N)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc s D t))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm s D) (Q.eq_refl t)) (Q.mul_assoc D s t)))))))
  have t21 : quadFormQ G (fun _ => s) (fun u => N * indQ T u) ≈ N * (D * (s * t)) :=
    Q.eq_trans (quadFormQ_const_left G s (fun u => N * indQ T u))
      (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_trans (SumFinQ.mul_left N _) (Q.mul_congr (Q.eq_refl N) (sumFinQ_indQ T))))
        (Q.eq_trans (Q.mul_comm (D * s) (N * t))
          (Q.eq_trans (Q.mul_assoc N t (D * s))
            (Q.mul_congr (Q.eq_refl N)
              (Q.eq_trans (Q.mul_comm t (D * s)) (Q.mul_assoc D s t))))))
  have t22 : quadFormQ G (fun _ => s) (fun _ => t) ≈ N * (D * (s * t)) :=
    Q.eq_trans (quadFormQ_const_right G (fun _ => s) t)
      (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (SumFinQ.const n s))
        (Q.eq_trans (Q.mul_comm (D * t) (N * s))
          (Q.eq_trans (Q.mul_assoc N s (D * t))
            (Q.mul_congr (Q.eq_refl N)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc s D t))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm s D) (Q.eq_refl t)) (Q.mul_assoc D s t)))))))
  have h3 := Q.sub_congr (Q.sub_congr t11 t12) (Q.sub_congr t21 t22)
  have h4 : ((N * N) * edgeCountQ G S T - N * (D * (s * t))) - (N * (D * (s * t)) - N * (D * (s * t))) ≈
      N * (N * edgeCountQ G S T - D * (s * t)) :=
    Q.eq_trans (Q.sub_congr (Q.eq_refl _) (Q.sub_self _))
      (Q.eq_trans (Q.sub_zero _)
        (Q.eq_trans (Q.sub_congr (Q.mul_assoc N N _) (Q.eq_refl _)) (Q.eq_symm (Q.left_distrib_sub N _ _))))
  exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans h3 h4))

/-! ### THEOREM 1: Sharpened Alon–Chung Expander Mixing Lemma & Hoffman–Alon Bound -/

/-- **THEOREM 1 (Sharpened Alon–Chung Expander Mixing Lemma, Quadratic Form):**
For EVERY `d`-regular graph `G` on `n > 0` vertices satisfying `|⟨f, A f⟩| ≤ λ ‖f‖²` on `1^⊥`
and EVERY pair of vertex subsets `S, T ⊆ V`:
`(n · e(S, T) - d |S| |T|)² ≤ λ² |S|(n - |S|) |T|(n - |T|)`. -/
theorem expander_mixing_lemma_sharp (G : RegGraph n d) (hn : 0 < n) {lam : Q}
    (hlam : (0 : Q) ≤q lam) (hspec : HasSpectralGapQuad G lam) (S T : Fin n → Bool) :
    (Q.ofNat n * edgeCountQ G S T - Q.ofNat d * (cardQ S * cardQ T)) *
    (Q.ofNat n * edgeCountQ G S T - Q.ofNat d * (cardQ S * cardQ T)) ≤q
    (lam * lam) * ((cardQ S * (Q.ofNat n - cardQ S)) * (cardQ T * (Q.ofNat n - cardQ T))) := by
  have hbil := spectral_bilinear_bound G hlam hspec (centeredInd_zeroMean S) (centeredInd_zeroMean T)
  let N := Q.ofNat n
  let E := N * edgeCountQ G S T - Q.ofNat d * (cardQ S * cardQ T)
  let VS := cardQ S * (N - cardQ S)
  let VT := cardQ T * (N - cardQ T)
  have hlhs : quadFormQ G (centeredInd S) (centeredInd T) * quadFormQ G (centeredInd S) (centeredInd T) ≈
      (N * N) * (E * E) :=
    Q.eq_trans (Q.mul_congr (centeredInd_quadForm G S T) (centeredInd_quadForm G S T))
      (Q.eq_trans (Q.mul_assoc N E (N * E))
        (Q.eq_trans (Q.mul_congr (Q.eq_refl N)
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc E N E))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm E N) (Q.eq_refl E)) (Q.mul_assoc N E E))))
          (Q.eq_symm (Q.mul_assoc N N (E * E)))))
  have hrhs : (lam * lam) * (normSqQ (centeredInd S) * normSqQ (centeredInd T)) ≈
      (N * N) * ((lam * lam) * (VS * VT)) :=
    Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_congr (centeredInd_normSq S) (centeredInd_normSq T)))
      (Q.eq_trans (Q.mul_congr (Q.eq_refl _)
        (Q.eq_trans (Q.mul_assoc N VS (N * VT))
          (Q.eq_trans (Q.mul_congr (Q.eq_refl N)
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc VS N VT))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm VS N) (Q.eq_refl VT)) (Q.mul_assoc N VS VT))))
            (Q.eq_symm (Q.mul_assoc N N (VS * VT))))))
        (Q.eq_trans (Q.eq_symm (Q.mul_assoc (lam * lam) (N * N) (VS * VT)))
          (Q.eq_trans (Q.mul_congr (Q.mul_comm (lam * lam) (N * N)) (Q.eq_refl _))
            (Q.mul_assoc (N * N) (lam * lam) (VS * VT)))))
  have hscaled : (N * N) * (E * E) ≤q (N * N) * ((lam * lam) * (VS * VT)) :=
    Q.le_congr hlhs hrhs hbil
  have hNpos : (0 : Q) <q N := by rw [Q.pos_iff]; simp only [N, Q.ofNat_num]; omega
  exact Q.le_of_mul_le_mul_left hscaled (Q.sq_pos_of_pos hNpos)

/-- **THEOREM 1 (Operator-Norm Form):**
Same sharpened Alon–Chung Expander Mixing Lemma assuming `‖A f‖² ≤ λ² ‖f‖²` on `1^⊥`. -/
theorem expander_mixing_lemma_opnorm (G : RegGraph n d) (hn : 0 < n) {lam : Q}
    (hlam : (0 : Q) ≤q lam) (hop : HasSpectralGapOpNorm G lam) (S T : Fin n → Bool) :
    (Q.ofNat n * edgeCountQ G S T - Q.ofNat d * (cardQ S * cardQ T)) *
    (Q.ofNat n * edgeCountQ G S T - Q.ofNat d * (cardQ S * cardQ T)) ≤q
    (lam * lam) * ((cardQ S * (Q.ofNat n - cardQ S)) * (cardQ T * (Q.ofNat n - cardQ T))) :=
  expander_mixing_lemma_sharp G hn hlam (spectral_opnorm_implies_quad G hlam hop) S T

/-- **One-Sided Sharpened Expander Mixing Upper Bound (`S = T`):**
Requires ONLY the upper spectral bound `⟨f, A f⟩ ≤ λ ‖f‖²` on `1^⊥`:
`n · e(S, S) - d |S|² ≤ λ |S|(n - |S|)`. -/
theorem expander_mixing_upper_same (G : RegGraph n d) (hn : 0 < n) {lam : Q}
    (hup : HasUpperSpectralBound G lam) (S : Fin n → Bool) :
    Q.ofNat n * edgeCountQ G S S - Q.ofNat d * (cardQ S * cardQ S) ≤q
    lam * (cardQ S * (Q.ofNat n - cardQ S)) := by
  have h1 := hup (centeredInd S) (centeredInd_zeroMean S)
  have hrhs : lam * normSqQ (centeredInd S) ≈ Q.ofNat n * (lam * (cardQ S * (Q.ofNat n - cardQ S))) :=
    Q.eq_trans (Q.mul_congr (Q.eq_refl lam) (centeredInd_normSq S))
      (Q.eq_trans (Q.eq_symm (Q.mul_assoc lam (Q.ofNat n) _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm lam (Q.ofNat n)) (Q.eq_refl _))
          (Q.mul_assoc (Q.ofNat n) lam _)))
  have hscaled := Q.le_congr (centeredInd_quadForm G S S) hrhs h1
  have hNpos : (0 : Q) <q Q.ofNat n := by rw [Q.pos_iff]; simp only [Q.ofNat_num]; omega
  exact Q.le_of_mul_le_mul_left hscaled hNpos

/-- **Hoffman–Alon Independent Set Corollary:**
For ANY `d`-regular graph `G` (`n > 0`) with lower spectral bound `-λ ‖f‖² ≤ ⟨f, A f⟩` on `1^⊥`
(`λ ≥ 0`) and ANY independent set `S` (`e(S, S) = 0`):
`(d + λ) · |S| ≤ λ · n` (equivalently `|S| ≤ λ n / (d + λ)`). -/
theorem hoffman_alon_independent_set (G : RegGraph n d) (hn : 0 < n) {lam : Q}
    (hlam : (0 : Q) ≤q lam) (hlo : HasLowerSpectralBound G lam)
    (S : Fin n → Bool) (hind : edgeCountInt G S S = 0) :
    (Q.ofNat d + lam) * cardQ S ≤q lam * Q.ofNat n := by
  have hcard_nn : 0 ≤ cardInt S := cardInt_nonneg S
  by_cases hS0 : cardInt S = 0
  · have hSc : cardQ S ≈ 0 := by unfold cardQ; rw [hS0]; exact Q.eq_refl 0
    have hlhs : (Q.ofNat d + lam) * cardQ S ≈ 0 :=
      Q.eq_trans (Q.mul_congr (Q.eq_refl _) hSc) (Q.mul_zero _)
    have hNnn : (0 : Q) ≤q Q.ofNat n := by rw [Q.nonneg_iff]; simp only [Q.ofNat_num]; omega
    exact Q.le_congr (Q.eq_symm hlhs) (Q.eq_refl _) (Q.mul_nonneg hlam hNnn)
  · have hSpos : (0 : Q) <q cardQ S := by
      rw [Q.pos_iff]; unfold cardQ; simp only [Q.ofInt_num]; omega
    have hNpos : (0 : Q) <q Q.ofNat n := by rw [Q.pos_iff]; simp only [Q.ofNat_num]; omega
    have h1 := hlo (centeredInd S) (centeredInd_zeroMean S)
    have hE0 : edgeCountQ G S S ≈ 0 := by unfold edgeCountQ; rw [hind]; exact Q.eq_refl 0
    have hq_eq : quadFormQ G (centeredInd S) (centeredInd S) ≈
        -(Q.ofNat n * (Q.ofNat d * (cardQ S * cardQ S))) := by
      calc quadFormQ G (centeredInd S) (centeredInd S)
          ≈ Q.ofNat n * (Q.ofNat n * edgeCountQ G S S - Q.ofNat d * (cardQ S * cardQ S)) :=
              centeredInd_quadForm G S S
        _ ≈ Q.ofNat n * (0 - Q.ofNat d * (cardQ S * cardQ S)) :=
              Q.mul_congr (Q.eq_refl _) (Q.sub_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl _) hE0) (Q.mul_zero _)) (Q.eq_refl _))
        _ ≈ Q.ofNat n * (-(Q.ofNat d * (cardQ S * cardQ S))) := Q.mul_congr (Q.eq_refl _) (Q.zero_sub _)
        _ ≈ -(Q.ofNat n * (Q.ofNat d * (cardQ S * cardQ S))) := Q.mul_neg _ _
    have hlo_eq : -(lam * normSqQ (centeredInd S)) ≈
        -(Q.ofNat n * (lam * (cardQ S * (Q.ofNat n - cardQ S)))) :=
      Q.neg_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl lam) (centeredInd_normSq S))
        (Q.eq_trans (Q.eq_symm (Q.mul_assoc lam (Q.ofNat n) _))
          (Q.eq_trans (Q.mul_congr (Q.mul_comm lam (Q.ofNat n)) (Q.eq_refl _))
            (Q.mul_assoc (Q.ofNat n) lam _))))
    have hneg_le : -(Q.ofNat n * (lam * (cardQ S * (Q.ofNat n - cardQ S)))) ≤q
        -(Q.ofNat n * (Q.ofNat d * (cardQ S * cardQ S))) :=
      Q.le_congr hlo_eq hq_eq h1
    have hpos_le : Q.ofNat n * (Q.ofNat d * (cardQ S * cardQ S)) ≤q
        Q.ofNat n * (lam * (cardQ S * (Q.ofNat n - cardQ S))) :=
      Q.le_congr (Q.neg_neg _) (Q.neg_neg _) (Q.neg_le_neg hneg_le)
    have hstep1 := Q.le_of_mul_le_mul_left hpos_le hNpos
    -- `d * (s * s) ≤ lam * (s * (n - s))` → cancel `s > 0`
    have hlhs2 : Q.ofNat d * (cardQ S * cardQ S) ≈ cardQ S * (Q.ofNat d * cardQ S) :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))
    have hrhs2 : lam * (cardQ S * (Q.ofNat n - cardQ S)) ≈ cardQ S * (lam * (Q.ofNat n - cardQ S)) :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))
    have hstep2 : Q.ofNat d * cardQ S ≤q lam * (Q.ofNat n - cardQ S) :=
      Q.le_of_mul_le_mul_left (Q.le_congr hlhs2 hrhs2 hstep1) hSpos
    have hstep3 : Q.ofNat d * cardQ S ≤q lam * Q.ofNat n - lam * cardQ S :=
      Q.le_congr (Q.eq_refl _) (Q.left_distrib_sub lam (Q.ofNat n) (cardQ S)) hstep2
    have hstep4 := Q.add_le_of_le_sub hstep3
    exact Q.le_congr (Q.eq_symm (Q.right_distrib (Q.ofNat d) lam (cardQ S))) (Q.eq_refl _) hstep4

end RegGraph
end UniversalExpander
