-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import UniversalExpander.Rat
import UniversalExpander.Graph
import UniversalExpander.Theorem1_Mixing

/-!
# Theorem 2: Both-Sided Discrete Cheeger Inequality (Alon–Milman 1985 / Dodziuk 1984)

100% choice-free `Init`-only Lean 4 proof for ALL finite `d`-regular graphs `G` over exact
rationals `Q` (zero real numbers, zero square roots, zero eigenvectors, zero `Classical.choice`).

Main results:
- `cheeger_lower_bound_sharp`:
    For every cut `S`, `(d - λ₂) · |S| (n - |S|) ≤ n · e(S, S^c)`.
- `cheeger_lower_bound` (Easy Direction):
    For every cut `S` with `2 |S| ≤ n`, `(d - λ₂) · |S| ≤ 2 · e(S, S^c)`.
- `cheeger_sweep_nonneg_half` (Constructive Sweep-Cut Theorem):
    For any `g : V → Q≥0` supported on at most `n/2` vertices with `‖g‖² > 0`, constructs an
    explicit prefix threshold cut `S_i` (`0 < |S_i|`, `2 |S_i| ≤ n`) via exact telescoping sum
    and discrete Cauchy–Schwarz satisfying:
    `e(S_i, S_i^c)² · ‖g‖² ≤ d · (Σ_{u~v} (g u - g v)²) · |S_i|²`.
- `cheeger_sweep_upper_bound` (Hard Direction with Exact Rational Median Split):
    For any zero-mean `f : V → Q` with `‖f‖² > 0` and `⟨f, A f⟩ ≥ λ₂ ‖f‖²`, constructs an
    explicit cut `S` (`0 < |S|`, `2 |S| ≤ n`) satisfying:
    `e(S, S^c)² ≤ 2 d (d - λ₂) · |S|²` (equivalently `h(G)² ≤ 2 d (d - λ₂)`).
-/

namespace UniversalExpander
namespace RegGraph

variable {n d : Nat}

/-! ### Part 2A: Easy Direction (`cheeger_lower_bound`) -/

/-- Exact Dirichlet energy of `centeredInd S` equals `2 n² · e(S, S^c)`. -/
theorem dirichletSumQ_centeredInd (G : RegGraph n d) (S : Fin n → Bool) :
    dirichletSumQ G (centeredInd S) ≈
    (Q.ofInt 2) * ((Q.ofNat n * Q.ofNat n) * cutEdgesQ G S) := by
  unfold dirichletSumQ centeredInd
  let N := Q.ofNat n
  have hpt : ∀ u v : Fin n,
      (if G.adj u v then ((N * indQ S u - cardQ S) - (N * indQ S v - cardQ S)) *
                         ((N * indQ S u - cardQ S) - (N * indQ S v - cardQ S)) else 0) ≈
      (N * N) * (if G.adj u v then (indQ S u - indQ S v) * (indQ S u - indQ S v) else 0) := by
    intro u v
    cases G.adj u v
    · exact Q.eq_symm (Q.mul_zero (N * N))
    · have hdiff : (N * indQ S u - cardQ S) - (N * indQ S v - cardQ S) ≈ N * (indQ S u - indQ S v) := by
        have h1 : (N * indQ S u - cardQ S) - (N * indQ S v - cardQ S) ≈
            (N * indQ S u - N * indQ S v) + (-(cardQ S) + cardQ S) :=
          Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.neg_sub _ _))
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm (cardQ S) (-(N * indQ S v))))
              (Q.add_add_add_comm (N * indQ S u) (-(cardQ S)) (-(N * indQ S v)) (cardQ S)))
        exact Q.eq_trans h1 (Q.eq_trans (Q.add_congr (Q.eq_symm (Q.left_distrib_sub N _ _)) (Q.neg_add_self _)) (Q.add_zero _))
      have hsq := Q.mul_congr hdiff hdiff
      have hrearr : (N * (indQ S u - indQ S v)) * (N * (indQ S u - indQ S v)) ≈
          (N * N) * ((indQ S u - indQ S v) * (indQ S u - indQ S v)) :=
        Q.eq_trans (Q.mul_assoc N _ _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl N)
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ N _))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm _ N) (Q.eq_refl _)) (Q.mul_assoc N _ _))))
            (Q.eq_symm (Q.mul_assoc N N _)))
      exact Q.eq_trans hsq hrearr
  have hsum : sumFinQ n (fun u => sumFinQ n (fun v =>
      if G.adj u v then ((N * indQ S u - cardQ S) - (N * indQ S v - cardQ S)) *
                        ((N * indQ S u - cardQ S) - (N * indQ S v - cardQ S)) else 0)) ≈
      (N * N) * dirichletSumQ G (indQ S) :=
    Q.eq_trans (SumFinQ.congr (fun u => SumFinQ.congr (fun v => hpt u v)))
      (Q.eq_trans (SumFinQ.congr (fun u => SumFinQ.mul_left (N * N) _)) (SumFinQ.mul_left (N * N) _))
  exact Q.eq_trans hsum
    (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (dirichletSumQ_ind G S))
      (Q.eq_trans (Q.eq_symm (Q.mul_assoc (N * N) (Q.ofInt 2) _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm (N * N) (Q.ofInt 2)) (Q.eq_refl _))
          (Q.mul_assoc (Q.ofInt 2) (N * N) _))))

/-- **THEOREM 2A (Sharpened Cheeger Lower Bound):**
For EVERY `d`-regular graph `G` (`n > 0`) with upper spectral bound `λ₂` on `1^⊥` and EVERY cut `S`:
`(d - λ₂) · |S| (n - |S|) ≤ n · e(S, S^c)`. -/
theorem cheeger_lower_bound_sharp (G : RegGraph n d) (hn : 0 < n) {lam2 : Q}
    (hup : HasUpperSpectralBound G lam2) (S : Fin n → Bool) :
    (Q.ofNat d - lam2) * (cardQ S * (Q.ofNat n - cardQ S)) ≤q Q.ofNat n * cutEdgesQ G S := by
  let f := centeredInd S
  have hspec := hup f (centeredInd_zeroMean S)
  -- `d ‖f‖² - ⟨f, A f⟩ ≥ (d - lam2) ‖f‖²`
  have hlap : (Q.ofNat d - lam2) * normSqQ f ≤q Q.ofNat d * normSqQ f - quadFormQ G f f := by
    have h1 := Q.add_le_add_left (Q.neg_le_neg hspec) (Q.ofNat d * normSqQ f)
    exact Q.le_congr (Q.eq_symm (Q.right_distrib_sub (Q.ofNat d) lam2 (normSqQ f))) (Q.eq_refl _) h1
  have h2pos : (0 : Q) <q Q.ofInt 2 := by rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
  have hNpos : (0 : Q) <q Q.ofNat n := by rw [Q.pos_iff]; simp only [Q.ofNat_num]; omega
  have hdir_lb : (Q.ofInt 2) * ((Q.ofNat d - lam2) * normSqQ f) ≤q dirichletSumQ G f :=
    Q.le_congr (Q.eq_refl _) (Q.eq_symm (dirichletSumQ_eq G f))
      (Q.mul_le_mul_of_nonneg_left hlap (Q.le_of_lt h2pos))
  -- Rewrite both sides with `normSqQ f ≈ n |S| (n - |S|)` and `dirichletSumQ G f ≈ 2 n² e(S, S^c)`
  have hl : (Q.ofInt 2) * ((Q.ofNat d - lam2) * normSqQ f) ≈
      ((Q.ofInt 2) * Q.ofNat n) * ((Q.ofNat d - lam2) * (cardQ S * (Q.ofNat n - cardQ S))) := by
    calc (Q.ofInt 2) * ((Q.ofNat d - lam2) * normSqQ f)
        ≈ (Q.ofInt 2) * ((Q.ofNat d - lam2) * (Q.ofNat n * (cardQ S * (Q.ofNat n - cardQ S)))) :=
            Q.mul_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) (centeredInd_normSq S))
      _ ≈ (Q.ofInt 2) * (Q.ofNat n * ((Q.ofNat d - lam2) * (cardQ S * (Q.ofNat n - cardQ S)))) :=
            Q.mul_congr (Q.eq_refl _)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _)))
      _ ≈ ((Q.ofInt 2) * Q.ofNat n) * ((Q.ofNat d - lam2) * (cardQ S * (Q.ofNat n - cardQ S))) :=
            Q.eq_symm (Q.mul_assoc _ _ _)
  have hr : dirichletSumQ G f ≈ ((Q.ofInt 2) * Q.ofNat n) * (Q.ofNat n * cutEdgesQ G S) :=
    Q.eq_trans (dirichletSumQ_centeredInd G S)
      (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_assoc (Q.ofNat n) (Q.ofNat n) _))
        (Q.eq_symm (Q.mul_assoc (Q.ofInt 2) (Q.ofNat n) _)))
  exact Q.le_of_mul_le_mul_left (Q.le_congr hl hr hdir_lb) (Q.mul_pos h2pos hNpos)

/-- **THEOREM 2A (Discrete Cheeger Lower Bound — Easy Direction):**
For EVERY `d`-regular graph `G` (`n > 0`) with upper spectral bound `λ₂` on `1^⊥` and EVERY cut `S`
with `2 |S| ≤ n`:
`(d - λ₂) · |S| ≤ 2 · e(S, S^c)` (equivalently `h(S) ≥ (d - λ₂) / 2`). -/
theorem cheeger_lower_bound (G : RegGraph n d) (hn : 0 < n) {lam2 : Q}
    (hup : HasUpperSpectralBound G lam2) (S : Fin n → Bool)
    (hhalf : 2 * cardInt S ≤ (n : Int)) :
    (Q.ofNat d - lam2) * cardQ S ≤q (Q.ofInt 2) * cutEdgesQ G S := by
  have hSnn : (0 : Q) ≤q cardQ S := by
    rw [Q.nonneg_iff]; unfold cardQ; simp only [Q.ofInt_num]; exact cardInt_nonneg S
  have hEnn : (0 : Q) ≤q cutEdgesQ G S := by
    rw [Q.nonneg_iff]; unfold cutEdgesQ; simp only [Q.ofInt_num]; exact cutEdgesInt_nonneg G S
  have h2nn : (0 : Q) ≤q Q.ofInt 2 := by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; omega
  by_cases hgap : (0 : Q) ≤q Q.ofNat d - lam2
  · have hsharp := cheeger_lower_bound_sharp G hn hup S
    have hNpos : (0 : Q) <q Q.ofNat n := by rw [Q.pos_iff]; simp only [Q.ofNat_num]; omega
    have hcompl : Q.ofNat n ≤q (Q.ofInt 2) * (Q.ofNat n - cardQ S) := by
      unfold Q.le cardQ
      simp only [Q.ofNat_num, Q.ofNat_denI, Q.mul_num, Q.mul_denI, Q.sub_num, Q.sub_denI,
                 Q.ofInt_num, Q.ofInt_denI, Int.mul_one]
      omega
    have h1 : Q.ofNat n * ((Q.ofNat d - lam2) * cardQ S) ≤q
        ((Q.ofInt 2) * (Q.ofNat n - cardQ S)) * ((Q.ofNat d - lam2) * cardQ S) :=
      Q.mul_le_mul_of_nonneg_right hcompl (Q.mul_nonneg hgap hSnn)
    have hmid : ((Q.ofInt 2) * (Q.ofNat n - cardQ S)) * ((Q.ofNat d - lam2) * cardQ S) ≈
        (Q.ofInt 2) * ((Q.ofNat d - lam2) * (cardQ S * (Q.ofNat n - cardQ S))) := by
      calc ((Q.ofInt 2) * (Q.ofNat n - cardQ S)) * ((Q.ofNat d - lam2) * cardQ S)
          ≈ (Q.ofInt 2) * ((Q.ofNat n - cardQ S) * ((Q.ofNat d - lam2) * cardQ S)) := Q.mul_assoc _ _ _
        _ ≈ (Q.ofInt 2) * (((Q.ofNat d - lam2) * cardQ S) * (Q.ofNat n - cardQ S)) :=
            Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)
        _ ≈ (Q.ofInt 2) * ((Q.ofNat d - lam2) * (cardQ S * (Q.ofNat n - cardQ S))) :=
            Q.mul_congr (Q.eq_refl _) (Q.mul_assoc _ _ _)
    have h2 : (Q.ofInt 2) * ((Q.ofNat d - lam2) * (cardQ S * (Q.ofNat n - cardQ S))) ≤q
        (Q.ofInt 2) * (Q.ofNat n * cutEdgesQ G S) :=
      Q.mul_le_mul_of_nonneg_left hsharp h2nn
    have hr : (Q.ofInt 2) * (Q.ofNat n * cutEdgesQ G S) ≈ Q.ofNat n * ((Q.ofInt 2) * cutEdgesQ G S) :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))
    exact Q.le_of_mul_le_mul_left (Q.le_trans h1 (Q.le_congr (Q.eq_symm hmid) hr h2)) hNpos
  · -- If `d - lam2 < 0`, LHS ≤ 0 ≤ RHS trivially!
    have hneg : Q.ofNat d - lam2 ≤q 0 := by
      cases Q.le_total (Q.ofNat d - lam2) 0 with
      | inl h => exact h
      | inr h => exact False.elim (hgap h)
    have hlhs_le : (Q.ofNat d - lam2) * cardQ S ≤q 0 :=
      Q.le_congr (Q.eq_refl _) (Q.zero_mul _) (Q.mul_le_mul_of_nonneg_right hneg hSnn)
    exact Q.le_trans hlhs_le (Q.mul_nonneg h2nn hEnn)

/-! ### Part 2B: Constructive Sweep-Cut Helpers (Antitone Support, Argmin Ratio, Telescoping) -/

/-- Exact cardinalities of prefix sets `{i : Fin n | i.val < k}` equal `k` when `k ≤ n`. -/
private theorem cardInt_prefix_lt (n k : Nat) (hk : k ≤ n) :
    sumFinInt n (fun i : Fin n => if i.val < k then (1 : Int) else 0) = (k : Int) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    simp only [sumFinInt]
    by_cases hkm : k ≤ m
    · have hlast : ¬ ((Fin.last m).val < k) := by simp [Fin.last]; omega
      simp only [hlast, ite_false, Int.add_zero]
      exact ih k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have hlast : (Fin.last m).val < m + 1 := by simp [Fin.last]
      simp only [hlast, ite_true]
      have hcast : sumFinInt m (fun i : Fin m => if i.castSucc.val < m + 1 then (1 : Int) else 0) =
          sumFinInt m (fun i : Fin m => if i.val < m then (1 : Int) else 0) :=
        SumFinInt.ext (fun i => by have hi := i.isLt; simp [Fin.castSucc, hi, Nat.lt_succ_of_lt hi])
      rw [hcast, ih m (Nat.le_refl m)]
      omega

/-- For any antitone `Bool` predicate on `Fin n`, `P i = true ↔ (i.val : Int) < cardInt P`. -/
private theorem antitone_bool_iff_lt_card {n : Nat} (P : Fin n → Bool)
    (hanti : ∀ i j : Fin n, i.val ≤ j.val → P j = true → P i = true) (i : Fin n) :
    P i = true ↔ (i.val : Int) < cardInt P := by
  constructor
  · intro hpi
    have hge : sumFinInt n (fun j : Fin n => if j.val < i.val + 1 then (1 : Int) else 0) ≤ cardInt P := by
      unfold cardInt
      apply SumFinInt.le; intro j
      by_cases hji : j.val < i.val + 1
      · have hpj : P j = true := hanti j i (by omega) hpi
        unfold indInt; simp [hji, hpj]
      · unfold indInt; simp only [hji, ite_false]; cases P j <;> simp
    rw [cardInt_prefix_lt n (i.val + 1) i.isLt] at hge
    omega
  · intro hlt
    cases hpi : P i
    · exfalso
      have hle : cardInt P ≤ sumFinInt n (fun j : Fin n => if j.val < i.val then (1 : Int) else 0) := by
        unfold cardInt
        apply SumFinInt.le; intro j
        by_cases hji : j.val < i.val
        · unfold indInt; simp only [hji, ite_true]; cases P j <;> simp
        · have hpj : P j = false := by
            cases h : P j
            · rfl
            · have := hanti i j (by omega) h; rw [hpi] at this; cases this
          unfold indInt; simp [hji, hpj]
      rw [cardInt_prefix_lt n i.val (Nat.le_of_lt i.isLt)] at hle
      omega
    · rfl

/-- Constructive argmin over `Fin k` (`k > 0`) for any `val : Fin k → Q`. -/
private def argminFin : (k : Nat) → (hk : 0 < k) → (Fin k → Q) → Fin k
  | 0, hk, _ => False.elim (Nat.not_lt_zero 0 hk)
  | 1, _, _ => ⟨0, Nat.zero_lt_one⟩
  | m + 2, _, val =>
    let best := argminFin (m + 1) (Nat.succ_pos m) (fun i => val i.castSucc)
    if val (Fin.last (m + 1)) ≤q val best.castSucc then Fin.last (m + 1) else best.castSucc

private theorem argminFin_spec : ∀ (k : Nat) (hk : 0 < k) (val : Fin k → Q) (i : Fin k),
    val (argminFin k hk val) ≤q val i
  | 0, hk, _, _ => False.elim (Nat.not_lt_zero 0 hk)
  | 1, _, val, i => by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi; exact Q.le_refl _
  | m + 2, _, val, i => by
    simp only [argminFin]
    let best := argminFin (m + 1) (Nat.succ_pos m) (fun j => val j.castSucc)
    change val (if val (Fin.last (m + 1)) ≤q val best.castSucc then Fin.last (m + 1) else best.castSucc) ≤q val i
    have ih := argminFin_spec (m + 1) (Nat.succ_pos m) (fun j => val j.castSucc)
    by_cases hcmp : val (Fin.last (m + 1)) ≤q val best.castSucc
    · simp only [hcmp, ite_true]
      cases i using Fin.lastCases with
      | last => exact Q.le_refl _
      | cast j => exact Q.le_trans hcmp (ih j)
    · simp only [hcmp, ite_false]
      cases i using Fin.lastCases with
      | last =>
        cases Q.le_total (val (Fin.last (m + 1))) (val best.castSucc) with
        | inl h => exact False.elim (hcmp h)
        | inr h => exact h
      | cast j => exact ih j

/-- Exact telescoping identity 1 (Denominator):
`Σ_{r=0}^{m-1} (r + 1) (a(r) - a(r + 1)) ≈ (Σ_{r=0}^{m-1} a(r)) - m · a(m)`. -/
private theorem telescoping_weighted_diff (a : Nat → Q) :
    ∀ m : Nat,
      sumFinQ m (fun r : Fin m => Q.ofNat (r.val + 1) * (a r.val - a (r.val + 1))) ≈
      sumFinQ m (fun r : Fin m => a r.val) - Q.ofNat m * a m := by
  intro m
  induction m with
  | zero =>
    simp only [sumFinQ]
    exact Q.eq_symm (Q.eq_trans (Q.sub_congr (Q.eq_refl 0) (Q.zero_mul _)) (Q.sub_zero 0))
  | succ k ih =>
    simp only [sumFinQ]
    have hcast1 : sumFinQ k (fun r : Fin k => Q.ofNat (r.castSucc.val + 1) * (a r.castSucc.val - a (r.castSucc.val + 1))) ≈
        sumFinQ k (fun r : Fin k => Q.ofNat (r.val + 1) * (a r.val - a (r.val + 1))) :=
      SumFinQ.congr (fun _ => Q.eq_refl _)
    have hcast2 : sumFinQ k (fun r : Fin k => a r.castSucc.val) ≈ sumFinQ k (fun r : Fin k => a r.val) :=
      SumFinQ.congr (fun _ => Q.eq_refl _)
    have hlast_val : (Fin.last k).val = k := rfl
    rw [hlast_val]
    have hk1 : Q.ofNat (k + 1) ≈ Q.ofNat k + 1 := by
      unfold Q.eq; simp only [Q.ofNat_num, Q.ofNat_denI, Q.add_num, Q.add_denI, Q.one_num, Q.one_denI]; omega
    let S := sumFinQ k (fun r : Fin k => a r.val)
    have hstep : (S - Q.ofNat k * a k) + Q.ofNat (k + 1) * (a k - a (k + 1)) ≈
        (S + a k) - Q.ofNat (k + 1) * a (k + 1) := by
      have d1 : Q.ofNat (k + 1) * (a k - a (k + 1)) ≈
          (Q.ofNat k * a k + a k) - Q.ofNat (k + 1) * a (k + 1) :=
        Q.eq_trans (Q.left_distrib_sub _ _ _)
          (Q.sub_congr (Q.eq_trans (Q.mul_congr hk1 (Q.eq_refl _))
            (Q.eq_trans (Q.right_distrib (Q.ofNat k) 1 (a k)) (Q.add_congr (Q.eq_refl _) (Q.one_mul _))))
            (Q.eq_refl _))
      have d2 : (S - Q.ofNat k * a k) + ((Q.ofNat k * a k + a k) - Q.ofNat (k + 1) * a (k + 1)) ≈
          (S + a k) - Q.ofNat (k + 1) * a (k + 1) := by
        have p1 : (S - Q.ofNat k * a k) + (Q.ofNat k * a k + a k) ≈ S + a k :=
          Q.eq_trans (Q.eq_symm (Q.add_assoc (S - Q.ofNat k * a k) (Q.ofNat k * a k) (a k)))
            (Q.add_congr (Q.sub_add_cancel S (Q.ofNat k * a k)) (Q.eq_refl _))
        exact Q.eq_trans (Q.eq_symm (Q.add_assoc (S - Q.ofNat k * a k) (Q.ofNat k * a k + a k) (-(Q.ofNat (k + 1) * a (k + 1)))))
          (Q.add_congr p1 (Q.eq_refl _))
      exact Q.eq_trans (Q.add_congr (Q.eq_refl _) d1) d2
    exact Q.eq_trans (Q.add_congr (Q.eq_trans hcast1 ih) (Q.eq_refl _))
      (Q.eq_trans hstep (Q.sub_congr (Q.add_congr (Q.eq_symm hcast2) (Q.eq_refl _)) (Q.eq_refl _)))

/-- Exact telescoping identity 2 (Interval sum for Coarea formula):
For any `a : Nat → Q` and any `i j m : Nat` with `i < j`:
`Σ_{r=0}^{m-1} (if i ≤ r ∧ r < j then a(r) - a(r + 1) else 0) ≈
  if i < m then a(i) - a(Nat.min j m) else 0`. -/
private theorem telescoping_interval_diff (a : Nat → Q) (i j : Nat) (hij : i < j) :
    ∀ m : Nat,
      sumFinQ m (fun r : Fin m => if i ≤ r.val ∧ r.val < j then a r.val - a (r.val + 1) else 0) ≈
      if i < m then a i - a (Nat.min j m) else 0 := by
  intro m
  induction m with
  | zero =>
    simp only [sumFinQ, Nat.not_lt_zero, ite_false]; exact Q.eq_refl 0
  | succ k ih =>
    simp only [sumFinQ]
    have hcast : sumFinQ k (fun r : Fin k => if i ≤ r.castSucc.val ∧ r.castSucc.val < j then a r.castSucc.val - a (r.castSucc.val + 1) else 0) ≈
        sumFinQ k (fun r : Fin k => if i ≤ r.val ∧ r.val < j then a r.val - a (r.val + 1) else 0) :=
      SumFinQ.congr (fun _ => Q.eq_refl _)
    have hlast_val : (Fin.last k).val = k := rfl
    rw [hlast_val]
    by_cases hik : i < k
    · -- `i < k`, so `i < k + 1` as well
      have hik1 : i < k + 1 := by omega
      simp only [hik, hik1, ite_true] at ih ⊢
      by_cases hkj : k < j
      · have hcond : i ≤ k ∧ k < j := ⟨by omega, hkj⟩
        have hmin1 : Nat.min j k = k := Nat.min_eq_right (by omega)
        have hmin2 : Nat.min j (k + 1) = k + 1 := Nat.min_eq_right (by omega)
        simp only [hcond, hmin1, hmin2] at ih ⊢
        exact Q.eq_trans (Q.add_congr (Q.eq_trans hcast ih) (Q.eq_refl _))
          (Q.sub_add_sub_cancel (a i) (a k) (a (k + 1)))
      · have hcond : ¬ (i ≤ k ∧ k < j) := by omega
        have hmin1 : Nat.min j k = j := Nat.min_eq_left (by omega)
        have hmin2 : Nat.min j (k + 1) = j := Nat.min_eq_left (by omega)
        simp only [hcond, ite_false, hmin1, hmin2] at ih ⊢
        exact Q.eq_trans (Q.add_congr (Q.eq_trans hcast ih) (Q.eq_refl 0)) (Q.add_zero _)
    · by_cases hieq : i = k
      · subst hieq
        have hik_f : ¬ (i < i) := Nat.lt_irrefl i
        have hik1 : i < i + 1 := Nat.lt_succ_self i
        have hcond : i ≤ i ∧ i < j := ⟨Nat.le_refl i, hij⟩
        have hmin2 : Nat.min j (i + 1) = i + 1 := Nat.min_eq_right (by omega)
        simp only [hik_f, hik1, hcond, ite_false, ite_true, hmin2] at ih ⊢
        exact Q.eq_trans (Q.add_congr (Q.eq_trans hcast ih) (Q.eq_refl _)) (Q.zero_add _)
      · have hik1_f : ¬ (i < k + 1) := by omega
        have hcond : ¬ (i ≤ k ∧ k < j) := by omega
        simp only [hik, hik1_f, hcond, ite_false] at ih ⊢
        exact Q.eq_trans (Q.add_congr (Q.eq_trans hcast ih) (Q.eq_refl 0)) (Q.add_zero 0)

/-! ### THEOREM 2B-1: Constructive Sweep-Cut Theorem for Half-Supported Non-Negative Vectors -/

/-- **THEOREM 2B-1 (Constructive Sweep-Cut Theorem):**
For EVERY `d`-regular graph `G` and EVERY non-negative rational vector `g : V → Q≥0`
with `‖g‖² > 0` supported on at most `n / 2` vertices, there EXISTS an explicit prefix
threshold cut `S` with `0 < |S|` and `2 |S| ≤ n` satisfying:
`e(S, S^c)² · ‖g‖² ≤ d · (Σ_{u~v} (g u - g v)²) · |S|²`. -/
theorem cheeger_sweep_nonneg_half (G : RegGraph n d) (g : Fin n → Q)
    (hg_nn : ∀ v, (0 : Q) ≤q g v)
    (hg_supp : 2 * cardInt (fun v => decide ((0 : Q) <q g v)) ≤ (n : Int))
    (hg_pos : (0 : Q) <q normSqQ g) :
    ∃ S : Fin n → Bool,
      0 < cardInt S ∧
      2 * cardInt S ≤ (n : Int) ∧
      (cutEdgesQ G S * cutEdgesQ G S) * normSqQ g ≤q
      (Q.ofNat d * dirichletSumQ G g) * (cardQ S * cardQ S) := by
  let σ := FinPerm.sortDesc g
  let y : Fin n → Q := fun i => g (σ.toFun i)
  have hy_nn : ∀ i : Fin n, (0 : Q) ≤q y i := fun i => hg_nn (σ.toFun i)
  have hy_anti : ∀ i j : Fin n, i.val ≤ j.val → y j ≤q y i :=
    fun _ _ hij => FinPerm.sortDesc_antitone g hij
  -- Support predicate in sorted coordinates
  let P : Fin n → Bool := fun i => decide ((0 : Q) <q y i)
  have hP_anti : ∀ i j : Fin n, i.val ≤ j.val → P j = true → P i = true := by
    intro i j hij hpj
    simp only [P, decide_eq_true_eq] at hpj ⊢
    exact Q.lt_of_lt_of_le hpj (hy_anti i j hij)
  have hP_card_eq : cardInt P = cardInt (fun v => decide ((0 : Q) <q g v)) := by
    unfold cardInt
    exact FinPerm.sumFinInt_perm σ (indInt (fun v => decide ((0 : Q) <q g v)))
  have hP_nn : 0 ≤ cardInt P := cardInt_nonneg P
  have hP_pos : 0 < cardInt P := by
    by_cases hp : 0 < cardInt P
    · exact hp
    · exfalso
      have hP0 : cardInt P = 0 := by omega
      have hall_zero : ∀ v : Fin n, g v ≈ 0 := by
        intro v
        let i := σ.invFun v
        have hPi : P i = false := by
          cases h : P i
          · rfl
          · have hlt := (antitone_bool_iff_lt_card P hP_anti i).1 h
            omega
        have hle0 : y i ≤q 0 := by
          simp only [P, decide_eq_false_iff_not] at hPi
          cases Q.lt_or_le 0 (y i) with
          | inl h => exact False.elim (hPi h)
          | inr h => exact h
        have hgy : y i = g v := by dsimp only [y, i]; rw [σ.right_inv]
        rw [hgy] at hle0
        exact Q.le_antisymm hle0 (hg_nn v)
      have hns0 : normSqQ g ≈ 0 :=
        Q.eq_trans (SumFinQ.congr (fun v => Q.eq_trans (Q.mul_congr (hall_zero v) (hall_zero v)) (Q.mul_zero 0)))
          (SumFinQ.zero n)
      exact Q.not_lt_of_le (Q.le_of_eq hns0) hg_pos
  let k : Nat := (cardInt P).toNat
  have hk_eq : (k : Int) = cardInt P := by omega
  have hk_pos : 0 < k := by omega
  have hk_half : 2 * (k : Int) ≤ (n : Int) := by omega
  have hk_le_n : k ≤ n := by omega
  have hy_pos_iff : ∀ i : Fin n, i.val < k ↔ (0 : Q) <q y i := by
    intro i
    have h1 := antitone_bool_iff_lt_card P hP_anti i
    have h2 : (k : Int) = cardInt P := hk_eq
    simp only [P, decide_eq_true_eq] at h1 h2
    rw [h1]
    constructor <;> (intro h; omega)
  have hy_zero_ge : ∀ i : Fin n, k ≤ i.val → y i ≈ 0 := by
    intro i hik
    have hnot : ¬ ((0 : Q) <q y i) := fun h => by have := (hy_pos_iff i).2 h; omega
    cases Q.lt_or_le 0 (y i) with
    | inl h => exact False.elim (hnot h)
    | inr h => exact Q.le_antisymm h (hy_nn i)
  -- Extended sorted vector `yExt r = y r` for `r < n`, else `0`
  let yExt : Nat → Q := fun r => if h : r < n then y ⟨r, h⟩ else 0
  have hyExt_nn : ∀ r : Nat, (0 : Q) ≤q yExt r := by
    intro r; dsimp only [yExt]; split
    · exact hy_nn _
    · exact Q.le_refl 0
  have hyExt_anti : ∀ r : Nat, yExt (r + 1) ≤q yExt r := by
    intro r; dsimp only [yExt]
    by_cases h1 : r + 1 < n
    · have h0 : r < n := by omega
      simp only [h1, h0, dite_true]
      exact hy_anti ⟨r, h0⟩ ⟨r + 1, h1⟩ (by dsimp only; omega)
    · simp only [h1, dite_false]
      split
      · exact hy_nn _
      · exact Q.le_refl 0
  have hyExt_zero_ge : ∀ r : Nat, k ≤ r → yExt r ≈ 0 := by
    intro r hr; dsimp only [yExt]
    by_cases h : r < n
    · simp only [h, dite_true]; exact hy_zero_ge ⟨r, h⟩ (by dsimp only; exact hr)
    · simp only [h, dite_false]; exact Q.eq_refl 0
  -- Prefix cuts `S_r = {σ(0), ..., σ(r)}` for `r : Fin k`
  let prefixCut (r : Nat) (v : Fin n) : Bool := decide ((σ.invFun v).val ≤ r)
  have hprefix_card : ∀ r : Nat, r < n → cardInt (prefixCut r) = (r + 1 : Int) := by
    intro r hr
    have hperm := FinPerm.sumFinInt_perm σ (indInt (prefixCut r))
    unfold cardInt; rw [← hperm]
    have hpt : sumFinInt n (fun i : Fin n => indInt (prefixCut r) (σ.toFun i)) =
        sumFinInt n (fun i : Fin n => if i.val < r + 1 then (1 : Int) else 0) :=
      SumFinInt.ext (fun i => by
        unfold indInt prefixCut
        rw [σ.left_inv]
        by_cases h : i.val ≤ r
        · have h' : i.val < r + 1 := by omega
          simp [h, h']
        · have h' : ¬ (i.val < r + 1) := by omega
          simp [h, h'])
    rw [hpt, cardInt_prefix_lt n (r + 1) (by omega)]; omega
  -- Cut ratios `ratio r = e(S_r, S_r^c) / (r + 1)` and constructive minimum over `Fin k`
  let ratio : Fin k → Q := fun r => ⟨cutEdgesInt G (prefixCut r.val), r.val + 1, Nat.succ_pos r.val⟩
  let rStar : Fin k := argminFin k hk_pos ratio
  let SStar : Fin n → Bool := prefixCut rStar.val
  let hMin : Q := ratio rStar
  have hrStar_lt_n : rStar.val < n := by have := rStar.isLt; omega
  have hSStar_card : cardInt SStar = (rStar.val + 1 : Int) := hprefix_card rStar.val hrStar_lt_n
  have hSStar_pos : 0 < cardInt SStar := by omega
  have hSStar_half : 2 * cardInt SStar ≤ (n : Int) := by have := rStar.isLt; omega
  have hMin_nn : (0 : Q) ≤q hMin := by
    rw [Q.nonneg_iff]; exact cutEdgesInt_nonneg G SStar
  have hMin_eq_cut : hMin * cardQ SStar ≈ cutEdgesQ G SStar := by
    unfold Q.eq
    simp only [Q.mul_num, Q.mul_denI]
    have hm_num : hMin.num = cutEdgesInt G SStar := rfl
    have hm_den : hMin.denI = ((rStar.val + 1 : Nat) : Int) := rfl
    have hc_num : (cardQ SStar).num = (rStar.val : Int) + 1 := by
      unfold cardQ; simp only [Q.ofInt_num]; exact hSStar_card
    have hc_den : (cardQ SStar).denI = 1 := rfl
    have he_num : (cutEdgesQ G SStar).num = cutEdgesInt G SStar := rfl
    have he_den : (cutEdgesQ G SStar).denI = 1 := rfl
    rw [hm_num, hm_den, hc_num, hc_den, he_num, he_den]
    have hcast : ((rStar.val + 1 : Nat) : Int) = (rStar.val : Int) + 1 := by omega
    rw [hcast, Int.mul_one, Int.mul_one]
  have hMin_le_all : ∀ r : Fin k, hMin * Q.ofNat (r.val + 1) ≤q cutEdgesQ G (prefixCut r.val) := by
    intro r
    have hle : hMin ≤q ratio r := argminFin_spec k hk_pos ratio r
    unfold Q.le at hle ⊢
    simp only [Q.mul_num, Q.mul_denI, Q.ofNat_num, Q.ofNat_denI, cutEdgesQ, Q.ofInt_num, Q.ofInt_denI,
               Int.mul_one] at hle ⊢
    have hr_den : (ratio r).denI = ((r.val + 1 : Nat) : Int) := rfl
    have hr_num : (ratio r).num = cutEdgesInt G (prefixCut r.val) := rfl
    rw [hr_den, hr_num] at hle
    exact hle
  -- Telescoping increments `Δ r = yExt r² - yExt (r + 1)² ≥ 0`
  let a : Nat → Q := fun r => yExt r * yExt r
  let Δ : Nat → Q := fun r => a r - a (r + 1)
  have hΔ_nn : ∀ r : Nat, (0 : Q) ≤q Δ r := fun r =>
    Q.sub_nonneg_of_le (Q.sq_le_sq_of_nonneg (hyExt_nn (r + 1)) (hyExt_anti r))
  -- Identity 1: `Σ_{r=0}^{k-1} (r + 1) Δ r ≈ normSqQ g`
  have htel_den : sumFinQ k (fun r : Fin k => Q.ofNat (r.val + 1) * Δ r.val) ≈ normSqQ g := by
    have h1 := telescoping_weighted_diff a k
    have ha_k : a k ≈ 0 :=
      Q.eq_trans (Q.mul_congr (hyExt_zero_ge k (Nat.le_refl k)) (hyExt_zero_ge k (Nat.le_refl k))) (Q.mul_zero 0)
    have h2 : sumFinQ k (fun r : Fin k => a r.val) - Q.ofNat k * a k ≈ sumFinQ k (fun r : Fin k => a r.val) :=
      Q.eq_trans (Q.sub_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_congr (Q.eq_refl _) ha_k) (Q.mul_zero _))) (Q.sub_zero _)
    -- Show `sumFinQ k (fun r => a r) ≈ sumFinQ n (fun i => y i * y i) ≈ normSqQ g`
    have hpad : ∀ (k0 m : Nat), k0 ≤ m → (∀ r, k0 ≤ r → a r ≈ 0) →
        sumFinQ m (fun i : Fin m => a i.val) ≈ sumFinQ k0 (fun r : Fin k0 => a r.val) := by
      intro k0 m hkm hzero
      induction m with
      | zero =>
        have hk0 : k0 = 0 := by omega
        subst hk0; exact Q.eq_refl 0
      | succ m' ih =>
        by_cases hkm' : k0 ≤ m'
        · simp only [sumFinQ]
          have hlast_zero : a (Fin.last m').val ≈ 0 := hzero m' hkm'
          exact Q.eq_trans (Q.add_congr (ih hkm') hlast_zero) (Q.add_zero _)
        · have heq : k0 = m' + 1 := by omega
          subst heq; exact Q.eq_refl _
    have ha_zero : ∀ r, k ≤ r → a r ≈ 0 := fun r hr =>
      Q.eq_trans (Q.mul_congr (hyExt_zero_ge r hr) (hyExt_zero_ge r hr)) (Q.mul_zero 0)
    have hsum_y : sumFinQ n (fun i : Fin n => a i.val) ≈ normSqQ g :=
      Q.eq_trans (SumFinQ.congr (fun i => by
        dsimp only [a, yExt]; simp only [i.isLt, dite_true]; exact Q.eq_refl _))
        (FinPerm.sumFinQ_perm σ (fun v => g v * g v))
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans (Q.eq_symm (hpad k n hk_le_n ha_zero)) hsum_y))
  -- Identity 2 (Coarea formula):
  -- `2 * Σ_{r=0}^{k-1} e(S_r, S_r^c) Δ r ≈ Σ_{u, v} A_{uv} |g u - g v| (g u + g v)`
  let W : Q := sumFinQ k (fun r : Fin k => cutEdgesQ G (prefixCut r.val) * Δ r.val)
  have hW_lb : hMin * normSqQ g ≤q W := by
    have h1 : sumFinQ k (fun r : Fin k => (hMin * Q.ofNat (r.val + 1)) * Δ r.val) ≤q W :=
      SumFinQ.le (fun r => Q.mul_le_mul_of_nonneg_right (hMin_le_all r) (hΔ_nn r.val))
    have h2 : sumFinQ k (fun r : Fin k => (hMin * Q.ofNat (r.val + 1)) * Δ r.val) ≈ hMin * normSqQ g :=
      Q.eq_trans (SumFinQ.congr (fun r => Q.mul_assoc hMin (Q.ofNat (r.val + 1)) (Δ r.val)))
        (Q.eq_trans (SumFinQ.mul_left hMin _) (Q.mul_congr (Q.eq_refl hMin) htel_den))
    exact Q.le_congr h2 (Q.eq_refl W) h1
  -- Express `cutEdgesQ G (prefixCut r)` in sorted indices `(i, j)`
  have hcut_sorted : ∀ r : Nat,
      cutEdgesQ G (prefixCut r) ≈
      sumFinQ n (fun i : Fin n => sumFinQ n (fun j : Fin n =>
        if i.val ≤ r ∧ r < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then (1 : Q) else 0)) := by
    intro r
    unfold cutEdgesQ cutEdgesInt edgeCountInt
    have hre1 : sumFinInt n (fun u => sumFinInt n (fun v =>
        if prefixCut r u && compl (prefixCut r) v && G.adj u v then 1 else 0)) =
        sumFinInt n (fun i => sumFinInt n (fun j =>
        if i.val ≤ r ∧ r < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then 1 else 0)) := by
      rw [← FinPerm.sumFinInt_perm σ]
      apply SumFinInt.ext; intro i
      rw [← FinPerm.sumFinInt_perm σ]
      apply SumFinInt.ext; intro j
      simp only [prefixCut, compl, σ.left_inv]
      by_cases hi : i.val ≤ r <;> by_cases hj : r < j.val <;> cases G.adj (σ.toFun i) (σ.toFun j)
      all_goals
        have hnot : ¬ (j.val ≤ r) ↔ r < j.val := ⟨Nat.lt_of_not_ge, Nat.not_le_of_gt⟩
        simp [hi, hj, hnot]
        try omega
    rw [hre1]
    exact Q.eq_trans (SumFinQ.ofInt_sum _) (SumFinQ.congr (fun i =>
      Q.eq_trans (SumFinQ.ofInt_sum _) (SumFinQ.congr (fun j => by split <;> exact Q.eq_refl _))))
  -- Compute `W` by swapping `Σ_r` inside `Σ_i Σ_j` and using `telescoping_interval_diff`!
  have hW_coarea : W ≈
      sumFinQ n (fun i : Fin n => sumFinQ n (fun j : Fin n =>
        if i.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then y i * y i - y j * y j else 0)) := by
    have step1 : W ≈ sumFinQ k (fun r : Fin k =>
        sumFinQ n (fun i : Fin n => sumFinQ n (fun j : Fin n =>
          if i.val ≤ r.val ∧ r.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then Δ r.val else 0))) :=
      SumFinQ.congr (fun r => by
        have h1 := Q.mul_congr (hcut_sorted r.val) (Q.eq_refl (Δ r.val))
        have h2 := Q.eq_symm (SumFinQ.mul_right (fun i : Fin n => sumFinQ n (fun j : Fin n =>
            if i.val ≤ r.val ∧ r.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then (1 : Q) else 0)) (Δ r.val))
        have h3 : sumFinQ n (fun i : Fin n =>
            (sumFinQ n (fun j : Fin n => if i.val ≤ r.val ∧ r.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then (1 : Q) else 0)) * Δ r.val) ≈
            sumFinQ n (fun i : Fin n => sumFinQ n (fun j : Fin n =>
              if i.val ≤ r.val ∧ r.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then Δ r.val else 0)) :=
          SumFinQ.congr (fun i : Fin n =>
            Q.eq_trans (Q.eq_symm (SumFinQ.mul_right (fun j : Fin n =>
              if i.val ≤ r.val ∧ r.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then (1 : Q) else 0) (Δ r.val)))
              (SumFinQ.congr (fun j : Fin n => by
                split
                · exact Q.one_mul _
                · exact Q.zero_mul _)))
        exact Q.eq_trans h1 (Q.eq_trans h2 h3))
    -- Swap `r` past `i` and `j`
    have step2 : sumFinQ k (fun r : Fin k =>
        sumFinQ n (fun i : Fin n => sumFinQ n (fun j : Fin n =>
          if i.val ≤ r.val ∧ r.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then Δ r.val else 0))) ≈
        sumFinQ n (fun i : Fin n => sumFinQ n (fun j : Fin n =>
          sumFinQ k (fun r : Fin k =>
            if i.val ≤ r.val ∧ r.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then Δ r.val else 0))) :=
      Q.eq_trans (SumFinQ.comm _) (SumFinQ.congr (fun i => SumFinQ.comm _))
    -- Evaluate inner `Σ_r` for each `(i, j)`
    have step3 : ∀ i j : Fin n,
        sumFinQ k (fun r : Fin k =>
          if i.val ≤ r.val ∧ r.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then Δ r.val else 0) ≈
        (if i.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then y i * y i - y j * y j else 0) := by
      intro i j
      by_cases hadj : G.adj (σ.toFun i) (σ.toFun j) = true
      · by_cases hij : i.val < j.val
        · simp only [hadj, hij, and_self, ite_true]
          have hinner : sumFinQ k (fun r : Fin k => if i.val ≤ r.val ∧ r.val < j.val ∧ True then Δ r.val else 0) ≈
              sumFinQ k (fun r : Fin k => if i.val ≤ r.val ∧ r.val < j.val then a r.val - a (r.val + 1) else 0) :=
            SumFinQ.congr (fun r => by simp only [and_true]; exact Q.eq_refl _)
          have htel := telescoping_interval_diff a i.val j.val hij k
          have hval : (if i.val < k then a i.val - a (Nat.min j.val k) else 0) ≈ y i * y i - y j * y j := by
            by_cases hik : i.val < k
            · simp only [hik, ite_true]
              have hai : a i.val = y i * y i := by dsimp only [a, yExt]; simp only [i.isLt, dite_true]
              rw [hai]
              by_cases hjk : j.val ≤ k
              · have hmin : Nat.min j.val k = j.val := Nat.min_eq_left hjk
                rw [hmin]
                have haj : a j.val = y j * y j := by dsimp only [a, yExt]; simp only [j.isLt, dite_true]
                rw [haj]; exact Q.eq_refl _
              · have hmin : Nat.min j.val k = k := Nat.min_eq_right (by omega)
                rw [hmin]
                have hak : a k ≈ 0 :=
                  Q.eq_trans (Q.mul_congr (hyExt_zero_ge k (Nat.le_refl k)) (hyExt_zero_ge k (Nat.le_refl k))) (Q.mul_zero 0)
                have hyj : y j * y j ≈ 0 :=
                  Q.eq_trans (Q.mul_congr (hy_zero_ge j (by omega)) (hy_zero_ge j (by omega))) (Q.mul_zero 0)
                exact Q.sub_congr (Q.eq_refl _) (Q.eq_trans hak (Q.eq_symm hyj))
            · simp only [hik, ite_false]
              have hyi : y i * y i ≈ 0 :=
                Q.eq_trans (Q.mul_congr (hy_zero_ge i (by omega)) (hy_zero_ge i (by omega))) (Q.mul_zero 0)
              have hyj : y j * y j ≈ 0 :=
                Q.eq_trans (Q.mul_congr (hy_zero_ge j (by omega)) (hy_zero_ge j (by omega))) (Q.mul_zero 0)
              exact Q.eq_symm (Q.eq_trans (Q.sub_congr hyi hyj) (Q.sub_zero 0))
          exact Q.eq_trans hinner (Q.eq_trans htel hval)
        · have hfalse : ¬ (i.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) = true) := fun h => hij h.1
          simp only [hfalse, ite_false]
          exact Q.eq_trans (SumFinQ.congr (fun r => by
            have hn : ¬ (i.val ≤ r.val ∧ r.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) = true) := by omega
            simp only [hn, ite_false]; exact Q.eq_refl 0)) (SumFinQ.zero k)
      · have hfalse : ¬ (i.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) = true) := fun h => hadj h.2
        simp only [hfalse, ite_false]
        exact Q.eq_trans (SumFinQ.congr (fun r => by
          have hn : ¬ (i.val ≤ r.val ∧ r.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) = true) := fun h => hadj h.2.2
          simp only [hn, ite_false]; exact Q.eq_refl 0)) (SumFinQ.zero k)
    exact Q.eq_trans step1 (Q.eq_trans step2 (SumFinQ.congr (fun i => SumFinQ.congr (fun j => step3 i j))))
  -- Double `W` to recover the full symmetric sum `Σ_{u~v} |g u - g v| (g u + g v)`!
  let absSum : Q := sumFinQ n (fun u => sumFinQ n (fun v =>
      if G.adj u v then (g u - g v).abs * (g u + g v) else 0))
  have h2W_eq : (Q.ofInt 2) * W ≈ absSum := by
    let F := fun i j : Fin n => if i.val < j.val ∧ G.adj (σ.toFun i) (σ.toFun j) then y i * y i - y j * y j else 0
    have hW2 : (Q.ofInt 2) * W ≈ sumFinQ n (fun i => sumFinQ n (fun j => F i j)) +
                                 sumFinQ n (fun i => sumFinQ n (fun j => F j i)) := by
      have hcomm := SumFinQ.comm (fun i j => F j i)
      exact Q.eq_trans (Q.two_mul W)
        (Q.add_congr hW_coarea (Q.eq_trans hW_coarea (Q.eq_symm hcomm)))
    have hpair : ∀ i j : Fin n,
        F i j + F j i ≈ (if G.adj (σ.toFun i) (σ.toFun j) then (y i - y j).abs * (y i + y j) else 0) := by
      intro i j
      dsimp only [F]
      cases hadj : G.adj (σ.toFun i) (σ.toFun j)
      · have hadj2 : G.adj (σ.toFun j) (σ.toFun i) = false := by rw [G.symm]; exact hadj
        simp only [hadj2, Bool.false_eq_true, and_false, ite_false]
        exact Q.add_zero 0
      · have hadj2 : G.adj (σ.toFun j) (σ.toFun i) = true := by rw [G.symm]; exact hadj
        simp only [hadj2, and_true, ite_true]
        by_cases hij : i.val < j.val
        · have hji : ¬ (j.val < i.val) := by omega
          simp only [hij, hji, ite_true, ite_false]
          have hge : y j ≤q y i := hy_anti i j (Nat.le_of_lt hij)
          have habs := Q.abs_eq_self_of_nonneg (Q.sub_nonneg_of_le hge)
          exact Q.eq_trans (Q.add_zero _)
            (Q.eq_trans (Q.eq_symm (Q.diff_sq (y i) (y j))) (Q.mul_congr (Q.eq_symm habs) (Q.eq_refl _)))
        · by_cases hji : j.val < i.val
          · simp only [hij, hji, ite_false, ite_true]
            have hge : y i ≤q y j := hy_anti j i (Nat.le_of_lt hji)
            have hle0 : y i - y j ≤q 0 := by
              have h1 := Q.add_le_add_right hge (-(y j))
              exact Q.le_congr (Q.eq_refl _) (Q.add_neg (y j)) h1
            have habs : (y i - y j).abs ≈ y j - y i :=
              Q.eq_trans (Q.abs_eq_neg_of_nonpos hle0) (Q.neg_sub (y i) (y j))
            exact Q.eq_trans (Q.zero_add _)
              (Q.eq_trans (Q.eq_symm (Q.diff_sq (y j) (y i)))
                (Q.mul_congr (Q.eq_symm habs) (Q.add_comm (y j) (y i))))
          · have heq : i = j := Fin.ext (by omega)
            subst heq
            rw [G.loopless] at hadj; cases hadj
    have hsum_sorted : sumFinQ n (fun i => sumFinQ n (fun j => F i j)) +
                       sumFinQ n (fun i => sumFinQ n (fun j => F j i)) ≈
        sumFinQ n (fun i => sumFinQ n (fun j =>
          if G.adj (σ.toFun i) (σ.toFun j) then (y i - y j).abs * (y i + y j) else 0)) :=
      Q.eq_trans (Q.eq_symm (SumFinQ.add _ _))
        (SumFinQ.congr (fun i => Q.eq_trans (Q.eq_symm (SumFinQ.add _ _)) (SumFinQ.congr (fun j => hpair i j))))
    have hreidx : sumFinQ n (fun i => sumFinQ n (fun j =>
        if G.adj (σ.toFun i) (σ.toFun j) then (y i - y j).abs * (y i + y j) else 0)) ≈ absSum :=
      Q.eq_trans (SumFinQ.congr (fun i => FinPerm.sumFinQ_perm σ (fun v =>
        if G.adj (σ.toFun i) v then (g (σ.toFun i) - g v).abs * (g (σ.toFun i) + g v) else 0)))
        (FinPerm.sumFinQ_perm σ (fun u => sumFinQ n (fun v =>
          if G.adj u v then (g u - g v).abs * (g u + g v) else 0)))
    exact Q.eq_trans hW2 (Q.eq_trans hsum_sorted hreidx)
  -- Cauchy–Schwarz on `absSum`!
  let fCS : Fin n → Fin n → Q := fun u v => if G.adj u v then (g u - g v).abs else 0
  let gCS : Fin n → Fin n → Q := fun u v => if G.adj u v then g u + g v else 0
  have hcs := SumFinQ.cauchy_schwarz2 fCS gCS
  have hcs_prod : sumFinQ n (fun u => sumFinQ n (fun v => fCS u v * gCS u v)) ≈ absSum :=
    SumFinQ.congr (fun u => SumFinQ.congr (fun v => by
      dsimp only [fCS, gCS]
      cases G.adj u v
      · exact Q.mul_zero 0
      · exact Q.eq_refl _))
  have hcs_f : sumFinQ n (fun u => sumFinQ n (fun v => fCS u v * fCS u v)) ≈ dirichletSumQ G g :=
    SumFinQ.congr (fun u => SumFinQ.congr (fun v => by
      dsimp only [fCS]
      cases G.adj u v
      · exact Q.mul_zero 0
      · exact Q.abs_sq (g u - g v)))
  -- Bound `Σ_{u~v} (g u + g v)² ≤ 4 d ‖g‖²`!
  have hcs_g : sumFinQ n (fun u => sumFinQ n (fun v => gCS u v * gCS u v)) ≤q
      (Q.ofInt 4) * (Q.ofNat d * normSqQ g) := by
    have hpt_le : sumFinQ n (fun u => sumFinQ n (fun v => gCS u v * gCS u v)) ≤q
        sumFinQ n (fun u => sumFinQ n (fun v =>
          if G.adj u v then (Q.ofInt 2) * (g u * g u + g v * g v) else 0)) :=
      SumFinQ.le (fun u => SumFinQ.le (fun v => by
        dsimp only [gCS]
        cases G.adj u v
        · exact Q.le_of_eq (Q.mul_zero 0)
        · exact Q.sq_add_le_two_mul_sq_add_sq (g u) (g v)))
    -- Split into `2 * (Σ_{u~v} g u² + Σ_{u~v} g v²) ≈ 4 d ‖g‖²`
    let t1 := fun u v => if G.adj u v then g u * g u else 0
    let t2 := fun u v => if G.adj u v then g v * g v else 0
    have hs1 : sumFinQ n (fun u => sumFinQ n (fun v => t1 u v)) ≈ Q.ofNat d * normSqQ g := by
      have p1 : sumFinQ n (fun u => sumFinQ n (fun v => t1 u v)) ≈
          sumFinQ n (fun u => Q.ofNat d * (g u * g u)) :=
        SumFinQ.congr (fun u => by
          have ha : sumFinQ n (fun v => t1 u v) ≈
              sumFinQ n (fun v => (if G.adj u v then (1 : Q) else 0) * (g u * g u)) :=
            SumFinQ.congr (fun v => by dsimp only [t1]; cases G.adj u v; exact Q.eq_symm (Q.zero_mul _); exact Q.eq_symm (Q.one_mul _))
          exact Q.eq_trans ha (Q.eq_trans (SumFinQ.mul_right _ (g u * g u)) (Q.mul_congr (regularQ G u) (Q.eq_refl _))))
      exact Q.eq_trans p1 (SumFinQ.mul_left (Q.ofNat d) (fun u => g u * g u))
    have hs2 : sumFinQ n (fun u => sumFinQ n (fun v => t2 u v)) ≈ Q.ofNat d * normSqQ g :=
      Q.eq_trans (SumFinQ.comm t2)
        (Q.eq_trans (SumFinQ.congr (fun v => SumFinQ.congr (fun u => by
          dsimp only [t1, t2]; rw [G.symm u v]; exact Q.eq_refl _))) hs1)
    have htot : sumFinQ n (fun u => sumFinQ n (fun v =>
        if G.adj u v then (Q.ofInt 2) * (g u * g u + g v * g v) else 0)) ≈
        (Q.ofInt 4) * (Q.ofNat d * normSqQ g) := by
      have p1 : sumFinQ n (fun u => sumFinQ n (fun v =>
          if G.adj u v then (Q.ofInt 2) * (g u * g u + g v * g v) else 0)) ≈
          (Q.ofInt 2) * (sumFinQ n (fun u => sumFinQ n (fun v => t1 u v)) +
                         sumFinQ n (fun u => sumFinQ n (fun v => t2 u v))) := by
        have s1 : sumFinQ n (fun u => sumFinQ n (fun v =>
            if G.adj u v then (Q.ofInt 2) * (g u * g u + g v * g v) else 0)) ≈
            sumFinQ n (fun u => sumFinQ n (fun v => (Q.ofInt 2) * (t1 u v + t2 u v))) :=
          SumFinQ.congr (fun u => SumFinQ.congr (fun v => by
            dsimp only [t1, t2]; cases G.adj u v
            · exact Q.eq_symm (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.add_zero 0)) (Q.mul_zero _))
            · exact Q.eq_refl _))
        have s2 := SumFinQ.congr (fun u => SumFinQ.mul_left (Q.ofInt 2) (fun v => t1 u v + t2 u v))
        have s3 := SumFinQ.mul_left (Q.ofInt 2) (fun u => sumFinQ n (fun v => t1 u v + t2 u v))
        have s4 := Q.mul_congr (Q.eq_refl (Q.ofInt 2))
          (Q.eq_trans (SumFinQ.congr (fun u => SumFinQ.add (fun v => t1 u v) (fun v => t2 u v))) (SumFinQ.add _ _))
        exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 s4))
      have p2 : (Q.ofInt 2) * (Q.ofNat d * normSqQ g + Q.ofNat d * normSqQ g) ≈
          (Q.ofInt 4) * (Q.ofNat d * normSqQ g) :=
        Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.two_mul _)))
          (Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.ofInt 2) (Q.ofInt 2) _))
            (Q.mul_congr (Q.eq_symm (Q.ofInt_mul 2 2)) (Q.eq_refl _)))
      exact Q.eq_trans p1 (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.add_congr hs1 hs2)) p2)
    exact Q.le_congr (Q.eq_refl _) htot hpt_le
  -- Combine: `4 * hMin² * ‖g‖² * ‖g‖² ≤ absSum² ≤ dirichletSumQ G g * (4 d ‖g‖²)`!
  have h2W_lb : (Q.ofInt 2) * (hMin * normSqQ g) ≤q absSum :=
    Q.le_congr (Q.eq_refl _) h2W_eq
      (Q.mul_le_mul_of_nonneg_left hW_lb (by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; omega))
  have hsq_lb : ((Q.ofInt 2) * (hMin * normSqQ g)) * ((Q.ofInt 2) * (hMin * normSqQ g)) ≤q
      absSum * absSum :=
    Q.sq_le_sq_of_nonneg (Q.mul_nonneg (by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; omega)
      (Q.mul_nonneg hMin_nn (Q.le_of_lt hg_pos))) h2W_lb
  have habs_ub : absSum * absSum ≤q dirichletSumQ G g * ((Q.ofInt 4) * (Q.ofNat d * normSqQ g)) :=
    Q.le_trans (Q.le_congr (Q.mul_congr hcs_prod hcs_prod) (Q.mul_congr hcs_f (Q.eq_refl _)) hcs)
      (Q.mul_le_mul_of_nonneg_left hcs_g (dirichletSumQ_nonneg G g))
  have hchain := Q.le_trans hsq_lb habs_ub
  -- Factor `4 * ‖g‖² > 0` from both sides!
  have hl_4 : ((Q.ofInt 2) * (hMin * normSqQ g)) * ((Q.ofInt 2) * (hMin * normSqQ g)) ≈
      ((Q.ofInt 4) * normSqQ g) * ((hMin * hMin) * normSqQ g) := by
    have h4 : (Q.ofInt 2) * (Q.ofInt 2) ≈ Q.ofInt 4 := Q.eq_symm (Q.ofInt_mul 2 2)
    calc ((Q.ofInt 2) * (hMin * normSqQ g)) * ((Q.ofInt 2) * (hMin * normSqQ g))
        ≈ ((Q.ofInt 2) * (Q.ofInt 2)) * ((hMin * normSqQ g) * (hMin * normSqQ g)) :=
          Q.eq_trans (Q.mul_assoc _ _ _)
            (Q.eq_trans (Q.mul_congr (Q.eq_refl _)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))))
              (Q.eq_symm (Q.mul_assoc _ _ _)))
      _ ≈ (Q.ofInt 4) * (normSqQ g * ((hMin * hMin) * normSqQ g)) :=
          Q.mul_congr h4
            (Q.eq_trans (Q.mul_assoc hMin (normSqQ g) (hMin * normSqQ g))
              (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm (normSqQ g) (hMin * normSqQ g)))
                (Q.eq_trans (Q.eq_symm (Q.mul_assoc hMin (hMin * normSqQ g) (normSqQ g)))
                  (Q.eq_trans (Q.mul_congr (Q.eq_symm (Q.mul_assoc hMin hMin (normSqQ g))) (Q.eq_refl _))
                    (Q.mul_comm ((hMin * hMin) * normSqQ g) (normSqQ g))))))
      _ ≈ ((Q.ofInt 4) * normSqQ g) * ((hMin * hMin) * normSqQ g) := Q.eq_symm (Q.mul_assoc _ _ _)
  have hr_4 : dirichletSumQ G g * ((Q.ofInt 4) * (Q.ofNat d * normSqQ g)) ≈
      ((Q.ofInt 4) * normSqQ g) * (Q.ofNat d * dirichletSumQ G g) := by
    calc dirichletSumQ G g * ((Q.ofInt 4) * (Q.ofNat d * normSqQ g))
        ≈ ((Q.ofInt 4) * (Q.ofNat d * normSqQ g)) * dirichletSumQ G g := Q.mul_comm _ _
      _ ≈ ((Q.ofInt 4) * (normSqQ g * Q.ofNat d)) * dirichletSumQ G g :=
          Q.mul_congr (Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)) (Q.eq_refl _)
      _ ≈ (((Q.ofInt 4) * normSqQ g) * Q.ofNat d) * dirichletSumQ G g :=
          Q.mul_congr (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.eq_refl _)
      _ ≈ ((Q.ofInt 4) * normSqQ g) * (Q.ofNat d * dirichletSumQ G g) := Q.mul_assoc _ _ _
  have h4pos : (0 : Q) <q Q.ofInt 4 := by rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
  have hcancel : (hMin * hMin) * normSqQ g ≤q Q.ofNat d * dirichletSumQ G g :=
    Q.le_of_mul_le_mul_left (Q.le_congr hl_4 hr_4 hchain) (Q.mul_pos h4pos hg_pos)
  -- Finally multiply by `|SStar|² ≥ 0` and substitute `hMin * |SStar| ≈ cutEdgesQ G SStar`!
  have hmulS := Q.mul_le_mul_of_nonneg_right hcancel (Q.sq_nonneg (cardQ SStar))
  have hl_fin : ((hMin * hMin) * normSqQ g) * (cardQ SStar * cardQ SStar) ≈
      (cutEdgesQ G SStar * cutEdgesQ G SStar) * normSqQ g := by
    calc ((hMin * hMin) * normSqQ g) * (cardQ SStar * cardQ SStar)
        ≈ (hMin * hMin) * (normSqQ g * (cardQ SStar * cardQ SStar)) := Q.mul_assoc _ _ _
      _ ≈ (hMin * hMin) * ((cardQ SStar * cardQ SStar) * normSqQ g) :=
          Q.mul_congr (Q.eq_refl _) (Q.mul_comm _ _)
      _ ≈ ((hMin * hMin) * (cardQ SStar * cardQ SStar)) * normSqQ g := Q.eq_symm (Q.mul_assoc _ _ _)
      _ ≈ ((hMin * cardQ SStar) * (hMin * cardQ SStar)) * normSqQ g :=
          Q.mul_congr (Q.eq_trans (Q.mul_assoc hMin hMin (cardQ SStar * cardQ SStar))
            (Q.eq_trans (Q.mul_congr (Q.eq_refl hMin)
              (Q.eq_trans (Q.eq_symm (Q.mul_assoc hMin (cardQ SStar) (cardQ SStar)))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm hMin (cardQ SStar)) (Q.eq_refl _))
                  (Q.mul_assoc (cardQ SStar) hMin (cardQ SStar)))))
              (Q.eq_symm (Q.mul_assoc hMin (cardQ SStar) (hMin * cardQ SStar))))) (Q.eq_refl _)
      _ ≈ (cutEdgesQ G SStar * cutEdgesQ G SStar) * normSqQ g :=
          Q.mul_congr (Q.mul_congr hMin_eq_cut hMin_eq_cut) (Q.eq_refl _)
  exact ⟨SStar, hSStar_pos, hSStar_half, Q.le_congr hl_fin (Q.eq_refl _) hmulS⟩

/-! ### Part 2B-2: Exact Rational Median Split & Full Discrete Cheeger Upper Bound -/

/-- Pointwise energy contraction for splitting `a = f u - m, b = f v - m` into positive and negative parts:
`(max(a, 0) - max(b, 0))² + (max(-a, 0) - max(-b, 0))² ≤ (a - b)²`. -/
private theorem pos_neg_part_energy_le (a b : Q) :
    (Q.max a 0 - Q.max b 0) * (Q.max a 0 - Q.max b 0) +
    (Q.max (-a) 0 - Q.max (-b) 0) * (Q.max (-a) 0 - Q.max (-b) 0) ≤q
    (a - b) * (a - b) := by
  have hneg_ge : ∀ x : Q, x ≤q 0 → (0 : Q) ≤q -x := fun x hx =>
    Q.le_congr (by unfold Q.eq; simp only [Q.neg_num, Q.neg_denI, Q.zero_num, Q.zero_denI, Int.neg_zero])
      (Q.eq_refl _) (Q.neg_le_neg hx)
  have hneg_le : ∀ x : Q, (0 : Q) ≤q x → -x ≤q 0 := fun x hx =>
    Q.le_congr (Q.eq_refl _)
      (by unfold Q.eq; simp only [Q.neg_num, Q.neg_denI, Q.zero_num, Q.zero_denI, Int.neg_zero])
      (Q.neg_le_neg hx)
  by_cases ha : (0 : Q) ≤q a
  · have hpa := Q.max_eq_left ha
    have hna := Q.max_eq_right (hneg_le a ha)
    by_cases hb : (0 : Q) ≤q b
    · have hpb := Q.max_eq_left hb
      have hnb := Q.max_eq_right (hneg_le b hb)
      have heq : (Q.max a 0 - Q.max b 0) * (Q.max a 0 - Q.max b 0) +
                 (Q.max (-a) 0 - Q.max (-b) 0) * (Q.max (-a) 0 - Q.max (-b) 0) ≈ (a - b) * (a - b) :=
        Q.eq_trans (Q.add_congr (Q.mul_congr (Q.sub_congr hpa hpb) (Q.sub_congr hpa hpb))
          (Q.eq_trans (Q.mul_congr (Q.eq_trans (Q.sub_congr hna hnb) (Q.sub_zero 0))
                                   (Q.eq_trans (Q.sub_congr hna hnb) (Q.sub_zero 0))) (Q.mul_zero 0)))
          (Q.add_zero _)
      exact Q.le_of_eq heq
    · have hb_le : b ≤q 0 := by cases Q.le_total b 0 with | inl h => exact h | inr h => exact False.elim (hb h)
      have hpb := Q.max_eq_right hb_le
      have hnb := Q.max_eq_left (hneg_ge b hb_le)
      have hl : (Q.max a 0 - Q.max b 0) * (Q.max a 0 - Q.max b 0) +
                (Q.max (-a) 0 - Q.max (-b) 0) * (Q.max (-a) 0 - Q.max (-b) 0) ≈ a * a + b * b := by
        have p1 : Q.max a 0 - Q.max b 0 ≈ a := Q.eq_trans (Q.sub_congr hpa hpb) (Q.sub_zero a)
        have p2 : Q.max (-a) 0 - Q.max (-b) 0 ≈ b :=
          Q.eq_trans (Q.sub_congr hna hnb) (Q.eq_trans (Q.zero_sub (-b)) (Q.neg_neg b))
        exact Q.add_congr (Q.mul_congr p1 p1) (Q.mul_congr p2 p2)
      -- Since `a ≥ 0, b ≤ 0`, `-2ab ≥ 0`, so `a² + b² ≤ a² + b² - 2ab ≈ (a - b)²`!
      have hneg_ab : (0 : Q) ≤q -((Q.ofInt 2) * (a * b)) := by
        have h1 : (0 : Q) ≤q (Q.ofInt 2) * (a * (-b)) :=
          Q.mul_nonneg (by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; omega) (Q.mul_nonneg ha (hneg_ge b hb_le))
        exact Q.le_congr (Q.eq_refl 0)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_neg a b)) (Q.mul_neg (Q.ofInt 2) (a * b))) h1
      have hle : a * a + b * b ≤q (a * a + b * b) - (Q.ofInt 2) * (a * b) :=
        Q.le_congr (Q.add_zero _) (Q.eq_refl _) (Q.add_le_add_left hneg_ab (a * a + b * b))
      exact Q.le_congr (Q.eq_symm hl) (Q.eq_symm (Q.sq_sub a b)) hle
  · have ha_le : a ≤q 0 := by cases Q.le_total a 0 with | inl h => exact h | inr h => exact False.elim (ha h)
    have hpa := Q.max_eq_right ha_le
    have hna := Q.max_eq_left (hneg_ge a ha_le)
    by_cases hb : (0 : Q) ≤q b
    · have hpb := Q.max_eq_left hb
      have hnb := Q.max_eq_right (hneg_le b hb)
      have hl : (Q.max a 0 - Q.max b 0) * (Q.max a 0 - Q.max b 0) +
                (Q.max (-a) 0 - Q.max (-b) 0) * (Q.max (-a) 0 - Q.max (-b) 0) ≈ b * b + a * a := by
        have p1 : Q.max a 0 - Q.max b 0 ≈ -b := Q.eq_trans (Q.sub_congr hpa hpb) (Q.zero_sub b)
        have p2 : Q.max (-a) 0 - Q.max (-b) 0 ≈ -a := Q.eq_trans (Q.sub_congr hna hnb) (Q.sub_zero (-a))
        have sq1 : (-b) * (-b) ≈ b * b := Q.eq_trans (Q.neg_mul b (-b)) (Q.eq_trans (Q.neg_congr (Q.mul_neg b b)) (Q.neg_neg _))
        have sq2 : (-a) * (-a) ≈ a * a := Q.eq_trans (Q.neg_mul a (-a)) (Q.eq_trans (Q.neg_congr (Q.mul_neg a a)) (Q.neg_neg _))
        exact Q.add_congr (Q.eq_trans (Q.mul_congr p1 p1) sq1) (Q.eq_trans (Q.mul_congr p2 p2) sq2)
      have hneg_ab : (0 : Q) ≤q -((Q.ofInt 2) * (a * b)) := by
        have h1 : (0 : Q) ≤q (Q.ofInt 2) * ((-a) * b) :=
          Q.mul_nonneg (by rw [Q.nonneg_iff]; simp only [Q.ofInt_num]; omega) (Q.mul_nonneg (hneg_ge a ha_le) hb)
        exact Q.le_congr (Q.eq_refl 0)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.neg_mul a b)) (Q.mul_neg (Q.ofInt 2) (a * b))) h1
      have hle : a * a + b * b ≤q (a * a + b * b) - (Q.ofInt 2) * (a * b) :=
        Q.le_congr (Q.add_zero _) (Q.eq_refl _) (Q.add_le_add_left hneg_ab (a * a + b * b))
      exact Q.le_congr (Q.eq_symm (Q.eq_trans hl (Q.add_comm _ _))) (Q.eq_symm (Q.sq_sub a b)) hle
    · have hb_le : b ≤q 0 := by cases Q.le_total b 0 with | inl h => exact h | inr h => exact False.elim (hb h)
      have hpb := Q.max_eq_right hb_le
      have hnb := Q.max_eq_left (hneg_ge b hb_le)
      have heq : (Q.max a 0 - Q.max b 0) * (Q.max a 0 - Q.max b 0) +
                 (Q.max (-a) 0 - Q.max (-b) 0) * (Q.max (-a) 0 - Q.max (-b) 0) ≈ (a - b) * (a - b) := by
        have p1 : Q.max a 0 - Q.max b 0 ≈ 0 := Q.eq_trans (Q.sub_congr hpa hpb) (Q.sub_zero 0)
        have p2 : Q.max (-a) 0 - Q.max (-b) 0 ≈ -(a - b) :=
          Q.eq_trans (Q.sub_congr hna hnb)
            (Q.eq_trans (Q.add_congr (Q.eq_refl (-a)) (Q.neg_neg b))
              (Q.eq_trans (Q.add_comm (-a) b) (Q.eq_symm (Q.neg_sub a b))))
        have sq2 : (-(a - b)) * (-(a - b)) ≈ (a - b) * (a - b) :=
          Q.eq_trans (Q.neg_mul _ _) (Q.eq_trans (Q.neg_congr (Q.mul_neg _ _)) (Q.neg_neg _))
        exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.mul_congr p1 p1) (Q.mul_zero 0))
          (Q.eq_trans (Q.mul_congr p2 p2) sq2)) (Q.zero_add _)
      exact Q.le_of_eq heq

/-- Pointwise norm identity: `max(a, 0)² + max(-a, 0)² ≈ a²`. -/
private theorem pos_neg_part_sq (a : Q) :
    Q.max a 0 * Q.max a 0 + Q.max (-a) 0 * Q.max (-a) 0 ≈ a * a := by
  by_cases ha : (0 : Q) ≤q a
  · have hpa := Q.max_eq_left ha
    have hna : Q.max (-a) 0 ≈ 0 := Q.max_eq_right
      (Q.le_congr (Q.eq_refl _)
        (by unfold Q.eq; simp only [Q.neg_num, Q.neg_denI, Q.zero_num, Q.zero_denI, Int.neg_zero])
        (Q.neg_le_neg ha))
    exact Q.eq_trans (Q.add_congr (Q.mul_congr hpa hpa) (Q.eq_trans (Q.mul_congr hna hna) (Q.mul_zero 0))) (Q.add_zero _)
  · have ha_le : a ≤q 0 := by cases Q.le_total a 0 with | inl h => exact h | inr h => exact False.elim (ha h)
    have hpa := Q.max_eq_right ha_le
    have hna : Q.max (-a) 0 ≈ -a := Q.max_eq_left
      (Q.le_congr (by unfold Q.eq; simp only [Q.neg_num, Q.neg_denI, Q.zero_num, Q.zero_denI, Int.neg_zero])
        (Q.eq_refl _) (Q.neg_le_neg ha_le))
    have sq_neg : (-a) * (-a) ≈ a * a :=
      Q.eq_trans (Q.neg_mul a (-a)) (Q.eq_trans (Q.neg_congr (Q.mul_neg a a)) (Q.neg_neg _))
    exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.mul_congr hpa hpa) (Q.mul_zero 0))
      (Q.eq_trans (Q.mul_congr hna hna) sq_neg)) (Q.zero_add _)

/-- **THEOREM 2B (Discrete Cheeger Upper Bound — Constructive Hard Direction):**
For EVERY `d`-regular graph `G` (`n > 0`), EVERY rational `λ₂`, and EVERY zero-mean rational
vector `f : V → Q` with `‖f‖² > 0` witnessing `⟨f, A f⟩ ≥ λ₂ ‖f‖²` (i.e. Rayleigh quotient
`E(f)/‖f‖² ≤ d - λ₂`), there EXISTS an explicit threshold cut `S` with `0 < |S|` and `2 |S| ≤ n`
satisfying:
`e(S, S^c)² ≤ 2 d (d - λ₂) · |S|²` (equivalently `h(G)² ≤ 2 d (d - λ₂)`). -/
theorem cheeger_sweep_upper_bound (G : RegGraph n d) (hn : 0 < n) {lam2 : Q}
    (f : Fin n → Q) (hf_zm : ZeroMean f) (hf_pos : (0 : Q) <q normSqQ f)
    (hf_ray : lam2 * normSqQ f ≤q quadFormQ G f f) :
    ∃ S : Fin n → Bool,
      0 < cardInt S ∧
      2 * cardInt S ≤ (n : Int) ∧
      cutEdgesQ G S * cutEdgesQ G S ≤q
      ((Q.ofInt 2) * (Q.ofNat d * (Q.ofNat d - lam2))) * (cardQ S * cardQ S) := by
  let R : Q := Q.ofNat d - lam2
  -- From `lam2 ‖f‖² ≤ ⟨f, Af⟩` and the exact Laplacian identity: `dirichletSumQ G f ≤ 2 R ‖f‖²`
  have h2pos : (0 : Q) <q Q.ofInt 2 := by rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
  have hdir_f : dirichletSumQ G f ≤q (Q.ofInt 2) * (R * normSqQ f) := by
    have h1 : Q.ofNat d * normSqQ f - quadFormQ G f f ≤q R * normSqQ f :=
      Q.le_congr (Q.eq_refl _) (Q.eq_symm (Q.right_distrib_sub (Q.ofNat d) lam2 (normSqQ f)))
        (Q.add_le_add_left (Q.neg_le_neg hf_ray) (Q.ofNat d * normSqQ f))
    exact Q.le_congr (Q.eq_symm (dirichletSumQ_eq G f)) (Q.eq_refl _)
      (Q.mul_le_mul_of_nonneg_left h1 (Q.le_of_lt h2pos))
  -- Exact rational median `m = f(σ(n / 2))` via constructive sort!
  let σ := FinPerm.sortDesc f
  have hmed_lt : n / 2 < n := by omega
  let m : Q := f (σ.toFun ⟨n / 2, hmed_lt⟩)
  let gp : Fin n → Q := fun v => Q.max (f v - m) 0
  let gm : Fin n → Q := fun v => Q.max (m - f v) 0
  have hgp_nn : ∀ v, (0 : Q) ≤q gp v := fun v => Q.max_le_right _ 0
  have hgm_nn : ∀ v, (0 : Q) ≤q gm v := fun v => Q.max_le_right _ 0
  -- Support bounds: both `gp` and `gm` have support size ≤ n / 2!
  have hgp_supp : 2 * cardInt (fun v => decide ((0 : Q) <q gp v)) ≤ (n : Int) := by
    have hperm := FinPerm.sumFinInt_perm σ (indInt (fun v => decide ((0 : Q) <q gp v)))
    unfold cardInt; rw [← hperm]
    have hle : sumFinInt n (fun i : Fin n => indInt (fun v => decide ((0 : Q) <q gp v)) (σ.toFun i)) ≤
        sumFinInt n (fun i : Fin n => if i.val < n / 2 then (1 : Int) else 0) := by
      apply SumFinInt.le; intro i
      by_cases hi : i.val < n / 2
      · unfold indInt; simp only [hi, ite_true]; split <;> omega
      · have hle_m : f (σ.toFun i) ≤q m :=
          FinPerm.sortDesc_antitone f (i := ⟨n / 2, hmed_lt⟩) (j := i) (by dsimp only; omega)
        have hsub_le : f (σ.toFun i) - m ≤q 0 :=
          Q.le_congr (Q.eq_refl _) (Q.add_neg m) (Q.add_le_add_right hle_m (-m))
        have hgp0 : gp (σ.toFun i) ≈ 0 := Q.max_eq_right hsub_le
        have hnotpos : ¬ ((0 : Q) <q gp (σ.toFun i)) := Q.not_lt_of_le (Q.le_of_eq hgp0)
        unfold indInt; simp [hi, hnotpos]
    rw [cardInt_prefix_lt n (n / 2) (Nat.div_le_self n 2)] at hle
    omega
  have hgm_supp : 2 * cardInt (fun v => decide ((0 : Q) <q gm v)) ≤ (n : Int) := by
    have hperm := FinPerm.sumFinInt_perm σ (indInt (fun v => decide ((0 : Q) <q gm v)))
    unfold cardInt; rw [← hperm]
    -- `gm(σ i) > 0` implies `i.val > n / 2`, so at most `n - (n / 2 + 1)` vertices!
    have hle : sumFinInt n (fun i : Fin n => indInt (fun v => decide ((0 : Q) <q gm v)) (σ.toFun i)) +
        sumFinInt n (fun i : Fin n => if i.val < n / 2 + 1 then (1 : Int) else 0) ≤
        sumFinInt n (fun _ => (1 : Int)) := by
      rw [← SumFinInt.add]
      apply SumFinInt.le; intro i
      by_cases hi : i.val < n / 2 + 1
      · have hge_m : m ≤q f (σ.toFun i) :=
          FinPerm.sortDesc_antitone f (i := i) (j := ⟨n / 2, hmed_lt⟩) (by dsimp only; omega)
        have hsub_le : m - f (σ.toFun i) ≤q 0 :=
          Q.le_congr (Q.eq_refl _) (Q.add_neg (f (σ.toFun i))) (Q.add_le_add_right hge_m (-(f (σ.toFun i))))
        have hgm0 : gm (σ.toFun i) ≈ 0 := Q.max_eq_right hsub_le
        have hnotpos : ¬ ((0 : Q) <q gm (σ.toFun i)) := Q.not_lt_of_le (Q.le_of_eq hgm0)
        unfold indInt; simp [hi, hnotpos]
      · unfold indInt; simp only [hi, ite_false, Int.add_zero]; split <;> omega
    rw [cardInt_prefix_lt n (n / 2 + 1) (by omega), SumFinInt.const, Int.mul_one] at hle
    omega
  -- Energy contraction: `dirichletSumQ G gp + dirichletSumQ G gm ≤ dirichletSumQ G f`
  have henergy : dirichletSumQ G gp + dirichletSumQ G gm ≤q dirichletSumQ G f := by
    have hsum := Q.eq_symm (SumFinQ.add (fun u => sumFinQ n (fun v => if G.adj u v then (gp u - gp v) * (gp u - gp v) else 0))
                                        (fun u => sumFinQ n (fun v => if G.adj u v then (gm u - gm v) * (gm u - gm v) else 0)))
    have hle : sumFinQ n (fun u =>
        sumFinQ n (fun v => if G.adj u v then (gp u - gp v) * (gp u - gp v) else 0) +
        sumFinQ n (fun v => if G.adj u v then (gm u - gm v) * (gm u - gm v) else 0)) ≤q
        dirichletSumQ G f := by
      apply SumFinQ.le; intro u
      have hinner := Q.eq_symm (SumFinQ.add (fun v => if G.adj u v then (gp u - gp v) * (gp u - gp v) else 0)
                                            (fun v => if G.adj u v then (gm u - gm v) * (gm u - gm v) else 0))
      refine Q.le_congr (Q.eq_symm hinner) (Q.eq_refl _) (SumFinQ.le (fun v => ?_))
      cases G.adj u v
      · exact Q.le_of_eq (Q.add_zero 0)
      · have hpt := pos_neg_part_energy_le (f u - m) (f v - m)
        have hgm_u : gm u ≈ Q.max (-(f u - m)) 0 := by
          dsimp only [gm]; unfold Q.max
          have hneg : m - f u ≈ -(f u - m) := Q.eq_symm (Q.neg_sub (f u) m)
          by_cases h1 : m - f u ≤q 0
          · have h2 : -(f u - m) ≤q 0 := Q.le_congr hneg (Q.eq_refl 0) h1
            simp only [h1, h2, ite_true]; exact Q.eq_refl 0
          · have h2 : ¬ (-(f u - m) ≤q 0) := fun h => h1 (Q.le_congr (Q.eq_symm hneg) (Q.eq_refl 0) h)
            simp only [h1, h2, ite_false]; exact hneg
        have hgm_v : gm v ≈ Q.max (-(f v - m)) 0 := by
          dsimp only [gm]; unfold Q.max
          have hneg : m - f v ≈ -(f v - m) := Q.eq_symm (Q.neg_sub (f v) m)
          by_cases h1 : m - f v ≤q 0
          · have h2 : -(f v - m) ≤q 0 := Q.le_congr hneg (Q.eq_refl 0) h1
            simp only [h1, h2, ite_true]; exact Q.eq_refl 0
          · have h2 : ¬ (-(f v - m) ≤q 0) := fun h => h1 (Q.le_congr (Q.eq_symm hneg) (Q.eq_refl 0) h)
            simp only [h1, h2, ite_false]; exact hneg
        have hdiff_uv : (f u - m) - (f v - m) ≈ f u - f v :=
          Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.neg_sub (f v) m))
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm m (-(f v))))
              (Q.eq_trans (Q.add_add_add_comm (f u) (-m) (-(f v)) m)
                (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.neg_add_self m)) (Q.add_zero _))))
        exact Q.le_congr (Q.add_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_symm (Q.sub_congr hgm_u hgm_v)) (Q.eq_symm (Q.sub_congr hgm_u hgm_v))))
          (Q.mul_congr hdiff_uv hdiff_uv) hpt
    exact Q.le_congr (Q.eq_symm hsum) (Q.eq_refl _) hle
  -- Norm identity + variance bound: `‖gp‖² + ‖gm‖² ≈ ‖f‖² + n m² ≥ ‖f‖²`
  have hnorm_ge : normSqQ f ≤q normSqQ gp + normSqQ gm := by
    have hsum_eq : normSqQ gp + normSqQ gm ≈ sumFinQ n (fun v => (f v - m) * (f v - m)) := by
      have h1 := Q.eq_symm (SumFinQ.add (fun v => gp v * gp v) (fun v => gm v * gm v))
      have h2 : sumFinQ n (fun v => gp v * gp v + gm v * gm v) ≈ sumFinQ n (fun v => (f v - m) * (f v - m)) :=
        SumFinQ.congr (fun v => by
          have hgm_v : gm v ≈ Q.max (-(f v - m)) 0 := by
            dsimp only [gm]; unfold Q.max
            have hneg : m - f v ≈ -(f v - m) := Q.eq_symm (Q.neg_sub (f v) m)
            by_cases h1 : m - f v ≤q 0
            · have h2 : -(f v - m) ≤q 0 := Q.le_congr hneg (Q.eq_refl 0) h1
              simp only [h1, h2, ite_true]; exact Q.eq_refl 0
            · have h2 : ¬ (-(f v - m) ≤q 0) := fun h => h1 (Q.le_congr (Q.eq_symm hneg) (Q.eq_refl 0) h)
              simp only [h1, h2, ite_false]; exact hneg
          exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.mul_congr hgm_v hgm_v)) (pos_neg_part_sq (f v - m)))
      exact Q.eq_trans h1 h2
    have hvar : sumFinQ n (fun v => (f v - m) * (f v - m)) ≈ normSqQ f + Q.ofNat n * (m * m) := by
      have s1 := SumFinQ.congr (fun v => Q.sq_sub (f v) m)
      have s2 : sumFinQ n (fun v => (f v * f v + m * m) - (Q.ofInt 2) * (f v * m)) ≈
          (normSqQ f + Q.ofNat n * (m * m)) - (Q.ofInt 2) * (sumFinQ n f * m) :=
        Q.eq_trans (SumFinQ.sub _ _)
          (Q.sub_congr (Q.eq_trans (SumFinQ.add _ _) (Q.add_congr (Q.eq_refl _) (SumFinQ.const n (m * m))))
            (Q.eq_trans (SumFinQ.mul_left (Q.ofInt 2) _) (Q.mul_congr (Q.eq_refl _) (SumFinQ.mul_right f m))))
      have sz : (Q.ofInt 2) * (sumFinQ n f * m) ≈ 0 :=
        Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_congr hf_zm (Q.eq_refl m)) (Q.zero_mul m)))
          (Q.mul_zero _)
      exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans (Q.sub_congr (Q.eq_refl _) sz) (Q.sub_zero _)))
    have hnm2_nn : (0 : Q) ≤q Q.ofNat n * (m * m) :=
      Q.mul_nonneg (by rw [Q.nonneg_iff]; simp only [Q.ofNat_num]; omega) (Q.sq_nonneg m)
    exact Q.le_congr (Q.add_zero _) (Q.eq_symm (Q.eq_trans hsum_eq hvar)) (Q.add_le_add_left hnm2_nn (normSqQ f))
  -- Note `0 ≤ 2 R` since `0 ≤ dirichletSumQ G f ≤ 2 R ‖f‖²` and `‖f‖² > 0`!
  have h2R_nn : (0 : Q) ≤q (Q.ofInt 2) * R := by
    have h1 : (0 : Q) ≤q ((Q.ofInt 2) * R) * normSqQ f :=
      Q.le_trans (dirichletSumQ_nonneg G f) (Q.le_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc _ _ _)) hdir_f)
    exact Q.le_of_mul_le_mul_right (Q.le_congr (Q.eq_symm (Q.zero_mul _)) (Q.eq_refl _) h1) hf_pos
  -- Mediant inequality: `dirichletSumQ gp + dirichletSumQ gm ≤ (2 R) * (‖gp‖² + ‖gm‖²)`!
  have hmediant : dirichletSumQ G gp + dirichletSumQ G gm ≤q
      ((Q.ofInt 2) * R) * normSqQ gp + ((Q.ofInt 2) * R) * normSqQ gm := by
    have h1 : dirichletSumQ G gp + dirichletSumQ G gm ≤q ((Q.ofInt 2) * R) * normSqQ f :=
      Q.le_trans henergy (Q.le_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc _ _ _)) hdir_f)
    have h2 : ((Q.ofInt 2) * R) * normSqQ f ≤q ((Q.ofInt 2) * R) * (normSqQ gp + normSqQ gm) :=
      Q.mul_le_mul_of_nonneg_left hnorm_ge h2R_nn
    exact Q.le_trans h1 (Q.le_congr (Q.eq_refl _) (Q.left_distrib ((Q.ofInt 2) * R) _ _) h2)
  -- Helper: finish from ANY `g` with `g ≥ 0`, `supp ≤ n/2`, `‖g‖² > 0`, and `dirichletSumQ G g ≤ (2 R) ‖g‖²`!
  have finish : ∀ g : Fin n → Q,
      (∀ v, (0 : Q) ≤q g v) →
      2 * cardInt (fun v => decide ((0 : Q) <q g v)) ≤ (n : Int) →
      (0 : Q) <q normSqQ g →
      dirichletSumQ G g ≤q ((Q.ofInt 2) * R) * normSqQ g →
      ∃ S : Fin n → Bool, 0 < cardInt S ∧ 2 * cardInt S ≤ (n : Int) ∧
        cutEdgesQ G S * cutEdgesQ G S ≤q ((Q.ofInt 2) * (Q.ofNat d * R)) * (cardQ S * cardQ S) := by
    intro g hnn hsupp hpos hdir_g
    obtain ⟨S, hSpos, hShalf, hsw⟩ := cheeger_sweep_nonneg_half G g hnn hsupp hpos
    refine ⟨S, hSpos, hShalf, ?_⟩
    have hDnn : (0 : Q) ≤q Q.ofNat d := by rw [Q.nonneg_iff]; simp only [Q.ofNat_num]; omega
    have h1 : (Q.ofNat d * dirichletSumQ G g) * (cardQ S * cardQ S) ≤q
        (Q.ofNat d * (((Q.ofInt 2) * R) * normSqQ g)) * (cardQ S * cardQ S) :=
      Q.mul_le_mul_of_nonneg_right (Q.mul_le_mul_of_nonneg_left hdir_g hDnn) (Q.sq_nonneg _)
    have hr : (Q.ofNat d * (((Q.ofInt 2) * R) * normSqQ g)) * (cardQ S * cardQ S) ≈
        (((Q.ofInt 2) * (Q.ofNat d * R)) * (cardQ S * cardQ S)) * normSqQ g := by
      have p1 : Q.ofNat d * (((Q.ofInt 2) * R) * normSqQ g) ≈ ((Q.ofInt 2) * (Q.ofNat d * R)) * normSqQ g :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.ofNat d) ((Q.ofInt 2) * R) (normSqQ g)))
          (Q.mul_congr (Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.ofNat d) (Q.ofInt 2) R))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm (Q.ofNat d) (Q.ofInt 2)) (Q.eq_refl R))
              (Q.mul_assoc (Q.ofInt 2) (Q.ofNat d) R))) (Q.eq_refl _))
      exact Q.eq_trans (Q.mul_congr p1 (Q.eq_refl _))
        (Q.eq_trans (Q.mul_assoc _ (normSqQ g) _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm (normSqQ g) _)) (Q.eq_symm (Q.mul_assoc _ _ _))))
    exact Q.le_of_mul_le_mul_right (Q.le_trans hsw (Q.le_congr (Q.eq_refl _) hr h1)) hpos
  -- Decidably pick the winning half `gp` or `gm`!
  by_cases hgp_pos : (0 : Q) <q normSqQ gp
  · by_cases hgp_win : dirichletSumQ G gp ≤q ((Q.ofInt 2) * R) * normSqQ gp
    · exact finish gp hgp_nn hgp_supp hgp_pos hgp_win
    · -- Then `gp` strictly exceeds `(2 R) ‖gp‖²`, so `gm` MUST satisfy `dirichletSumQ G gm ≤ (2 R) ‖gm‖²` and `‖gm‖² > 0`!
      have hgp_gt : ((Q.ofInt 2) * R) * normSqQ gp <q dirichletSumQ G gp := by
        cases Q.lt_or_le (((Q.ofInt 2) * R) * normSqQ gp) (dirichletSumQ G gp) with
        | inl h => exact h
        | inr h => exact False.elim (hgp_win h)
      have hgm_win : dirichletSumQ G gm ≤q ((Q.ofInt 2) * R) * normSqQ gm := by
        by_cases hw : dirichletSumQ G gm ≤q ((Q.ofInt 2) * R) * normSqQ gm
        · exact hw
        · exfalso
          have hgm_gt : ((Q.ofInt 2) * R) * normSqQ gm <q dirichletSumQ G gm := by
            cases Q.lt_or_le (((Q.ofInt 2) * R) * normSqQ gm) (dirichletSumQ G gm) with
            | inl h => exact h
            | inr h => exact False.elim (hw h)
          -- Sum of strict inequalities contradicts `hmediant`!
          have hsum_gt : ((Q.ofInt 2) * R) * normSqQ gp + ((Q.ofInt 2) * R) * normSqQ gm <q
              dirichletSumQ G gp + dirichletSumQ G gm := by
            have hstep1 : ((Q.ofInt 2) * R) * normSqQ gp + ((Q.ofInt 2) * R) * normSqQ gm <q
                dirichletSumQ G gp + ((Q.ofInt 2) * R) * normSqQ gm := by
              unfold Q.lt at hgp_gt ⊢
              simp only [Q.add_num, Q.add_denI]
              let A := ((Q.ofInt 2) * R) * normSqQ gp
              let B := dirichletSumQ G gp
              let C := ((Q.ofInt 2) * R) * normSqQ gm
              change (A.num * C.denI + C.num * A.denI) * (B.denI * C.denI) <
                     (B.num * C.denI + C.num * B.denI) * (A.denI * C.denI)
              have h1 : (A.num * B.denI) * (C.denI * C.denI) < (B.num * A.denI) * (C.denI * C.denI) :=
                Q.int_mul_lt_mul_of_pos_right hgp_gt (Q.int_mul_pos C.denI_pos C.denI_pos)
              rw [Int.add_mul, Int.add_mul]
              have e1 : A.num * C.denI * (B.denI * C.denI) = (A.num * B.denI) * (C.denI * C.denI) := by ac_rfl
              have e2 : C.num * A.denI * (B.denI * C.denI) = C.num * B.denI * (A.denI * C.denI) := by ac_rfl
              have e3 : B.num * C.denI * (A.denI * C.denI) = (B.num * A.denI) * (C.denI * C.denI) := by ac_rfl
              rw [e1, e2, e3]; omega
            exact Q.lt_of_lt_of_le hstep1 (Q.add_le_add_left (Q.le_of_lt hgm_gt) _)
          exact Q.not_lt_of_le hmediant hsum_gt
      have hgm_pos : (0 : Q) <q normSqQ gm := by
        by_cases hp : (0 : Q) <q normSqQ gm
        · exact hp
        · exfalso
          have hgm0 : normSqQ gm ≈ 0 := by
            cases Q.lt_or_le 0 (normSqQ gm) with
            | inl h => exact False.elim (hp h)
            | inr h => exact Q.le_antisymm h (normSqQ_nonneg gm)
          have hdir_gm0 : dirichletSumQ G gm ≈ 0 :=
            Q.le_antisymm (Q.le_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_congr (Q.eq_refl _) hgm0) (Q.mul_zero _)) hgm_win)
              (dirichletSumQ_nonneg G gm)
          have hgp_le : dirichletSumQ G gp ≤q ((Q.ofInt 2) * R) * normSqQ gp :=
            Q.le_congr (Q.eq_trans (Q.add_congr (Q.eq_refl _) hdir_gm0) (Q.add_zero _))
              (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_congr (Q.eq_refl _) hgm0) (Q.mul_zero _))) (Q.add_zero _))
              hmediant
          exact hgp_win hgp_le
      exact finish gm hgm_nn hgm_supp hgm_pos hgm_win
  · -- `‖gp‖² = 0`, so `gp ≡ 0`, hence `dirichletSumQ G gp ≈ 0`, so `gm` wins automatically!
    have hgp0 : normSqQ gp ≈ 0 := by
      cases Q.lt_or_le 0 (normSqQ gp) with
      | inl h => exact False.elim (hgp_pos h)
      | inr h => exact Q.le_antisymm h (normSqQ_nonneg gp)
    have hgm_pos : (0 : Q) <q normSqQ gm :=
      Q.lt_of_lt_of_le hf_pos (Q.le_congr (Q.eq_refl _) (Q.eq_trans (Q.add_congr hgp0 (Q.eq_refl _)) (Q.zero_add _)) hnorm_ge)
    have hgp_zero_pt : ∀ v, gp v ≈ 0 := by
      intro v
      have hsq := SumFinQ.eq_zero_of_sum_eq_zero (fun u => Q.sq_nonneg (gp u)) hgp0 v
      rw [Q.eq_zero_iff] at hsq ⊢; simp only [Q.mul_num] at hsq
      by_cases hz : (gp v).num = 0
      · exact hz
      · have := Q.int_sq_pos_of_ne_zero hz; omega
    have hdir_gp0 : dirichletSumQ G gp ≈ 0 := by
      unfold dirichletSumQ
      exact Q.eq_trans (SumFinQ.congr (fun u =>
        Q.eq_trans (SumFinQ.congr (fun v => by
          cases G.adj u v
          · exact Q.eq_refl 0
          · have hd : gp u - gp v ≈ 0 := Q.eq_trans (Q.sub_congr (hgp_zero_pt u) (hgp_zero_pt v)) (Q.sub_zero 0)
            exact Q.eq_trans (Q.mul_congr hd hd) (Q.mul_zero 0))) (SumFinQ.zero n))) (SumFinQ.zero n)
    have hgm_win : dirichletSumQ G gm ≤q ((Q.ofInt 2) * R) * normSqQ gm :=
      Q.le_congr (Q.eq_trans (Q.add_congr hdir_gp0 (Q.eq_refl _)) (Q.zero_add _))
        (Q.eq_trans (Q.add_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl _) hgp0) (Q.mul_zero _)) (Q.eq_refl _)) (Q.zero_add _))
        hmediant
    exact finish gm hgm_nn hgm_supp hgm_pos hgm_win

end RegGraph
end UniversalExpander
