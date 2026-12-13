-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import UniversalExpander.Rat
import UniversalExpander.Graph
import UniversalExpander.Theorem1_Mixing

/-!
# Theorem 4: Tanner / Sipser–Spielman Expander Code Minimum-Distance Theorem

100% choice-free `Init`-only Lean 4 proof for ALL `d`-regular Tanner graphs `G` and ALL
local linear codes of minimum distance `δ₀ > λ`, derived directly from Theorem 1
(Sharpened Expander Mixing Lemma) and double counting.

Main results:
- `sipser_spielman_distance_bound`:
    For every nonzero codeword `F ⊆ E` (every incident vertex has `F`-degree `≥ δ₀`),
    `δ₀ (δ₀ - λ) · (d · n) ≤ d (d - λ) · (2 |F|)`.
- `sipser_spielman_distance_bound_undirected`:
    In undirected edge counts (`2 |F| = dirWeight`, `2 |E| = d · n`),
    `δ₀ (δ₀ - λ) · |E| ≤ d (d - λ) · |F|`.
- `sipser_spielman_repetition_tight`: When `δ₀ = d`, every nonzero codeword satisfies `|F| = |E|`.
-/

namespace UniversalExpander
namespace RegGraph

variable {n d : Nat}

/-- An edge-codeword `F ⊆ E` of a Tanner code on `G` with local minimum distance `δ₀`:
every vertex incident to at least one edge of `F` has degree at least `δ₀` in `F`. -/
structure TannerCodeword (G : RegGraph n d) (delta0 : Nat) where
  inCode : Fin n → Fin n → Bool
  symm : ∀ u v, inCode u v = inCode v u
  sub_graph : ∀ u v, inCode u v = true → G.adj u v = true
  local_min_dist : ∀ u, (∃ v, inCode u v = true) →
    (delta0 : Int) ≤ sumFinInt n (fun v => if inCode u v then 1 else 0)

namespace TannerCodeword

/-- Active vertex support `S(F) = {u ∈ V : ∃ v, (u, v) ∈ F}` (decidable `Bool`). -/
def support {G : RegGraph n d} {delta0 : Nat} (cw : TannerCodeword G delta0) (u : Fin n) : Bool :=
  existsFin n (fun v => cw.inCode u v)

/-- Directed edge weight `2 |F| = Σ_{u, v} 1_F(u, v)`. -/
def dirWeightInt {G : RegGraph n d} {delta0 : Nat} (cw : TannerCodeword G delta0) : Int :=
  sumFinInt n (fun u => sumFinInt n (fun v => if cw.inCode u v then 1 else 0))

/-- Rational directed edge weight `2 |F|`. -/
def dirWeightQ {G : RegGraph n d} {delta0 : Nat} (cw : TannerCodeword G delta0) : Q :=
  Q.ofInt (dirWeightInt cw)

/-- Double-counting lower bound: `δ₀ · |S| ≤ 2 |F|`. -/
theorem delta0_mul_support_le_dirWeight {G : RegGraph n d} {delta0 : Nat}
    (cw : TannerCodeword G delta0) :
    (delta0 : Int) * cardInt cw.support ≤ cw.dirWeightInt := by
  unfold dirWeightInt cardInt
  rw [← SumFinInt.mul_left]
  apply SumFinInt.le; intro u
  cases hu : cw.support u
  · unfold indInt
    simp only [hu, Bool.false_eq_true, ite_false, Int.mul_zero]
    exact SumFinInt.nonneg (fun v => by split <;> omega)
  · unfold indInt
    simp only [hu, ite_true, Int.mul_one]
    have hex : ∃ v, cw.inCode u v = true := existsFin_eq_true.1 hu
    exact cw.local_min_dist u hex

/-- Upper bound: every edge of `F` lies in `G` with both endpoints in `S`, so `2 |F| ≤ e_G(S, S)`. -/
theorem dirWeight_le_edgeCount_support {G : RegGraph n d} {delta0 : Nat}
    (cw : TannerCodeword G delta0) :
    cw.dirWeightInt ≤ edgeCountInt G cw.support cw.support := by
  unfold dirWeightInt edgeCountInt
  apply SumFinInt.le; intro u
  apply SumFinInt.le; intro v
  cases hfv : cw.inCode u v
  · simp only [Bool.false_eq_true, ite_false]
    split <;> omega
  · have hu : cw.support u = true := existsFin_eq_true.2 ⟨v, hfv⟩
    have hv : cw.support v = true := existsFin_eq_true.2 ⟨u, by rw [cw.symm]; exact hfv⟩
    have hadj : G.adj u v = true := cw.sub_graph u v hfv
    simp [hu, hv, hadj]

/-- Every codeword has `2 |F| ≤ d · n`. -/
theorem dirWeight_le_dn {G : RegGraph n d} {delta0 : Nat}
    (cw : TannerCodeword G delta0) :
    cw.dirWeightInt ≤ (d : Int) * (n : Int) := by
  unfold dirWeightInt
  have h1 : sumFinInt n (fun u => sumFinInt n (fun v => if cw.inCode u v then 1 else 0)) ≤
      sumFinInt n (fun _ => (d : Int)) := by
    apply SumFinInt.le; intro u
    rw [← G.regular u]
    apply SumFinInt.le; intro v
    cases hfv : cw.inCode u v
    · simp only [Bool.false_eq_true, ite_false]; split <;> omega
    · simp [cw.sub_graph u v hfv]
  rw [SumFinInt.const, Int.mul_comm] at h1
  exact h1

/-- Nonzero codeword implies positive active vertex support `|S| > 0`. -/
theorem support_pos_of_dirWeight_pos {G : RegGraph n d} {delta0 : Nat}
    (cw : TannerCodeword G delta0) (hpos : 0 < cw.dirWeightInt) :
    0 < cardInt cw.support := by
  by_cases hS : 0 < cardInt cw.support
  · exact hS
  · exfalso
    have hnn := cardInt_nonneg cw.support
    have hS0 : cardInt cw.support = 0 := by omega
    have hall_false : ∀ u : Fin n, cw.support u = false := by
      have h0 : sumFinQ n (indQ cw.support) ≈ 0 :=
        Q.eq_trans (sumFinQ_indQ cw.support) (by unfold cardQ; rw [hS0]; exact Q.eq_refl 0)
      intro u
      have hu := SumFinQ.eq_zero_of_sum_eq_zero (fun v => by
        unfold indQ; cases cw.support v
        · exact Q.le_refl 0
        · rw [Q.nonneg_iff]; simp only [ite_true, Q.one_num]; omega) h0 u
      cases hsu : cw.support u
      · rfl
      · unfold indQ at hu; rw [hsu] at hu; simp only [ite_true] at hu
        rw [Q.eq_zero_iff] at hu; simp only [Q.one_num] at hu; omega
    have hw0 : cw.dirWeightInt = 0 := by
      unfold dirWeightInt
      have hz : sumFinInt n (fun u => sumFinInt n (fun v => if cw.inCode u v then 1 else 0)) =
          sumFinInt n (fun _ => (0 : Int)) := by
        apply SumFinInt.ext; intro u
        have hnone := existsFin_eq_false.1 (hall_false u)
        have hz2 : sumFinInt n (fun v => if cw.inCode u v then 1 else 0) = sumFinInt n (fun _ => (0 : Int)) :=
          SumFinInt.ext (fun v => by simp [hnone v])
        rw [hz2, SumFinInt.zero]
      rw [hz, SumFinInt.zero]
    omega

end TannerCodeword

/-- **THEOREM 4 (Tanner / Sipser–Spielman Expander Code Minimum-Distance Theorem, Directed-Edge Form):**
For EVERY `d`-regular graph `G` (`n > 0`) with upper spectral bound `λ`, EVERY local code
minimum distance `δ₀` with `λ < δ₀ ≤ d`, and EVERY nonzero Tanner codeword `cw` (`2|F| > 0`):
`δ₀ (δ₀ - λ) · (d · n) ≤ d (d - λ) · (2 |F|)`. -/
theorem sipser_spielman_distance_bound (G : RegGraph n d) (hn : 0 < n) {lam : Q}
    (hup : HasUpperSpectralBound G lam) {delta0 : Nat}
    (hgap : lam <q Q.ofNat delta0) (hd0 : delta0 ≤ d)
    (cw : TannerCodeword G delta0) (hnz : 0 < cw.dirWeightInt) :
    (Q.ofNat delta0 * (Q.ofNat delta0 - lam)) * (Q.ofNat d * Q.ofNat n) ≤q
    (Q.ofNat d * (Q.ofNat d - lam)) * cw.dirWeightQ := by
  let S := cw.support
  let s := cardQ S
  let N := Q.ofNat n
  let D := Q.ofNat d
  let Δ := Q.ofNat delta0
  let W := cw.dirWeightQ
  have hSpos : (0 : Q) <q s := by
    rw [Q.pos_iff]; unfold s cardQ; simp only [Q.ofInt_num]
    exact cw.support_pos_of_dirWeight_pos hnz
  have hNpos : (0 : Q) <q N := by rw [Q.pos_iff]; simp only [N, Q.ofNat_num]; omega
  have hΔ_le_D : Δ ≤q D := by
    unfold Q.le; simp only [Δ, D, Q.ofNat_num, Q.ofNat_denI, Int.mul_one]; omega
  have hd_sub_pos : (0 : Q) <q D - lam := by
    have hlt : lam <q D := Q.lt_of_lt_of_le hgap hΔ_le_D
    unfold Q.lt at hlt ⊢
    simp only [Q.zero_num, Q.zero_denI, Q.sub_num, Q.sub_denI, Int.zero_mul, Int.mul_one, Int.neg_mul] at hlt ⊢
    omega
  have hΔ_nn : (0 : Q) ≤q Δ := by rw [Q.nonneg_iff]; simp only [Δ, Q.ofNat_num]; omega
  have hD_nn : (0 : Q) ≤q D := by rw [Q.nonneg_iff]; simp only [D, Q.ofNat_num]; omega
  -- Step 1: Double counting gives `Δ * s ≤ W ≤ e(S, S)`
  have hΔs_le_W : Δ * s ≤q W := by
    have h1 := Q.ofInt_le.2 cw.delta0_mul_support_le_dirWeight
    exact Q.le_congr (Q.ofInt_mul (delta0 : Int) (cardInt S)) (Q.eq_refl W) h1
  have hW_le_E : W ≤q edgeCountQ G S S :=
    Q.ofInt_le.2 cw.dirWeight_le_edgeCount_support
  have hΔs_le_E : Δ * s ≤q edgeCountQ G S S := Q.le_trans hΔs_le_W hW_le_E
  -- Step 2: Apply Theorem 1 (one-sided sharpened EML): `N * e(S, S) - D * s^2 ≤ lam * (s * (N - s))`
  have heml := expander_mixing_upper_same G hn hup S
  have hNE : N * (Δ * s) ≤q N * edgeCountQ G S S :=
    Q.mul_le_mul_of_nonneg_left hΔs_le_E (Q.le_of_lt hNpos)
  have hcomb : N * (Δ * s) ≤q D * (s * s) + lam * (s * (N - s)) := by
    have hadd := Q.add_le_add_right heml (D * (s * s))
    have hup_eq : N * edgeCountQ G S S ≤q D * (s * s) + lam * (s * (N - s)) :=
      Q.le_congr (Q.sub_add_cancel (N * edgeCountQ G S S) (D * (s * s)))
        (Q.add_comm (lam * (s * (N - s))) (D * (s * s))) hadd
    exact Q.le_trans hNE hup_eq
  -- Factor out `s > 0` on both sides: `s * (N * Δ) ≤ s * ((D - lam) * s + lam * N)`
  have hlhs_f : N * (Δ * s) ≈ s * (N * Δ) :=
    Q.eq_trans (Q.eq_symm (Q.mul_assoc N Δ s)) (Q.mul_comm (N * Δ) s)
  have hrhs_f : D * (s * s) + lam * (s * (N - s)) ≈ s * ((D - lam) * s + lam * N) := by
    have p1 : D * (s * s) ≈ s * (D * s) :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc D s s))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm D s) (Q.eq_refl s)) (Q.mul_assoc s D s))
    have p2 : lam * (s * (N - s)) ≈ s * (lam * N - lam * s) :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc lam s (N - s)))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm lam s) (Q.eq_refl _))
          (Q.eq_trans (Q.mul_assoc s lam (N - s))
            (Q.mul_congr (Q.eq_refl s) (Q.left_distrib_sub lam N s))))
    have p3 : D * s + (lam * N - lam * s) ≈ (D - lam) * s + lam * N :=
      Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm (lam * N) (-(lam * s))))
        (Q.eq_trans (Q.eq_symm (Q.add_assoc (D * s) (-(lam * s)) (lam * N)))
          (Q.add_congr (Q.eq_symm (Q.right_distrib_sub D lam s)) (Q.eq_refl _)))
    exact Q.eq_trans (Q.add_congr p1 p2)
      (Q.eq_trans (Q.eq_symm (Q.left_distrib s _ _)) (Q.mul_congr (Q.eq_refl s) p3))
  have hstep1 : N * Δ ≤q (D - lam) * s + lam * N :=
    Q.le_of_mul_le_mul_left (Q.le_congr hlhs_f hrhs_f hcomb) hSpos
  -- Step 3: Subtract `lam * N` → `(Δ - lam) * N ≤ (D - lam) * s`
  have hstep2 : (Δ - lam) * N ≤q (D - lam) * s := by
    have hsub2 := Q.add_le_add_right hstep1 (-(lam * N))
    have hl : N * Δ + (-(lam * N)) ≈ (Δ - lam) * N :=
      Q.eq_trans (Q.add_congr (Q.mul_comm N Δ) (Q.eq_refl _)) (Q.eq_symm (Q.right_distrib_sub Δ lam N))
    have hr : ((D - lam) * s + lam * N) + (-(lam * N)) ≈ (D - lam) * s :=
      Q.add_sub_cancel ((D - lam) * s) (lam * N)
    exact Q.le_congr hl hr hsub2
  -- Step 4: Multiply by `Δ ≥ 0` and chain with `(D - lam) * (Δ * s) ≤ (D - lam) * W`:
  have hstep3 : (Δ * (Δ - lam)) * N ≤q (D - lam) * W := by
    have m1 : Δ * ((Δ - lam) * N) ≤q Δ * ((D - lam) * s) :=
      Q.mul_le_mul_of_nonneg_left hstep2 hΔ_nn
    have m2 : (D - lam) * (Δ * s) ≤q (D - lam) * W :=
      Q.mul_le_mul_of_nonneg_left hΔs_le_W (Q.le_of_lt hd_sub_pos)
    have hmid : Δ * ((D - lam) * s) ≈ (D - lam) * (Δ * s) :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc Δ (D - lam) s))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm Δ (D - lam)) (Q.eq_refl s)) (Q.mul_assoc (D - lam) Δ s))
    exact Q.le_trans (Q.le_congr (Q.eq_symm (Q.mul_assoc Δ (Δ - lam) N)) hmid m1) m2
  -- Step 5: Multiply both sides by `D ≥ 0` and rearrange!
  have hstep4 : D * ((Δ * (Δ - lam)) * N) ≤q D * ((D - lam) * W) :=
    Q.mul_le_mul_of_nonneg_left hstep3 hD_nn
  have hl_fin : D * ((Δ * (Δ - lam)) * N) ≈ (Δ * (Δ - lam)) * (D * N) :=
    Q.eq_trans (Q.eq_symm (Q.mul_assoc D (Δ * (Δ - lam)) N))
      (Q.eq_trans (Q.mul_congr (Q.mul_comm D (Δ * (Δ - lam))) (Q.eq_refl N))
        (Q.mul_assoc (Δ * (Δ - lam)) D N))
  have hr_fin : D * ((D - lam) * W) ≈ (D * (D - lam)) * W :=
    Q.eq_symm (Q.mul_assoc D (D - lam) W)
  exact Q.le_congr hl_fin hr_fin hstep4

/-- **THEOREM 4 (Undirected-Edge Form):**
If `2 |F| = dirWeightInt cw` and `2 |E| = d · n`, then
`δ₀ (δ₀ - λ) · |E| ≤ d (d - λ) · |F|` (i.e. `|F| / |E| ≥ δ₀(δ₀ - λ) / (d(d - λ))`). -/
theorem sipser_spielman_distance_bound_undirected (G : RegGraph n d) (hn : 0 < n) {lam : Q}
    (hup : HasUpperSpectralBound G lam) {delta0 : Nat}
    (hgap : lam <q Q.ofNat delta0) (hd0 : delta0 ≤ d)
    (cw : TannerCodeword G delta0) (hnz : 0 < cw.dirWeightInt)
    {cardF cardE : Int} (hF : 2 * cardF = cw.dirWeightInt) (hE : 2 * cardE = (d : Int) * (n : Int)) :
    (Q.ofNat delta0 * (Q.ofNat delta0 - lam)) * Q.ofInt cardE ≤q
    (Q.ofNat d * (Q.ofNat d - lam)) * Q.ofInt cardF := by
  have hmain := sipser_spielman_distance_bound G hn hup hgap hd0 cw hnz
  have hE_eq : Q.ofNat d * Q.ofNat n ≈ (Q.ofInt 2) * Q.ofInt cardE :=
    Q.eq_trans (Q.eq_symm (Q.ofInt_mul (d : Int) (n : Int)))
      (by rw [← hE]; exact Q.ofInt_mul 2 cardE)
  have hF_eq : cw.dirWeightQ ≈ (Q.ofInt 2) * Q.ofInt cardF := by
    unfold TannerCodeword.dirWeightQ; rw [← hF]; exact Q.ofInt_mul 2 cardF
  have hl : (Q.ofNat delta0 * (Q.ofNat delta0 - lam)) * (Q.ofNat d * Q.ofNat n) ≈
      (Q.ofInt 2) * ((Q.ofNat delta0 * (Q.ofNat delta0 - lam)) * Q.ofInt cardE) :=
    Q.eq_trans (Q.mul_congr (Q.eq_refl _) hE_eq)
      (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ (Q.ofInt 2) _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm _ (Q.ofInt 2)) (Q.eq_refl _)) (Q.mul_assoc (Q.ofInt 2) _ _)))
  have hr : (Q.ofNat d * (Q.ofNat d - lam)) * cw.dirWeightQ ≈
      (Q.ofInt 2) * ((Q.ofNat d * (Q.ofNat d - lam)) * Q.ofInt cardF) :=
    Q.eq_trans (Q.mul_congr (Q.eq_refl _) hF_eq)
      (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ (Q.ofInt 2) _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm _ (Q.ofInt 2)) (Q.eq_refl _)) (Q.mul_assoc (Q.ofInt 2) _ _)))
  have h2pos : (0 : Q) <q Q.ofInt 2 := by rw [Q.pos_iff]; simp only [Q.ofInt_num]; omega
  exact Q.le_of_mul_le_mul_left (Q.le_congr hl hr hmain) h2pos

/-- **Tightness Corollary (`δ₀ = d`, Local Repetition Code):**
When `δ₀ = d > λ`, the sharpened bound proves `2 |F| = d · n` (every nonzero codeword is all-1s!). -/
theorem sipser_spielman_repetition_tight (G : RegGraph n d) (hn : 0 < n) {lam : Q}
    (hup : HasUpperSpectralBound G lam) (hgap : lam <q Q.ofNat d) (hd : 0 < d)
    (cw : TannerCodeword G d) (hnz : 0 < cw.dirWeightInt) :
    cw.dirWeightInt = (d : Int) * (n : Int) := by
  have hmain := sipser_spielman_distance_bound G hn hup hgap (Nat.le_refl d) cw hnz
  have hDpos : (0 : Q) <q Q.ofNat d := by rw [Q.pos_iff]; simp only [Q.ofNat_num]; omega
  have hsub_pos : (0 : Q) <q Q.ofNat d - lam := by
    unfold Q.lt at hgap ⊢
    simp only [Q.zero_num, Q.zero_denI, Q.sub_num, Q.sub_denI, Int.zero_mul, Int.mul_one, Int.neg_mul] at hgap ⊢
    omega
  have hlb : Q.ofNat d * Q.ofNat n ≤q cw.dirWeightQ :=
    Q.le_of_mul_le_mul_left hmain (Q.mul_pos hDpos hsub_pos)
  have hlb_int : (d : Int) * (n : Int) ≤ cw.dirWeightInt :=
    Q.ofInt_le.1 (Q.le_congr (Q.eq_symm (Q.ofInt_mul (d : Int) (n : Int))) (Q.eq_refl _) hlb)
  have hub_int := cw.dirWeight_le_dn
  omega

end RegGraph
end UniversalExpander
