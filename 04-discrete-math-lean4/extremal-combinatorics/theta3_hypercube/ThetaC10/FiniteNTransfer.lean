-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Arithmetic Finite-n Transfer & Constant-Comparison Lemmas (Choice-Free `Init`-Only)

IMPORTANT SCOPE STATEMENT:
This module formalizes ONLY pure rational-arithmetic implications (`QNat`) and
rational comparisons of stated constants. It does NOT formalize hypercube graphs
`Q_n`, `C_10`-freeness, `Θ_{5,5,...,5}`-freeness, flag-algebra averaging, or
local SDP certificate checking. Those combinatorial and computer-verified steps
are carried out externally (see `REPORT_E1_C10_THETA_LEAN4.md` and the standalone
zero-float verifier `verify_e1_standalone.py`).
Only `ThetaC10.Theta3Exact` (`π_e(Θ_{3,...,3}) = 1/2`) is an end-to-end graph-level
Lean 4 proof on `Q_n`.

Contents:
  1. `transfer_arith_flag_averaging`: pure rational-arithmetic inequality showing that
     if a rational `rho` satisfies the assumed averaging inequality `havg` and
     bad-fraction bound `hbad`, then `rho ≤ U + (B * M + C_diag) / (n - d_1)`.
  2. `transfer_arith_threshold_strict_lt` and `transfer_arith_all_n_strict_lt`:
     closed-form threshold `N_0` giving `rho < T` for every `n ≥ N_0`, plus
     exact 2-term quadratic-overlap variant `U + K / (n - 3) + K_2 / ((n - 2) * (n - 3)) < T`.
  3. Concrete arithmetic instantiations (`transfer_arith_theta5_below_one_third`,
     `transfer_arith_c10_below_one_third`, including the exact `tau_0` quadratic
     overlap term `2 / ((n - 2)(n - 3))`) and rational comparisons of stated constants
     (`const_cmp_*`).
-/

namespace ThetaC10

/-! ## 1. Exact Positive-Denominator Rational Arithmetic (Choice-Free) -/

structure QNat where
  num : Nat
  den : Nat
  hden : 0 < den

namespace QNat

def le (a b : QNat) : Prop :=
  a.num * b.den ≤ b.num * a.den

def lt (a b : QNat) : Prop :=
  a.num * b.den < b.num * a.den

def add (a b : QNat) : QNat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def mul (a b : QNat) : QNat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def divNat (a : QNat) (m : Nat) (hm : 0 < m) : QNat :=
  ⟨a.num, a.den * m, Nat.mul_pos a.hden hm⟩

theorem le_refl (a : QNat) : le a a :=
  Nat.le_refl _

theorem le_trans {a b c : QNat} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den hbc
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    have ha : a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    have hb : b.num * a.den * c.den = b.num * c.den * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
    have hc : c.num * b.den * a.den = c.num * a.den * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_right h3 b.hden

theorem lt_of_le_of_lt {a b c : QNat} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold le lt at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Nat.mul_lt_mul_of_pos_right hbc a.hden
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by
    have ha : a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    have hb : b.num * a.den * c.den = b.num * c.den * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
    have hc : c.num * b.den * a.den = c.num * a.den * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
    rw [ha, ← hc]
    exact Nat.lt_of_le_of_lt h1 (by rw [hb]; exact h2)
  cases Nat.lt_or_ge (a.num * c.den) (c.num * a.den) with
  | inl h => exact h
  | inr hge => exact absurd h3 (Nat.not_lt_of_ge (Nat.mul_le_mul_right b.den hge))

theorem add_le_add {a b c d : QNat} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  unfold le add at *
  have h1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    Nat.mul_le_mul_right _ hab
  have h2 : c.num * d.den * (a.den * b.den) ≤ d.num * c.den * (a.den * b.den) :=
    Nat.mul_le_mul_right _ hcd
  have hl : (a.num * c.den + c.num * a.den) * (b.den * d.den)
          = a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by
    rw [Nat.add_mul]
    have t1 : a.num * c.den * (b.den * d.den) = a.num * b.den * (c.den * d.den) := by ac_rfl
    have t2 : c.num * a.den * (b.den * d.den) = c.num * d.den * (a.den * b.den) := by ac_rfl
    rw [t1, t2]
  have hr : (b.num * d.den + d.num * b.den) * (a.den * c.den)
          = b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := by
    rw [Nat.add_mul]
    have t1 : b.num * d.den * (a.den * c.den) = b.num * a.den * (c.den * d.den) := by ac_rfl
    have t2 : d.num * b.den * (a.den * c.den) = d.num * c.den * (a.den * b.den) := by ac_rfl
    rw [t1, t2]
  rw [hl, hr]
  exact Nat.add_le_add h1 h2

theorem divNat_antitone (a : QNat) {m1 m2 : Nat} (h1 : 0 < m1) (h2 : 0 < m2) (hle : m1 ≤ m2) :
    le (divNat a m2 h2) (divNat a m1 h1) := by
  unfold le divNat
  dsimp only
  have h : a.num * (a.den * m1) ≤ a.num * (a.den * m2) :=
    Nat.mul_le_mul_left a.num (Nat.mul_le_mul_left a.den hle)
  exact h

end QNat

/-! ## 2. Pure Rational-Arithmetic Averaging Transfer Lemma -/

/-- Pure rational-arithmetic transfer lemma (no graph definitions):
    Given arbitrary naturals `N_good, N_bad` (`N_good + N_bad > 0`) and rationals
    `rho, U, M, B, C_diag : QNat` satisfying the assumed inequalities
      `havg : rho ≤ (N_good / (N_good + N_bad)) * U + (N_bad / (N_good + N_bad)) * M + C_diag / (n - d1)`
      `hbad : N_bad / (N_good + N_bad) ≤ B / (n - d1)`,
    we conclude `rho ≤ U + (B * M + C_diag) / (n - d1)`. -/
theorem transfer_arith_flag_averaging
    (n d1 N_good N_bad : Nat) (hn : d1 < n) (hNtot : 0 < N_good + N_bad)
    (rho U M B C_diag : QNat)
    (havg : QNat.le rho
      (QNat.add
        (QNat.add
          (QNat.mul ⟨N_good, N_good + N_bad, hNtot⟩ U)
          (QNat.mul ⟨N_bad, N_good + N_bad, hNtot⟩ M))
        (QNat.divNat C_diag (n - d1) (Nat.sub_pos_of_lt hn))))
    (hbad : QNat.le ⟨N_bad, N_good + N_bad, hNtot⟩
      (QNat.divNat B (n - d1) (Nat.sub_pos_of_lt hn))) :
    QNat.le rho
      (QNat.add U
        (QNat.divNat (QNat.add (QNat.mul B M) C_diag) (n - d1) (Nat.sub_pos_of_lt hn))) := by
  have hm : 0 < n - d1 := Nat.sub_pos_of_lt hn
  have hgood_le : QNat.le (QNat.mul ⟨N_good, N_good + N_bad, hNtot⟩ U) U := by
    unfold QNat.le QNat.mul
    dsimp only
    have hng : N_good ≤ N_good + N_bad := Nat.le_add_right N_good N_bad
    calc N_good * U.num * U.den
        = N_good * (U.num * U.den) := Nat.mul_assoc _ _ _
      _ ≤ (N_good + N_bad) * (U.num * U.den) := Nat.mul_le_mul_right _ hng
      _ = U.num * ((N_good + N_bad) * U.den) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (N_good + N_bad) U.num, Nat.mul_assoc]
  have hbad_le : QNat.le (QNat.mul ⟨N_bad, N_good + N_bad, hNtot⟩ M)
                         (QNat.divNat (QNat.mul B M) (n - d1) hm) := by
    unfold QNat.le QNat.mul QNat.divNat at *
    dsimp only at *
    have hmul := Nat.mul_le_mul_right (M.num * M.den) hbad
    have hl : N_bad * M.num * (B.den * M.den * (n - d1))
            = N_bad * (B.den * (n - d1)) * (M.num * M.den) := by ac_rfl
    have hr : B.num * M.num * ((N_good + N_bad) * M.den)
            = B.num * (N_good + N_bad) * (M.num * M.den) := by ac_rfl
    rw [hl, hr]
    exact hmul
  have hstep1 := QNat.add_le_add (QNat.add_le_add hgood_le hbad_le) (QNat.le_refl (QNat.divNat C_diag (n - d1) hm))
  have hcomb := QNat.le_trans havg hstep1
  have hreassoc : QNat.le
      (QNat.add (QNat.add U (QNat.divNat (QNat.mul B M) (n - d1) hm))
                (QNat.divNat C_diag (n - d1) hm))
      (QNat.add U (QNat.divNat (QNat.add (QNat.mul B M) C_diag) (n - d1) hm)) := by
    unfold QNat.le QNat.add QNat.divNat
    dsimp only
    let P := QNat.mul B M
    let m := n - d1
    have heq :
      ((U.num * (P.den * m) + P.num * U.den) * (C_diag.den * m) +
        C_diag.num * (U.den * (P.den * m))) * (U.den * (P.den * C_diag.den * m))
      =
      (U.num * (P.den * C_diag.den * m) +
        (P.num * C_diag.den + C_diag.num * P.den) * U.den) *
        (U.den * (P.den * m) * (C_diag.den * m)) := by
      have hL1 : (U.num * (P.den * m) + P.num * U.den) * (C_diag.den * m) +
                 C_diag.num * (U.den * (P.den * m))
               = (U.num * (P.den * C_diag.den * m) +
                  (P.num * C_diag.den + C_diag.num * P.den) * U.den) * m := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
        have t1 : U.num * (P.den * m) * (C_diag.den * m) = U.num * (P.den * C_diag.den * m) * m := by ac_rfl
        have t2 : P.num * U.den * (C_diag.den * m) = P.num * C_diag.den * U.den * m := by ac_rfl
        have t3 : C_diag.num * (U.den * (P.den * m)) = C_diag.num * P.den * U.den * m := by ac_rfl
        rw [t1, t2, t3]; omega
      rw [hL1]
      rw [Nat.mul_assoc]
      congr 1
      ac_rfl
    exact Nat.le_of_eq heq
  exact QNat.le_trans hcomb hreassoc

/-! ## 3. Closed-Form Arithmetic Threshold Lemmas (`U + K / (n - d1) < T`) -/

/-- Closed-form threshold `N_0` guaranteeing `U + K / (n - d1) < T` for every `n ≥ N_0`. -/
def explicitThreshold (d1 : Nat) (U K T : QNat) : Nat :=
  d1 + 1 + (K.num * U.den * T.den) / (K.den * (T.num * U.den - U.num * T.den))

theorem explicitThreshold_gt (d1 : Nat) (U K T : QNat) :
    d1 < explicitThreshold d1 U K T := by
  unfold explicitThreshold
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self d1) (Nat.le_add_right _ _)

theorem sub_pos_of_threshold {d1 n : Nat} {U K T : QNat}
    (hn : explicitThreshold d1 U K T ≤ n) : 0 < n - d1 :=
  Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (explicitThreshold_gt d1 U K T) hn)

/-- Pure rational-arithmetic threshold lemma:
    if `U < T` and `n ≥ explicitThreshold d1 U K T`, then `U + K / (n - d1) < T`. -/
theorem transfer_arith_threshold_strict_lt
    (d1 n : Nat) (U K T : QNat)
    (hUT : QNat.lt U T)
    (hn : explicitThreshold d1 U K T ≤ n) :
    QNat.lt (QNat.add U (QNat.divNat K (n - d1) (sub_pos_of_threshold hn))) T := by
  have hgap_pos : 0 < T.num * U.den - U.num * T.den := by
    unfold QNat.lt at hUT; omega
  have hden_pos : 0 < K.den * (T.num * U.den - U.num * T.den) :=
    Nat.mul_pos K.hden hgap_pos
  have hm_ge : (K.num * U.den * T.den) / (K.den * (T.num * U.den - U.num * T.den)) + 1 ≤ n - d1 := by
    unfold explicitThreshold at hn; omega
  have hdiv_lt : K.num * U.den * T.den < (n - d1) * (K.den * (T.num * U.den - U.num * T.den)) := by
    have h1 := Nat.lt_div_mul_add hden_pos (a := K.num * U.den * T.den)
    have h2 : ((K.num * U.den * T.den) / (K.den * (T.num * U.den - U.num * T.den)) + 1) *
              (K.den * (T.num * U.den - U.num * T.den))
            ≤ (n - d1) * (K.den * (T.num * U.den - U.num * T.den)) :=
      Nat.mul_le_mul_right _ hm_ge
    have h3 : (K.num * U.den * T.den) / (K.den * (T.num * U.den - U.num * T.den)) *
              (K.den * (T.num * U.den - U.num * T.den)) +
              K.den * (T.num * U.den - U.num * T.den)
            = ((K.num * U.den * T.den) / (K.den * (T.num * U.den - U.num * T.den)) + 1) *
              (K.den * (T.num * U.den - U.num * T.den)) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  unfold QNat.lt QNat.add QNat.divNat
  dsimp only
  let m := n - d1
  rw [Nat.add_mul]
  have h1 : U.num * (K.den * m) * T.den = U.num * T.den * (K.den * m) := by ac_rfl
  have h2 : T.num * (U.den * (K.den * m)) = T.num * U.den * (K.den * m) := by ac_rfl
  have h3 : K.num * U.den * T.den < (T.num * U.den - U.num * T.den) * (K.den * m) := by
    have hre : m * (K.den * (T.num * U.den - U.num * T.den))
             = (T.num * U.den - U.num * T.den) * (K.den * m) := by ac_rfl
    rw [← hre]; exact hdiv_lt
  have hsub : U.num * T.den * (K.den * m) + (T.num * U.den - U.num * T.den) * (K.den * m)
            = T.num * U.den * (K.den * m) := by
    rw [← Nat.add_mul]
    have : U.num * T.den + (T.num * U.den - U.num * T.den) = T.num * U.den := by
      unfold QNat.lt at hUT; omega
    rw [this]
  rw [h1, h2]
  omega

/-- Combined pure rational-arithmetic implication: assuming `havg` and `hbad`,
    deduces `rho < T` for every `n ≥ explicitThreshold d1 U (B*M + C_diag) T`. -/
theorem transfer_arith_all_n_strict_lt
    (d1 n N_good N_bad : Nat) (hNtot : 0 < N_good + N_bad)
    (rho U M B C_diag T : QNat)
    (hUT : QNat.lt U T)
    (hn : explicitThreshold d1 U (QNat.add (QNat.mul B M) C_diag) T ≤ n)
    (havg : QNat.le rho
      (QNat.add
        (QNat.add
          (QNat.mul ⟨N_good, N_good + N_bad, hNtot⟩ U)
          (QNat.mul ⟨N_bad, N_good + N_bad, hNtot⟩ M))
        (QNat.divNat C_diag (n - d1) (sub_pos_of_threshold hn))))
    (hbad : QNat.le ⟨N_bad, N_good + N_bad, hNtot⟩
      (QNat.divNat B (n - d1) (sub_pos_of_threshold hn))) :
    QNat.lt rho T := by
  have hd1 : d1 < n := Nat.lt_of_lt_of_le (explicitThreshold_gt _ _ _ _) hn
  have htr := transfer_arith_flag_averaging n d1 N_good N_bad hd1 hNtot rho U M B C_diag havg hbad
  have hlt := transfer_arith_threshold_strict_lt d1 n U (QNat.add (QNat.mul B M) C_diag) T hUT hn
  exact QNat.lt_of_le_of_lt htr hlt

/-- Pure rational-arithmetic monotonicity lemma for the exact 2-term finite-n bound
    including the quadratic `tau_0` overlap term `K_quad / ((n - 2) * (n - 3))`:
    if `U + K / (N0 - 3) + K_quad / ((N0 - 2) * (N0 - 3)) < T`, then the same holds
    for every `n ≥ N0`. -/
theorem transfer_arith_quad_all_n
    (N0 n : Nat) (hN0 : 3 < N0) (hn : N0 ≤ n)
    (U K K_quad T : QNat)
    (hbase : QNat.lt
      (QNat.add (QNat.add U (QNat.divNat K (N0 - 3) (Nat.sub_pos_of_lt hN0)))
                (QNat.divNat K_quad ((N0 - 2) * (N0 - 3))
                  (Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_trans (by decide : 2 < 3) hN0)) (Nat.sub_pos_of_lt hN0))))
      T) :
    QNat.lt
      (QNat.add (QNat.add U (QNat.divNat K (n - 3) (by omega)))
                (QNat.divNat K_quad ((n - 2) * (n - 3))
                  (Nat.mul_pos (by omega) (by omega))))
      T := by
  have h1 : QNat.le (QNat.divNat K (n - 3) (by omega))
                    (QNat.divNat K (N0 - 3) (Nat.sub_pos_of_lt hN0)) :=
    QNat.divNat_antitone K _ _ (by omega)
  have hmul_le : (N0 - 2) * (N0 - 3) ≤ (n - 2) * (n - 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : QNat.le (QNat.divNat K_quad ((n - 2) * (n - 3)) (Nat.mul_pos (by omega) (by omega)))
                    (QNat.divNat K_quad ((N0 - 2) * (N0 - 3)) (Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_trans (by decide : 2 < 3) hN0)) (Nat.sub_pos_of_lt hN0))) :=
    QNat.divNat_antitone K_quad _ _ hmul_le
  have hle : QNat.le
      (QNat.add (QNat.add U (QNat.divNat K (n - 3) (by omega)))
                (QNat.divNat K_quad ((n - 2) * (n - 3)) (Nat.mul_pos (by omega) (by omega))))
      (QNat.add (QNat.add U (QNat.divNat K (N0 - 3) (Nat.sub_pos_of_lt hN0)))
                (QNat.divNat K_quad ((N0 - 2) * (N0 - 3)) (Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_trans (by decide : 2 < 3) hN0)) (Nat.sub_pos_of_lt hN0)))) :=
    QNat.add_le_add (QNat.add_le_add (QNat.le_refl U) h1) h2
  exact QNat.lt_of_le_of_lt hle hbase

/-- Pure rational-arithmetic flag-averaging transfer INCLUDING the exact quadratic
    `tau_0` overlap term `K_quad / ((n - 2) * (n - 3))` directly in `havg`:
    from `rho <= (N_good/(N_good+N_bad))*U + (N_bad/(N_good+N_bad))*M + C_diag/(n - 3) + K_quad/((n - 2)*(n - 3))`
    and `N_bad/(N_good+N_bad) <= B/(n - 3)`, deduces
    `rho <= U + (B*M + C_diag)/(n - 3) + K_quad/((n - 2)*(n - 3))`. -/
theorem transfer_arith_flag_averaging_quad
    (n N_good N_bad : Nat) (hn3 : 3 < n) (hNtot : 0 < N_good + N_bad)
    (rho U M B C_diag K_quad : QNat)
    (havg : QNat.le rho
      (QNat.add
        (QNat.add
          (QNat.add
            (QNat.mul ⟨N_good, N_good + N_bad, hNtot⟩ U)
            (QNat.mul ⟨N_bad, N_good + N_bad, hNtot⟩ M))
          (QNat.divNat C_diag (n - 3) (Nat.sub_pos_of_lt hn3)))
        (QNat.divNat K_quad ((n - 2) * (n - 3)) (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hn3)))))
    (hbad : QNat.le ⟨N_bad, N_good + N_bad, hNtot⟩ (QNat.divNat B (n - 3) (Nat.sub_pos_of_lt hn3))) :
    QNat.le rho
      (QNat.add
        (QNat.add U (QNat.divNat (QNat.add (QNat.mul B M) C_diag) (n - 3) (Nat.sub_pos_of_lt hn3)))
        (QNat.divNat K_quad ((n - 2) * (n - 3)) (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hn3)))) := by
  have hlin := transfer_arith_flag_averaging n 3 N_good N_bad hn3 hNtot
    (QNat.add
      (QNat.add
        (QNat.mul ⟨N_good, N_good + N_bad, hNtot⟩ U)
        (QNat.mul ⟨N_bad, N_good + N_bad, hNtot⟩ M))
      (QNat.divNat C_diag (n - 3) (Nat.sub_pos_of_lt hn3)))
    U M B C_diag (QNat.le_refl _) hbad
  exact QNat.le_trans havg (QNat.add_le_add hlin (QNat.le_refl _))

/-! ## 4. Stated Rational Constants & Arithmetic Instantiations -/

/-- Stated rational benchmark `1/8` (literature lower bound for `C_10` / `Θ_5`, not proved in Lean). -/
def qOneEighth : QNat := ⟨1, 8, by decide⟩

/-- Stated rational benchmark `1/4`. -/
def qOneQuarter : QNat := ⟨1, 4, by decide⟩

/-- Stated rational benchmark `1/3` (literature lower bound for `C_6`, not proved in Lean). -/
def qOneThird : QNat := ⟨1, 3, by decide⟩

/-- Stated rational benchmark `1/2` (proved for `Θ_{3,...,3}` in `Theta3Exact.lean`). -/
def qOneHalf : QNat := ⟨1, 2, by decide⟩

/-- Stated rational upper-bound constant from `cert_theta5_infinite_exact.json`:
    `267052953052023847 / 960000000000000000 ≈ 0.27818015942919151`. -/
def qTheta5Bound : QNat := ⟨267052953052023847, 960000000000000000, by decide⟩

/-- Stated worst-case constant `M_bad` from `cert_theta5_infinite_exact.json`. -/
def qTheta5Mbad : QNat := ⟨1028853895968057387, 10000000000000000, by decide⟩

/-- Stated linear diagonal overlap constant `C_diag` from `cert_theta5_infinite_exact.json`. -/
def qTheta5Cdiag : QNat := ⟨3569316090888502421, 20000000000000000, by decide⟩

/-- Stated quadratic `tau_0` overlap constant `2 * max_diag(Q_t0) / den_Q` for `cert_theta5_infinite_exact.json`. -/
def qTheta5CdiagQuad : QNat := ⟨6005931479186297, 500000000000000, by decide⟩

/-- Stated bad-`Q_4` fraction numerator `416 * (k - 1)` for `Θ_{5,5,...,5}` (`n ≥ 4`). -/
def qTheta5BadNumUncond (k : Nat) : QNat := ⟨416 * (k - 1), 1, by decide⟩

/-- Stated sharper bad-`Q_4` fraction numerator `224 * (k - 1)` for `Θ_{5,5,...,5}` (`n ≥ 2k + 2`). -/
def qTheta5BadNumLarge (k : Nat) : QNat := ⟨224 * (k - 1), 1, by decide⟩

/-- Rational comparison of stated constants: `qTheta5Bound < 1/3`. -/
theorem const_cmp_theta5_lt_one_third : QNat.lt qTheta5Bound qOneThird := by
  unfold QNat.lt qTheta5Bound qOneThird
  decide

/-- Rational comparison of stated constants: `1/8 < qTheta5Bound`. -/
theorem const_cmp_theta5_gt_one_eighth : QNat.lt qOneEighth qTheta5Bound := by
  unfold QNat.lt qOneEighth qTheta5Bound
  decide

/-- Arithmetic threshold for the stated `Θ_{5,5,...,5}` constants. -/
def theta5Threshold (k : Nat) : Nat :=
  explicitThreshold 3 qTheta5Bound
    (QNat.add (QNat.mul (qTheta5BadNumUncond k) qTheta5Mbad) qTheta5Cdiag)
    qOneThird

/-- Pure rational-arithmetic transfer instantiation for the stated `Θ_{5,5,...,5}` constants:
    given any rational `rho` satisfying the assumed averaging (`havg`) and bad-fraction (`hbad`)
    hypotheses with `n ≥ theta5Threshold k`, deduces `rho < 1/3`.
    (Conditional on the external computer-verified local certificate and unformalized averaging lemma.) -/
theorem transfer_arith_theta5_below_one_third
    (k n N_good N_bad : Nat) (hNtot : 0 < N_good + N_bad)
    (rho : QNat)
    (hn : theta5Threshold k ≤ n)
    (havg : QNat.le rho
      (QNat.add
        (QNat.add
          (QNat.mul ⟨N_good, N_good + N_bad, hNtot⟩ qTheta5Bound)
          (QNat.mul ⟨N_bad, N_good + N_bad, hNtot⟩ qTheta5Mbad))
        (QNat.divNat qTheta5Cdiag (n - 3) (sub_pos_of_threshold hn))))
    (hbad : QNat.le ⟨N_bad, N_good + N_bad, hNtot⟩
      (QNat.divNat (qTheta5BadNumUncond k) (n - 3) (sub_pos_of_threshold hn))) :
    QNat.lt rho qOneThird :=
  transfer_arith_all_n_strict_lt 3 n N_good N_bad hNtot rho
    qTheta5Bound qTheta5Mbad (qTheta5BadNumUncond k) qTheta5Cdiag qOneThird
    const_cmp_theta5_lt_one_third hn havg hbad

/-- Stated rational upper-bound constant from `cert_q4_c10_02702_exact_ldl.json`:
    `86462221992268381 / 320000000000000000 ≈ 0.270194443726`. -/
def qC10Q4Bound : QNat := ⟨86462221992268381, 320000000000000000, by decide⟩

/-- Stated worst-case constant `M_bad` from `cert_q4_c10_02702_exact_ldl.json`
    (computed over ALL 4,096 `Q_3` masks, including non-`C_6^-`-free facets). -/
def qC10Q4Mbad : QNat := ⟨8080442299091772483, 40000000000000000, by decide⟩

/-- Stated linear diagonal overlap constant `C_diag` from `cert_q4_c10_02702_exact_ldl.json`. -/
def qC10Q4Cdiag : QNat := ⟨13874669756273700341, 40000000000000000, by decide⟩

/-- Stated quadratic `tau_0` overlap constant `2 * max_diag(Q_t0) / den_Q` for `cert_q4_c10_02702_exact_ldl.json`. -/
def qC10Q4CdiagQuad : QNat := ⟨10961912008084293, 500000000000000, by decide⟩

/-- Stated bad-`Q_4` fraction numerator `224` (`192/(n-1) + 32/(n-3) ≤ 224/(n-3)` for `n ≥ 5`). -/
def qC10BadNum : QNat := ⟨224, 1, by decide⟩

/-- Stated rational benchmark `27/100 = 0.27`. -/
def qTwentySevenHundredths : QNat := ⟨27, 100, by decide⟩

/-- Stated rational upper-bound constant from `cert_c10_umbrella_exact_i128.json`:
    `1294894070950217563567553 / 4800000000000000000000000 ≈ 0.269769598115`. -/
def qC10UmbrellaBound : QNat :=
  ⟨1294894070950217563567553, 4800000000000000000000000, by decide⟩

/-- Arithmetic threshold for the stated `C_10` (`Q_4`) constants. -/
def c10Q4Threshold : Nat :=
  explicitThreshold 3 qC10Q4Bound
    (QNat.add (QNat.mul qC10BadNum qC10Q4Mbad) qC10Q4Cdiag)
    qOneThird

theorem c10Q4Threshold_eq : c10Q4Threshold = 722179 := by
  decide

theorem theta5Threshold_k2_eq : theta5Threshold 2 = 779266 := by
  decide

/-- Rational comparison of stated constants: `qC10Q4Bound < 1/3`. -/
theorem const_cmp_c10_q4_lt_one_third : QNat.lt qC10Q4Bound qOneThird := by
  unfold QNat.lt qC10Q4Bound qOneThird
  decide

/-- Rational comparison of stated constants: `qC10UmbrellaBound < 27/100`. -/
theorem const_cmp_c10_umbrella_lt_27_hundredths : QNat.lt qC10UmbrellaBound qTwentySevenHundredths := by
  unfold QNat.lt qC10UmbrellaBound qTwentySevenHundredths
  decide

/-- Rational comparison of stated constants: `qC10UmbrellaBound < qC10Q4Bound`. -/
theorem const_cmp_c10_umbrella_lt_q4_bound : QNat.lt qC10UmbrellaBound qC10Q4Bound := by
  unfold QNat.lt qC10UmbrellaBound qC10Q4Bound
  decide

/-- Rational comparison of stated constants: `qC10UmbrellaBound < 1/3`. -/
theorem const_cmp_c10_umbrella_lt_one_third : QNat.lt qC10UmbrellaBound qOneThird := by
  unfold QNat.lt qC10UmbrellaBound qOneThird
  decide

/-- Pure rational-arithmetic transfer instantiation for the stated `C_10` (`Q_4`) constants:
    given any rational `rho` satisfying the assumed averaging (`havg`) and bad-fraction (`hbad`)
    hypotheses with `n ≥ 722,179`, deduces `rho < 1/3`.
    (Conditional on the external computer-verified local certificate and unformalized averaging lemma.) -/
theorem transfer_arith_c10_below_one_third
    (n N_good N_bad : Nat) (hNtot : 0 < N_good + N_bad)
    (rho : QNat)
    (hn : 722179 ≤ n)
    (havg : QNat.le rho
      (QNat.add
        (QNat.add
          (QNat.mul ⟨N_good, N_good + N_bad, hNtot⟩ qC10Q4Bound)
          (QNat.mul ⟨N_bad, N_good + N_bad, hNtot⟩ qC10Q4Mbad))
        (QNat.divNat qC10Q4Cdiag (n - 3) (by omega))))
    (hbad : QNat.le ⟨N_bad, N_good + N_bad, hNtot⟩
      (QNat.divNat qC10BadNum (n - 3) (by omega))) :
    QNat.lt rho qOneThird := by
  have hn' : c10Q4Threshold ≤ n := by rw [c10Q4Threshold_eq]; exact hn
  exact transfer_arith_all_n_strict_lt 3 n N_good N_bad hNtot rho
    qC10Q4Bound qC10Q4Mbad qC10BadNum qC10Q4Cdiag qOneThird
    const_cmp_c10_q4_lt_one_third hn' havg hbad

/-- Pure rational-arithmetic verification including the exact quadratic `tau_0` overlap term
    `2 / ((n - 2)(n - 3))` from `p/(1 - p) = (4n - 6)/((n - 2)(n - 3))`:
    for every `n ≥ 722,179`, `qC10Q4Bound + K/(n - 3) + qC10Q4CdiagQuad/((n - 2)(n - 3)) < 1/3`. -/
theorem transfer_arith_c10_quad_below_one_third (n : Nat) (hn : 722179 ≤ n) :
    QNat.lt
      (QNat.add
        (QNat.add qC10Q4Bound
          (QNat.divNat (QNat.add (QNat.mul qC10BadNum qC10Q4Mbad) qC10Q4Cdiag) (n - 3) (by omega)))
        (QNat.divNat qC10Q4CdiagQuad ((n - 2) * (n - 3)) (Nat.mul_pos (by omega) (by omega))))
      qOneThird :=
  transfer_arith_quad_all_n 722179 n (by decide) hn
    qC10Q4Bound (QNat.add (QNat.mul qC10BadNum qC10Q4Mbad) qC10Q4Cdiag) qC10Q4CdiagQuad qOneThird
    (by clear n hn; unfold QNat.lt QNat.add QNat.mul QNat.divNat qC10Q4Bound qC10BadNum qC10Q4Mbad qC10Q4Cdiag qC10Q4CdiagQuad qOneThird; decide)

/-- Pure rational-arithmetic verification including the exact quadratic `tau_0` overlap term
    `2 / ((n - 2)(n - 3))` for `Θ_{5,5}` (`k = 2`):
    for every `n ≥ 779,266`, `qTheta5Bound + K(2)/(n - 3) + qTheta5CdiagQuad/((n - 2)(n - 3)) < 1/3`. -/
theorem transfer_arith_theta5_k2_quad_below_one_third (n : Nat) (hn : 779266 ≤ n) :
    QNat.lt
      (QNat.add
        (QNat.add qTheta5Bound
          (QNat.divNat (QNat.add (QNat.mul (qTheta5BadNumUncond 2) qTheta5Mbad) qTheta5Cdiag) (n - 3) (by omega)))
        (QNat.divNat qTheta5CdiagQuad ((n - 2) * (n - 3)) (Nat.mul_pos (by omega) (by omega))))
      qOneThird :=
  transfer_arith_quad_all_n 779266 n (by decide) hn
    qTheta5Bound (QNat.add (QNat.mul (qTheta5BadNumUncond 2) qTheta5Mbad) qTheta5Cdiag) qTheta5CdiagQuad qOneThird
    (by clear n hn; unfold QNat.lt QNat.add QNat.mul QNat.divNat qTheta5Bound qTheta5BadNumUncond qTheta5Mbad qTheta5Cdiag qTheta5CdiagQuad qOneThird; decide)

/-- Complete conditional rational-arithmetic transfer for `C_10` (`Q_4`) WITH the exact
    D4 quadratic `tau_0` overlap term `qC10Q4CdiagQuad / ((n - 2) * (n - 3))` in `havg`:
    for all `n ≥ 722,179`, `havg` + `hbad` imply `rho < 1/3`. -/
theorem transfer_arith_c10_quad_transfer
    (n N_good N_bad : Nat) (hNtot : 0 < N_good + N_bad)
    (rho : QNat)
    (hn : 722179 ≤ n)
    (havg : QNat.le rho
      (QNat.add
        (QNat.add
          (QNat.add
            (QNat.mul ⟨N_good, N_good + N_bad, hNtot⟩ qC10Q4Bound)
            (QNat.mul ⟨N_bad, N_good + N_bad, hNtot⟩ qC10Q4Mbad))
          (QNat.divNat qC10Q4Cdiag (n - 3) (by omega)))
        (QNat.divNat qC10Q4CdiagQuad ((n - 2) * (n - 3)) (Nat.mul_pos (by omega) (by omega)))))
    (hbad : QNat.le ⟨N_bad, N_good + N_bad, hNtot⟩ (QNat.divNat qC10BadNum (n - 3) (by omega))) :
    QNat.lt rho qOneThird := by
  have htr := transfer_arith_flag_averaging_quad n N_good N_bad (by omega) hNtot rho
    qC10Q4Bound qC10Q4Mbad qC10BadNum qC10Q4Cdiag qC10Q4CdiagQuad havg hbad
  exact QNat.lt_of_le_of_lt htr (transfer_arith_c10_quad_below_one_third n hn)

/-- Complete conditional rational-arithmetic transfer for `Θ_{5,5}` (`k = 2`) WITH the exact
    D4 quadratic `tau_0` overlap term `qTheta5CdiagQuad / ((n - 2) * (n - 3))` in `havg`:
    for all `n ≥ 779,266`, `havg` + `hbad` imply `rho < 1/3`. -/
theorem transfer_arith_theta5_k2_quad_transfer
    (n N_good N_bad : Nat) (hNtot : 0 < N_good + N_bad)
    (rho : QNat)
    (hn : 779266 ≤ n)
    (havg : QNat.le rho
      (QNat.add
        (QNat.add
          (QNat.add
            (QNat.mul ⟨N_good, N_good + N_bad, hNtot⟩ qTheta5Bound)
            (QNat.mul ⟨N_bad, N_good + N_bad, hNtot⟩ qTheta5Mbad))
          (QNat.divNat qTheta5Cdiag (n - 3) (by omega)))
        (QNat.divNat qTheta5CdiagQuad ((n - 2) * (n - 3)) (Nat.mul_pos (by omega) (by omega)))))
    (hbad : QNat.le ⟨N_bad, N_good + N_bad, hNtot⟩ (QNat.divNat (qTheta5BadNumUncond 2) (n - 3) (by omega))) :
    QNat.lt rho qOneThird := by
  have htr := transfer_arith_flag_averaging_quad n N_good N_bad (by omega) hNtot rho
    qTheta5Bound qTheta5Mbad (qTheta5BadNumUncond 2) qTheta5Cdiag qTheta5CdiagQuad havg hbad
  exact QNat.lt_of_le_of_lt htr (transfer_arith_theta5_k2_quad_below_one_third n hn)

/-- Rational comparison of stated constants:
    `1/8 < qC10UmbrellaBound < 27/100 < qC10Q4Bound < qTheta5Bound < 1/3 < 1/2`.
    (Compares the stated numerical constants only; does not prove graph-level bounds.) -/
theorem const_cmp_stated_hierarchy :
    QNat.lt qOneEighth qC10UmbrellaBound ∧
    QNat.lt qC10UmbrellaBound qTwentySevenHundredths ∧
    QNat.lt qTwentySevenHundredths qC10Q4Bound ∧
    QNat.lt qC10Q4Bound qTheta5Bound ∧
    QNat.lt qTheta5Bound qOneThird ∧
    QNat.lt qOneThird qOneHalf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold QNat.lt qOneEighth qC10UmbrellaBound; decide
  · exact const_cmp_c10_umbrella_lt_27_hundredths
  · unfold QNat.lt qTwentySevenHundredths qC10Q4Bound; decide
  · unfold QNat.lt qC10Q4Bound qTheta5Bound; decide
  · exact const_cmp_theta5_lt_one_third
  · unfold QNat.lt qOneThird qOneHalf; decide

end ThetaC10
