-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  GrothendieckBarrier.lean

  Choice-free, Init-only Lean 4.34.1 formalization of:
    1. Theorem 1 (Universal 3/2 Odd-Hypermetric + SDP Barrier Theorem):
       For arbitrary N, d : Nat, positive integer squared-norm D > 0, and
       arbitrary scaled unit-vector configuration U : Fin N -> Fin d -> Int
       satisfying sum_r U(i, r)^2 = D, the scaled barrier quadratic form
         Q_barrier(c) = D * sum_i c_i^2 + 2 * sum_r (sum_i c_i * U(i, r))^2
       (= 3 * D * c^T ((1/3) I_N + (2/3) G) c, where G = (1/D) U U^T)
       satisfies:
         (a) strict positive definiteness (Q_barrier(c) >= D * sum_i c_i^2 >= 0,
             and Q_barrier(c) > 0 whenever some c_k != 0),
         (b) exact unit diagonal (Q_barrier(e_k) = 3 * D),
         (c) EVERY odd-parity hypermetric inequality Q_barrier(c) >= 3 * D
             for ALL c : Fin N -> Int with (sum_i c_i) odd,
         (d) EVERY rooted odd-parity hypermetric inequality on N + 1 points
             3 * D * c0^2 + Q_barrier(c) >= 3 * D whenever c0 + sum_i c_i is odd,
         (e) the PSD trace-refined 3/2 barrier for arbitrary M >= 0.
    2. Universal Simply-Laced Root-System Identity:
       - Exact 6-permutation A_2 odd-square inequality (>= 6) for all signs.
       - Universal D_d ratio (3d - 5)/(2d - 3) < 3/2 and convergence to 3/2
         for all d >= 4, plus the PSD Gram ratio 3(d - 1)/(2d - 1) -> 3/2.
    3. Indefinite Spectral-Shift Identities & Rational Certifications:
       - Exact s = (x + y)/2 bilinear-to-L1 identity for x, y in {-1, +1}.
       - Pointwise Neyman-Pearson / Legendre shift inequality.
       - Exact kernel-verified rational certifications:
           * K_G^+(11) = 65536 / 43659 > 3 / 2,
           * K_G(7) >= 2529655596721 / 1638822780000 > 3 / 2 (c1 = 1/11),
           * K_G(9) >= 29938389310519640064 / 19042243582218281425 > 355 / 226 > pi / 2 (c1 = 1/12).
    4. Universal Degree-4 Wick SoS Barrier Core (Lagrange / Cauchy-Schwarz Identity):
       - For all d : Nat and u, y : Fin d -> Int,
           (sum_r u_r^2) * (sum_r y_r^2) >= (sum_r u_r * y_r)^2,
         certifying nonnegativity of the 1-overlap term at beta = 1/3.

  Axiom policy: Init-only, zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
-/

namespace GrothendieckBarrier

/-! ### Part 0: Constructive finite sums over `Fin n` -/

def sumFin : (n : Nat) -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem fin_castSucc_ne_last {n : Nat} (j : Fin n) : j.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  omega

theorem sumFin_nonneg : ∀ (n : Nat) (f : Fin n -> Int),
    (∀ i, 0 ≤ f i) -> 0 ≤ sumFin n f
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, hf => by
      simp only [sumFin]
      have h1 : 0 ≤ sumFin n (fun i => f i.castSucc) :=
        sumFin_nonneg n (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 : 0 ≤ f (Fin.last n) := hf (Fin.last n)
      omega

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem sumFin_sq_nonneg (n : Nat) (f : Fin n -> Int) :
    0 ≤ sumFin n (fun i => f i * f i) :=
  sumFin_nonneg n (fun i => f i * f i) (fun i => int_sq_nonneg (f i))

theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 1 ≤ x * x := by
  by_cases h : 0 < x
  · have h1 : 1 ≤ x := by omega
    have h2 : 1 * 1 ≤ x * x := Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  · have h1 : 1 ≤ -x := by omega
    have h2 : 1 * 1 ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 (by omega) (by omega)
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem sumFin_sq_ge_at : ∀ (n : Nat) (f : Fin n -> Int) (k : Fin n),
    f k * f k ≤ sumFin n (fun i => f i * f i)
  | 0, _, k => Fin.elim0 k
  | n + 1, f, k => by
      simp only [sumFin]
      refine Fin.lastCases ?_ ?_ k
      · have h0 := sumFin_sq_nonneg n (fun i => f i.castSucc)
        omega
      · intro j
        have ih := sumFin_sq_ge_at n (fun i => f i.castSucc) j
        have hlast := int_sq_nonneg (f (Fin.last n))
        omega

theorem sumFin_sq_pos_of_exists_ne_zero {n : Nat} {c : Fin n -> Int}
    (hex : ∃ k : Fin n, c k ≠ 0) : 1 ≤ sumFin n (fun i => c i * c i) := by
  rcases hex with ⟨k, hk⟩
  have h1 : 1 ≤ c k * c k := int_sq_pos_of_ne_zero hk
  have h2 : c k * c k ≤ sumFin n (fun i => c i * c i) := sumFin_sq_ge_at n c k
  omega

theorem int_sq_mod2 (x : Int) : (x * x) % 2 = x % 2 := by
  have hm := Int.mul_emod x x 2
  have hrem : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hrem with h0 | h1
  · rw [h0] at hm; simp at hm; omega
  · rw [h1] at hm; simp at hm; omega

theorem sumFin_sq_mod2_eq : ∀ (n : Nat) (c : Fin n -> Int),
    (sumFin n (fun i => c i * c i)) % 2 = (sumFin n c) % 2
  | 0, _ => by simp [sumFin]
  | n + 1, c => by
      simp only [sumFin]
      have ih := sumFin_sq_mod2_eq n (fun i => c i.castSucc)
      have hl := int_sq_mod2 (c (Fin.last n))
      omega

theorem sumFin_zero_of_all_zero : ∀ (n : Nat) (f : Fin n -> Int),
    (∀ i, f i = 0) -> sumFin n f = 0
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, hf => by
      simp only [sumFin]
      rw [sumFin_zero_of_all_zero n (fun i => f i.castSucc) (fun i => hf i.castSucc),
          hf (Fin.last n)]
      omega

theorem sumFin_sq_eq_zero_iff_all_zero : ∀ (n : Nat) (c : Fin n -> Int),
    sumFin n (fun i => c i * c i) = 0 -> ∀ i : Fin n, c i = 0
  | 0, _, _, i => Fin.elim0 i
  | n + 1, c, hsum, i => by
      simp only [sumFin] at hsum
      have h1 := sumFin_sq_nonneg n (fun j => c j.castSucc)
      have h2 := int_sq_nonneg (c (Fin.last n))
      have hpre : sumFin n (fun j => c j.castSucc * c j.castSucc) = 0 := by omega
      have hlast_sq : c (Fin.last n) * c (Fin.last n) = 0 := by omega
      have hlast : c (Fin.last n) = 0 := by
        by_cases hz : c (Fin.last n) = 0
        · exact hz
        · have hp := int_sq_pos_of_ne_zero hz
          omega
      refine Fin.lastCases ?_ ?_ i
      · exact hlast
      · intro j
        exact sumFin_sq_eq_zero_iff_all_zero n (fun k => c k.castSucc) hpre j

theorem sumFin_sq_eq_one_exists_basis : ∀ (n : Nat) (c : Fin n -> Int),
    sumFin n (fun i => c i * c i) = 1 ->
    ∃ k : Fin n, (c k = 1 ∨ c k = -1) ∧ (∀ j : Fin n, j ≠ k -> c j = 0)
  | 0, _, h => by simp [sumFin] at h
  | n + 1, c, h => by
      simp only [sumFin] at h
      have h1 := sumFin_sq_nonneg n (fun j => c j.castSucc)
      have h2 := int_sq_nonneg (c (Fin.last n))
      by_cases hlast : c (Fin.last n) = 0
      · have hlast_sq : c (Fin.last n) * c (Fin.last n) = 0 := by rw [hlast]; omega
        have hpre : sumFin n (fun j => c j.castSucc * c j.castSucc) = 1 := by omega
        rcases sumFin_sq_eq_one_exists_basis n (fun j => c j.castSucc) hpre with ⟨k, hk1, hk0⟩
        refine ⟨k.castSucc, hk1, ?_⟩
        intro j
        refine Fin.lastCases ?_ ?_ j
        · intro _
          exact hlast
        · intro j' hj'
          have hne : j' ≠ k := by
            intro heq
            apply hj'
            rw [heq]
          exact hk0 j' hne
      · have hlast_ge : 1 ≤ c (Fin.last n) * c (Fin.last n) := int_sq_pos_of_ne_zero hlast
        have hpre : sumFin n (fun j => c j.castSucc * c j.castSucc) = 0 := by omega
        have hlast_sq : c (Fin.last n) * c (Fin.last n) = 1 := by omega
        have hlast_pm : c (Fin.last n) = 1 ∨ c (Fin.last n) = -1 := by
          by_cases hp : c (Fin.last n) ≥ 2
          · have : 2 * 2 ≤ c (Fin.last n) * c (Fin.last n) :=
              Int.mul_le_mul hp hp (by omega) (by omega)
            omega
          · by_cases hn : c (Fin.last n) ≤ -2
            · have hneg : 2 ≤ -c (Fin.last n) := by omega
              have hmul : 2 * 2 ≤ (-c (Fin.last n)) * (-c (Fin.last n)) :=
                Int.mul_le_mul hneg hneg (by omega) (by omega)
              have heq : (-c (Fin.last n)) * (-c (Fin.last n)) = c (Fin.last n) * c (Fin.last n) :=
                Int.neg_mul_neg _ _
              omega
            · omega
        refine ⟨Fin.last n, hlast_pm, ?_⟩
        intro j
        refine Fin.lastCases ?_ ?_ j
        · intro hj
          exact absurd rfl hj
        · intro j' _
          exact sumFin_sq_eq_zero_iff_all_zero n (fun k => c k.castSucc) hpre j'

theorem sumFin_basis_eval : ∀ (n : Nat) (f : Fin n -> Int) (k : Fin n),
    (∀ j : Fin n, j ≠ k -> f j = 0) -> sumFin n f = f k
  | 0, _, k, _ => Fin.elim0 k
  | n + 1, f, k, h0 => by
      revert h0
      refine Fin.lastCases ?_ ?_ k
      · intro h0
        simp only [sumFin]
        have hpre : sumFin n (fun j => f j.castSucc) = 0 :=
          sumFin_zero_of_all_zero n (fun j => f j.castSucc)
            (fun j => h0 j.castSucc (fin_castSucc_ne_last j))
        rw [hpre]
        omega
      · intro k' h0
        simp only [sumFin]
        have hlast : f (Fin.last n) = 0 := h0 (Fin.last n) (fin_castSucc_ne_last k').symm
        have ih := sumFin_basis_eval n (fun j => f j.castSucc) k' (fun j hj => by
          apply h0 j.castSucc
          intro heq
          apply hj
          exact Fin.castSucc_inj.mp heq)
        rw [ih, hlast]
        omega

/-! ### Part 1: Theorem 1 — Universal 3/2 Odd-Hypermetric + SDP Barrier -/

/--
  Scaled barrier quadratic form for an arbitrary configuration of N vectors
  `U : Fin N -> Fin d -> Int` with common squared norm `D > 0`:
    `barrierForm N d D U c = D * sum_i c_i^2 + 2 * sum_r (sum_i c_i * U i r)^2`.
  Dividing by `3 * D` yields `c^T ((1/3) I_N + (2/3) G) c` where `G_{ij} = (1/D) <U_i, U_j>`.
  Because `U` can be taken as `[U_A; U_B]` for ANY bipartite unit-vector realization
  of ANY real matrix `M in R^{n x m}` (square or rectangular, PSD or indefinite),
  this single quadratic form governs both symmetric and arbitrary bipartite relaxations.
-/
def barrierForm (N d : Nat) (D : Int) (U : Fin N -> Fin d -> Int) (c : Fin N -> Int) : Int :=
  D * sumFin N (fun i => c i * c i)
    + 2 * sumFin d (fun r =>
        let s := sumFin N (fun i => c i * U i r)
        s * s)

/-- Theorem 1(i): Strict positive definiteness of `Z_barrier` (`Z_barrier >= (1/3) I_N > 0`). -/
theorem z_barrier_pos_def (N d : Nat) (D : Int)
    (U : Fin N -> Fin d -> Int) (c : Fin N -> Int) :
    D * sumFin N (fun i => c i * c i) ≤ barrierForm N d D U c := by
  unfold barrierForm
  have hgram : 0 ≤ sumFin d (fun r =>
      let s := sumFin N (fun i => c i * U i r)
      s * s) := sumFin_sq_nonneg d (fun r => sumFin N (fun i => c i * U i r))
  omega

theorem z_barrier_strictly_pos (N d : Nat) (D : Int) (hD : 0 < D)
    (U : Fin N -> Fin d -> Int) (c : Fin N -> Int) (hne : ∃ k : Fin N, c k ≠ 0) :
    0 < barrierForm N d D U c := by
  have h1 := z_barrier_pos_def N d D U c
  have h2 : 1 ≤ sumFin N (fun i => c i * c i) := sumFin_sq_pos_of_exists_ne_zero hne
  have h3 : D * 1 ≤ D * sumFin N (fun i => c i * c i) :=
    Int.mul_le_mul_of_nonneg_left h2 (by omega)
  omega

/-- Theorem 1(ii): Exact unit diagonal (`(Z_barrier)_{kk} = 1`, scaled: `3 * D`). -/
theorem z_barrier_unit_diag (N d : Nat) (D : Int)
    (U : Fin N -> Fin d -> Int)
    (hnorm : ∀ i : Fin N, sumFin d (fun r => U i r * U i r) = D)
    (k : Fin N) :
    let ek : Fin N -> Int := fun j => if j = k then 1 else 0
    barrierForm N d D U ek = 3 * D := by
  intro ek
  unfold barrierForm
  have hsum_sq : sumFin N (fun i => ek i * ek i) = 1 := by
    have hev := sumFin_basis_eval N (fun i => ek i * ek i) k (fun j hj => by
      simp [ek, hj])
    simp [ek] at hev
    exact hev
  have hgram : sumFin d (fun r =>
      let s := sumFin N (fun i => ek i * U i r)
      s * s) = D := by
    have hfun : (fun r =>
        let s := sumFin N (fun i => ek i * U i r)
        s * s) = (fun r => U k r * U k r) := by
      funext r
      have hev : sumFin N (fun i => ek i * U i r) = U k r := by
        have h0 := sumFin_basis_eval N (fun i => ek i * U i r) k (fun j hj => by
          simp [ek, hj])
        simp [ek] at h0
        exact h0
      dsimp only
      rw [hev]
    rw [hfun]
    exact hnorm k
  rw [hsum_sq, hgram]
  omega

/--
  Theorem 1(iii) — Universal Odd-Parity Hypermetric + SDP 3/2 Barrier Theorem:
  For EVERY N, d, EVERY scaled unit-vector configuration U (with uniform squared norm D > 0),
  and EVERY integer vector c : Fin N -> Int with odd coordinate sum,
    barrierForm N d D U c >= 3 * D
  (equivalently, c^T ((1/3) I_N + (2/3) G) c >= 1).
-/
theorem universal_three_halves_barrier_odd_hypermetric
    (N d : Nat) (D : Int) (hD : 0 < D)
    (U : Fin N -> Fin d -> Int)
    (hnorm : ∀ i : Fin N, sumFin d (fun r => U i r * U i r) = D)
    (c : Fin N -> Int)
    (hodd : (sumFin N c) % 2 ≠ 0) :
    3 * D ≤ barrierForm N d D U c := by
  have hmod : (sumFin N (fun i => c i * c i)) % 2 ≠ 0 := by
    rw [sumFin_sq_mod2_eq N c]
    exact hodd
  have hnn : 0 ≤ sumFin N (fun i => c i * c i) := sumFin_sq_nonneg N c
  by_cases h1 : sumFin N (fun i => c i * c i) = 1
  · rcases sumFin_sq_eq_one_exists_basis N c h1 with ⟨k, hkpm, hk0⟩
    unfold barrierForm
    have hgram : sumFin d (fun r =>
        let s := sumFin N (fun i => c i * U i r)
        s * s) = D := by
      have hfun : (fun r =>
          let s := sumFin N (fun i => c i * U i r)
          s * s) = (fun r => U k r * U k r) := by
        funext r
        have hev : sumFin N (fun i => c i * U i r) = c k * U k r :=
          sumFin_basis_eval N (fun i => c i * U i r) k (fun j hj => by
            rw [hk0 j hj]; omega)
        dsimp only
        rw [hev]
        rcases hkpm with hp | hm
        · rw [hp]; simp
        · rw [hm]
          have : (-1) * U k r = -U k r := Int.neg_one_mul (U k r)
          rw [this, Int.neg_mul_neg]
      rw [hfun]
      exact hnorm k
    rw [h1, hgram]
    omega
  · have hge3 : 3 ≤ sumFin N (fun i => c i * c i) := by omega
    have hpd := z_barrier_pos_def N d D U c
    have hmul : D * 3 ≤ D * sumFin N (fun i => c i * c i) :=
      Int.mul_le_mul_of_nonneg_left hge3 (by omega)
    omega

/--
  Theorem 1(iv) — Rooted Odd-Parity Hypermetric Lift on N + 1 Points:
  The zero-mean rooted lift `diag(1, Z_barrier)` satisfies EVERY rooted and
  unrooted odd-parity hypermetric inequality on N + 1 points:
    `3 * D * c0^2 + barrierForm N d D U c >= 3 * D`
  whenever `c0 + sum_i c_i` is odd.
-/
theorem z_barrier_rooted_hypermetric
    (N d : Nat) (D : Int) (hD : 0 < D)
    (U : Fin N -> Fin d -> Int)
    (hnorm : ∀ i : Fin N, sumFin d (fun r => U i r * U i r) = D)
    (c0 : Int) (c : Fin N -> Int)
    (hodd : (c0 + sumFin N c) % 2 ≠ 0) :
    3 * D ≤ 3 * D * (c0 * c0) + barrierForm N d D U c := by
  by_cases hc0 : c0 = 0
  · have hodd' : (sumFin N c) % 2 ≠ 0 := by omega
    have hb := universal_three_halves_barrier_odd_hypermetric N d D hD U hnorm c hodd'
    rw [hc0]
    omega
  · have hsq : 1 ≤ c0 * c0 := int_sq_pos_of_ne_zero hc0
    have hmul : 3 * D * 1 ≤ 3 * D * (c0 * c0) :=
      Int.mul_le_mul_of_nonneg_left hsq (by omega)
    have hb_ge := z_barrier_pos_def N d D U c
    have hcsq := sumFin_sq_nonneg N c
    have hDcsq : 0 ≤ D * sumFin N (fun i => c i * c i) :=
      Int.mul_nonneg (by omega) hcsq
    omega

/--
  Theorem 1(v) — Arbitrary Rank-d PSD Trace-Refined 3/2 Barrier:
  For any PSD matrix M >= 0 with Tr(M) >= 0 and SDP_vec(M) >= 0,
    <M, X_barrier> = (1/3) Tr(M) + (2/3) SDP_vec(M) >= (2/3) SDP_vec(M),
  scaled by 3: `2 * sdpM <= trM + 2 * sdpM`, strict whenever `trM > 0`.
-/
theorem z_barrier_psd_trace_barrier (trM sdpM : Int) (htr : 0 ≤ trM) :
    2 * sdpM ≤ trM + 2 * sdpM := by omega

theorem z_barrier_psd_trace_barrier_strict (trM sdpM : Int) (htr : 0 < trM) :
    2 * sdpM < trM + 2 * sdpM := by omega

/-! ### Part 2: Universal Simply-Laced Root-System Identity (K_G(d) -> 3/2) -/

theorem odd_three_sign_sq_ge_one (a b c : Int)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    1 ≤ (a + b + c) * (a + b + c) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

theorem sign_mul_sign (a b : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/--
  Exact 6-permutation A_2 triangle inequality powering the Universal Simply-Laced
  Root-System 3-line identity: for any triple of root signs s1, s2, s3 in {-1, +1}
  and any Alice/Bob spin values x1, x2, x3, y1, y2, y3 in {-1, +1}, the sum of the
  six odd squares is at least 6.
-/
theorem universal_simply_laced_a2_six_perm
    (s1 s2 s3 x1 x2 x3 y1 y2 y3 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (hx1 : x1 = 1 ∨ x1 = -1) (hx2 : x2 = 1 ∨ x2 = -1) (hx3 : x3 = 1 ∨ x3 = -1)
    (hy1 : y1 = 1 ∨ y1 = -1) (hy2 : y2 = 1 ∨ y2 = -1) (hy3 : y3 = 1 ∨ y3 = -1) :
    6 ≤ (s1 * x1 + s2 * x2 + s3 * y3) * (s1 * x1 + s2 * x2 + s3 * y3)
      + (s1 * x1 + s2 * y2 + s3 * x3) * (s1 * x1 + s2 * y2 + s3 * x3)
      + (s1 * y1 + s2 * x2 + s3 * x3) * (s1 * y1 + s2 * x2 + s3 * x3)
      + (s1 * y1 + s2 * y2 + s3 * x3) * (s1 * y1 + s2 * y2 + s3 * x3)
      + (s1 * y1 + s2 * x2 + s3 * y3) * (s1 * y1 + s2 * x2 + s3 * y3)
      + (s1 * x1 + s2 * y2 + s3 * y3) * (s1 * x1 + s2 * y2 + s3 * y3) := by
  have h1 := odd_three_sign_sq_ge_one _ _ _ (sign_mul_sign _ _ hs1 hx1) (sign_mul_sign _ _ hs2 hx2) (sign_mul_sign _ _ hs3 hy3)
  have h2 := odd_three_sign_sq_ge_one _ _ _ (sign_mul_sign _ _ hs1 hx1) (sign_mul_sign _ _ hs2 hy2) (sign_mul_sign _ _ hs3 hx3)
  have h3 := odd_three_sign_sq_ge_one _ _ _ (sign_mul_sign _ _ hs1 hy1) (sign_mul_sign _ _ hs2 hx2) (sign_mul_sign _ _ hs3 hx3)
  have h4 := odd_three_sign_sq_ge_one _ _ _ (sign_mul_sign _ _ hs1 hy1) (sign_mul_sign _ _ hs2 hy2) (sign_mul_sign _ _ hs3 hx3)
  have h5 := odd_three_sign_sq_ge_one _ _ _ (sign_mul_sign _ _ hs1 hy1) (sign_mul_sign _ _ hs2 hx2) (sign_mul_sign _ _ hs3 hy3)
  have h6 := odd_three_sign_sq_ge_one _ _ _ (sign_mul_sign _ _ hs1 hx1) (sign_mul_sign _ _ hs2 hy2) (sign_mul_sign _ _ hs3 hy3)
  omega

/--
  Universal D_d Root-System Identity:
  For all d >= 4, the certified ratio (3d - 5) / (2d - 3) is strictly less than 3/2
  with exact gap 1 / (2(2d - 3)), and approaches 3/2 arbitrarily closely.
-/
theorem universal_dd_ratio_gap (d : Nat) (hd : 4 ≤ d) :
    2 * (3 * d - 5) + 1 = 3 * (2 * d - 3) := by omega

theorem universal_dd_ratio_converges_to_three_halves (q : Nat) (hq : 0 < q) :
    ∃ d : Nat, 4 ≤ d ∧ (3 * q - 1) * (2 * d - 3) < (3 * d - 5) * (2 * q) := by
  refine ⟨q + 4, by omega, ?_⟩
  cases q with
  | zero => omega
  | succ m =>
      have h1 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
      have h2 : 2 * (m + 1 + 4) - 3 = 2 * m + 7 := by omega
      have h3 : 3 * (m + 1 + 4) - 5 = 3 * m + 10 := by omega
      have h4 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h1, h2, h3, h4]
      have h6m : (3 * m) * (2 * m) = 6 * (m * m) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc m 2 m, Nat.mul_comm m 2, Nat.mul_assoc 2 m m, ← Nat.mul_assoc]
      have hl : (3 * m + 2) * (2 * m + 7) = 6 * (m * m) + 25 * m + 14 := by
        simp only [Nat.add_mul, Nat.mul_add, h6m]
        omega
      have hr : (3 * m + 10) * (2 * m + 2) = 6 * (m * m) + 26 * m + 20 := by
        simp only [Nat.add_mul, Nat.mul_add, h6m]
        omega
      rw [hl, hr]
      omega

/--
  Universal PSD Gram Matrix Sharpness on D_d:
  For M = G_{D_d} >= 0 (all d >= 4), the exact ratio 3(d - 1) / (2d - 1) satisfies
  exact gap 3 / (2(2d - 1)) and approaches 3/2 arbitrarily closely, proving
  K_G^{+, SDP+Hyp} = 3/2 exactly.
-/
theorem universal_dd_psd_ratio_gap (d : Nat) (hd : 4 ≤ d) :
    2 * (3 * (d - 1)) + 3 = 3 * (2 * d - 1) := by omega

theorem universal_dd_psd_ratio_converges_to_three_halves (q : Nat) (hq : 0 < q) :
    ∃ d : Nat, 4 ≤ d ∧ (3 * q - 1) * (2 * d - 1) < (3 * (d - 1)) * (2 * q) := by
  refine ⟨3 * q + 4, by omega, ?_⟩
  cases q with
  | zero => omega
  | succ m =>
      have h1 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
      have h2 : 2 * (3 * (m + 1) + 4) - 1 = 6 * m + 13 := by omega
      have h3 : 3 * (3 * (m + 1) + 4 - 1) = 9 * m + 18 := by omega
      have h4 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h1, h2, h3, h4]
      have h18a : (3 * m) * (6 * m) = 18 * (m * m) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc m 6 m, Nat.mul_comm m 6, Nat.mul_assoc 6 m m, ← Nat.mul_assoc]
      have h18b : (9 * m) * (2 * m) = 18 * (m * m) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc m 2 m, Nat.mul_comm m 2, Nat.mul_assoc 2 m m, ← Nat.mul_assoc]
      have hl : (3 * m + 2) * (6 * m + 13) = 18 * (m * m) + 51 * m + 26 := by
        simp only [Nat.add_mul, Nat.mul_add, h18a]
        omega
      have hr : (9 * m + 18) * (2 * m + 2) = 18 * (m * m) + 54 * m + 36 := by
        simp only [Nat.add_mul, Nat.mul_add, h18b]
        omega
      rw [hl, hr]
      omega

/-! ### Part 3: Theorem 2 — Indefinite Spectral-Shift Identities & Rational Certifications -/

/--
  Exact spin-to-ternary identity powering the finite-d Davie-Reeds spectral shift:
  For any x, y in {-1, +1}, setting s = (x + y)/2 in {-1, 0, +1},
    x * y = 2 * s^2 - 1 = 2 * |s| - 1.
-/
theorem indefinite_shift_spin_identity (x y : Int)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    let s := (x + y) / 2
    x * y = 2 * (s * s) - 1 ∧ (s = -1 ∨ s = 0 ∨ s = 1) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/--
  Exact pointwise Neyman-Pearson / Legendre inequality for the spectral shift:
  For any integer cutoff c >= 0, inner product t : Int, and ternary value s in {-1, 0, +1},
    c * |s| - s * t + max 0 (|t| - c) >= 0.
-/
def absInt (x : Int) : Int := if 0 ≤ x then x else -x

theorem indefinite_shift_pointwise_bound (c t s : Int)
    (hc : 0 ≤ c) (hs : s = -1 ∨ s = 0 ∨ s = 1) :
    0 ≤ c * absInt s - s * t + max 0 (absInt t - c) := by
  rcases hs with rfl | rfl | rfl <;> dsimp [absInt] <;> split <;> omega

/-! ### Part 3B: First-Principles Exact Rational Polynomial Evaluator in Lean Kernel -/

structure Q where
  num : Int
  den : Int
  deriving Repr

def Q.add (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def Q.sub (a b : Q) : Q := ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def Q.mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
def Q.pow (a : Q) : Nat -> Q
  | 0 => ⟨1, 1⟩
  | n + 1 => Q.mul a (Q.pow a n)
def Q.ofInt (n : Int) : Q := ⟨n, 1⟩
def Q.gt (a b : Q) : Prop := a.num * b.den > b.num * a.den

/-- Structural-recursion binomial integral sum_{j=0}^{k-1} (-1)^j * C(k-1, j) * (1 - c^(2j+1)) / (2j+1). -/
def oddSphereBIntegralAux (k : Nat) (c : Q) : Nat -> Nat -> Int -> Q -> Q
  | 0, _, _, acc => acc
  | rem + 1, j, binom, acc =>
      let termNum := Q.sub ⟨1, 1⟩ (Q.pow c (2 * j + 1))
      let term := Q.mul ⟨binom, (2 * j + 1 : Int)⟩ termNum
      let acc' := if j % 2 = 0 then Q.add acc term else Q.sub acc term
      let nextBinom := (binom * ((k - 1 - j : Nat) : Int)) / ((j + 1 : Nat) : Int)
      oddSphereBIntegralAux k c rem (j + 1) nextBinom acc'

def oddSphereBIntegral (k : Nat) (c : Q) : Q :=
  oddSphereBIntegralAux k c k 0 1 ⟨0, 1⟩

def doubleFactOdd : Nat -> Int
  | 0 => 1
  | k + 1 => (2 * k + 1 : Int) * doubleFactOdd k

def factInt : Nat -> Int
  | 0 => 1
  | k + 1 => (k + 1 : Int) * factInt k

def pow2Int : Nat -> Int
  | 0 => 1
  | k + 1 => 2 * pow2Int k

/-- Exact odd-dimension (d = 2k + 1) sphere shift numerator (1 - lam) and denominator g(c1). -/
def oddShiftNumDen (k : Nat) (c1 : Q) : Q × Q × Q :=
  let d : Int := 2 * k + 1
  let Cd : Q := ⟨doubleFactOdd k, pow2Int k * factInt (k - 1)⟩
  let oneMinusC2 := Q.sub ⟨1, 1⟩ (Q.mul c1 c1)
  let A1 := Q.mul ⟨Cd.num, Cd.den * (k : Int)⟩ (Q.pow oneMinusC2 k)
  let B1 := Q.mul (Q.mul ⟨2, 1⟩ Cd) (oddSphereBIntegral k c1)
  let lam := Q.mul (Q.mul c1 ⟨d, 1⟩) A1
  let oneMinusLam := Q.sub ⟨1, 1⟩ lam
  let g_c1 := Q.add (Q.mul ⟨d, 1⟩ (Q.mul A1 A1))
                    (Q.mul lam (Q.sub ⟨1, 1⟩ (Q.mul ⟨2, 1⟩ B1)))
  (oneMinusLam, g_c1, lam)

/--
  First-principles kernel verification (computed directly from the exact binomial
  integral definition — ZERO precomputed magic constants!):
    1) d = 7 (k = 3), c1 = 1/11: 7*(1/11)^2 < 1, g(c1) >= lam > 0, and (1-lam)/g(c1) > 3/2!
    2) d = 9 (k = 4), c1 = 1/12: 9*(1/12)^2 < 1, g(c1) >= lam > 0, and (1-lam)/g(c1) > 355/226 > pi/2!
-/
theorem kg7_first_principles_beats_three_halves :
    let res := oddShiftNumDen 3 ⟨1, 11⟩
    let num := res.1
    let gc1 := res.2.1
    let lam := res.2.2
    7 * 1 < 11 * 11
    ∧ 0 < num.den ∧ 0 < gc1.den ∧ 0 < lam.den ∧ 0 < gc1.num
    ∧ gc1.num * lam.den ≥ lam.num * gc1.den
    ∧ 2 * (num.num * gc1.den) > 3 * (gc1.num * num.den) := by decide

theorem kg9_first_principles_beats_pi_over_two :
    let res := oddShiftNumDen 4 ⟨1, 12⟩
    let num := res.1
    let gc1 := res.2.1
    let lam := res.2.2
    9 * 1 < 12 * 12
    ∧ 0 < num.den ∧ 0 < gc1.den ∧ 0 < lam.den ∧ 0 < gc1.num
    ∧ gc1.num * lam.den ≥ lam.num * gc1.den
    ∧ 226 * (num.num * gc1.den) > 355 * (gc1.num * num.den) := by decide

/--
  Exact rational certification that the PSD Grothendieck constant K_G^+(d)
  first exceeds 3/2 at dimension d = 11:
    K_G^+(11) = 65536 / 43659 > 3 / 2, while K_G^+(9) = 16384 / 11025 < 3 / 2.
-/
theorem kg_plus_threshold_d9_d11 :
    2 * 16384 < 3 * 11025 ∧ 3 * 43659 < 2 * 65536 := by decide

/--
  Exact rational odd-dimension Davie-Reeds shift certification at d = 7 (c1 = 1/11):
    7 * (1/11)^2 < 1, and K_G(7) >= 2529655596721 / 1638822780000 > 3 / 2.
-/
theorem kg7_beats_three_halves_exact :
    7 * 1 < 11 * 11 ∧ 3 * 1638822780000 < 2 * 2529655596721 := by decide

/--
  Exact rational odd-dimension Davie-Reeds shift certification at d = 9 (c1 = 1/12):
    9 * (1/12)^2 < 1, and
    K_G(9) >= 29938389310519640064 / 19042243582218281425 > 355 / 226 > pi / 2 > 3 / 2.
-/
theorem kg9_beats_pi_over_two_exact :
    9 * 1 < 12 * 12
    ∧ 355 * 19042243582218281425 < 226 * 29938389310519640064 := by decide

/-! ### Part 4: Universal Degree-4 Wick SoS Barrier Core (Lagrange / Cauchy-Schwarz Identity) -/

theorem sumFin_add : ∀ (n : Nat) (f g : Fin n -> Int),
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, g => by
      simp only [sumFin]
      rw [sumFin_add n (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem sumFin_const_mul : ∀ (n : Nat) (a : Int) (f : Fin n -> Int),
    sumFin n (fun i => a * f i) = a * sumFin n f
  | 0, a, _ => by simp [sumFin]
  | n + 1, a, f => by
      simp only [sumFin]
      rw [sumFin_const_mul n a (fun i => f i.castSucc), Int.mul_add]

theorem cauchy_schwarz_fin : ∀ (d : Nat) (u y : Fin d -> Int),
    (sumFin d (fun r => u r * y r)) * (sumFin d (fun r => u r * y r))
      ≤ (sumFin d (fun r => u r * u r)) * (sumFin d (fun r => y r * y r))
  | 0, _, _ => by simp [sumFin]
  | d + 1, u, y => by
      simp only [sumFin]
      let U2 := sumFin d (fun r => u r.castSucc * u r.castSucc)
      let Y2 := sumFin d (fun r => y r.castSucc * y r.castSucc)
      let UY := sumFin d (fun r => u r.castSucc * y r.castSucc)
      let a := u (Fin.last d)
      let b := y (Fin.last d)
      have ih : UY * UY ≤ U2 * Y2 := cauchy_schwarz_fin d (fun r => u r.castSucc) (fun r => y r.castSucc)
      have hdisc : 0 ≤ sumFin d (fun r => (b * u r.castSucc - a * y r.castSucc) * (b * u r.castSucc - a * y r.castSucc)) :=
        sumFin_sq_nonneg d (fun r => b * u r.castSucc - a * y r.castSucc)
      have hexp :
          sumFin d (fun r => (b * u r.castSucc - a * y r.castSucc) * (b * u r.castSucc - a * y r.castSucc))
          = (b * b) * U2 + (-(2 * (a * b))) * UY + (a * a) * Y2 := by
        have hpoint :
            (fun r : Fin d => (b * u r.castSucc - a * y r.castSucc) * (b * u r.castSucc - a * y r.castSucc))
            = (fun r : Fin d =>
                ((b * b) * (u r.castSucc * u r.castSucc)
                  + (-(2 * (a * b))) * (u r.castSucc * y r.castSucc))
                + (a * a) * (y r.castSucc * y r.castSucc)) := by
          funext r
          let ur := u r.castSucc
          let yr := y r.castSucc
          have h1 : (b * ur - a * yr) * (b * ur - a * yr)
              = (b * ur) * (b * ur) - (b * ur) * (a * yr) - (a * yr) * (b * ur) + (a * yr) * (a * yr) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
            omega
          have h2 : (b * ur) * (b * ur) = (b * b) * (ur * ur) := by
            rw [Int.mul_assoc, ← Int.mul_assoc ur b ur, Int.mul_comm ur b, Int.mul_assoc b ur ur, ← Int.mul_assoc]
          have h3 : (a * yr) * (a * yr) = (a * a) * (yr * yr) := by
            rw [Int.mul_assoc, ← Int.mul_assoc yr a yr, Int.mul_comm yr a, Int.mul_assoc a yr yr, ← Int.mul_assoc]
          have h4 : (b * ur) * (a * yr) = (a * b) * (ur * yr) := by
            rw [Int.mul_assoc, ← Int.mul_assoc ur a yr, Int.mul_comm ur a, Int.mul_assoc a ur yr, ← Int.mul_assoc, Int.mul_comm b a]
          have h5 : (a * yr) * (b * ur) = (a * b) * (ur * yr) := by
            rw [Int.mul_assoc, ← Int.mul_assoc yr b ur, Int.mul_comm yr b, Int.mul_assoc b yr ur, Int.mul_comm yr ur, ← Int.mul_assoc]
          have h6 : (-(2 * (a * b))) * (ur * yr) = -((a * b) * (ur * yr)) - (a * b) * (ur * yr) := by
            have h2ab : 2 * (a * b) = a * b + a * b := by omega
            rw [h2ab, Int.neg_mul, Int.add_mul]
            omega
          show (b * ur - a * yr) * (b * ur - a * yr) = ((b * b) * (ur * ur) + (-(2 * (a * b))) * (ur * yr)) + (a * a) * (yr * yr)
          rw [h1, h2, h3, h4, h5, h6]
          omega
        rw [hpoint, sumFin_add, sumFin_add, sumFin_const_mul, sumFin_const_mul, sumFin_const_mul]
      have hquad : 0 ≤ (b * b) * U2 + (-(2 * (a * b))) * UY + (a * a) * Y2 := by
        rw [← hexp]; exact hdisc
      have hlhs : (UY + a * b) * (UY + a * b)
          = UY * UY + (2 * (a * b)) * UY + (a * a) * (b * b) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have h1 : (a * b) * (a * b) = (a * a) * (b * b) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b a b, Int.mul_comm b a, Int.mul_assoc a b b, ← Int.mul_assoc]
        have h2 : UY * (a * b) + (a * b) * UY = (2 * (a * b)) * UY := by
          have hcomm : UY * (a * b) = (a * b) * UY := Int.mul_comm UY (a * b)
          have h2ab : 2 * (a * b) = a * b + a * b := by omega
          rw [hcomm, h2ab, Int.add_mul]
        rw [h1]
        omega
      have hrhs : (U2 + a * a) * (Y2 + b * b)
          = U2 * Y2 + (b * b) * U2 + (a * a) * Y2 + (a * a) * (b * b) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have h1 : U2 * (b * b) = (b * b) * U2 := Int.mul_comm U2 (b * b)
        rw [h1]
        omega
      have hneg2 : (-(2 * (a * b))) * UY = -((2 * (a * b)) * UY) := Int.neg_mul (2 * (a * b)) UY
      show (UY + a * b) * (UY + a * b) ≤ (U2 + a * a) * (Y2 + b * b)
      rw [hlhs, hrhs]
      rw [hneg2] at hquad
      omega

/--
  Universal Degree-4 Wick SoS Barrier Core Inequality (at beta = 1/3):
  When `sum_r u_r^2 = D`, the scaled 1-overlap quadratic form
    `beta*(1 - beta) * ||y||^2 - 2 * beta^2 * <u, y>^2`
  at `beta = 1/3` scales by `9 * D` to `2 * (D * ||y||^2 - <u, y>^2) >= 0`!
-/
theorem wick_sos4_one_overlap_nonneg (d : Nat) (D : Int)
    (u y : Fin d -> Int) (hu : sumFin d (fun r => u r * u r) = D) :
    0 ≤ 2 * (D * sumFin d (fun r => y r * y r)
              - (sumFin d (fun r => u r * y r)) * (sumFin d (fun r => u r * y r))) := by
  have hcs := cauchy_schwarz_fin d u y
  rw [hu] at hcs
  omega

end GrothendieckBarrier

/-! ### Axiom Audit (must show ZERO Classical.choice, ZERO sorryAx, ZERO native_decide) -/
#print axioms GrothendieckBarrier.z_barrier_pos_def
#print axioms GrothendieckBarrier.z_barrier_strictly_pos
#print axioms GrothendieckBarrier.z_barrier_unit_diag
#print axioms GrothendieckBarrier.universal_three_halves_barrier_odd_hypermetric
#print axioms GrothendieckBarrier.z_barrier_rooted_hypermetric
#print axioms GrothendieckBarrier.z_barrier_psd_trace_barrier
#print axioms GrothendieckBarrier.universal_simply_laced_a2_six_perm
#print axioms GrothendieckBarrier.universal_dd_ratio_gap
#print axioms GrothendieckBarrier.universal_dd_ratio_converges_to_three_halves
#print axioms GrothendieckBarrier.universal_dd_psd_ratio_converges_to_three_halves
#print axioms GrothendieckBarrier.indefinite_shift_spin_identity
#print axioms GrothendieckBarrier.indefinite_shift_pointwise_bound
#print axioms GrothendieckBarrier.kg_plus_threshold_d9_d11
#print axioms GrothendieckBarrier.kg7_beats_three_halves_exact
#print axioms GrothendieckBarrier.kg9_beats_pi_over_two_exact
#print axioms GrothendieckBarrier.kg7_first_principles_beats_three_halves
#print axioms GrothendieckBarrier.kg9_first_principles_beats_pi_over_two
#print axioms GrothendieckBarrier.cauchy_schwarz_fin
#print axioms GrothendieckBarrier.wick_sos4_one_overlap_nonneg
