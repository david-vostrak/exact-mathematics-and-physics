-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import UniversalGegenbauer
import CapData

namespace UnifiedKissing

/-!
# 4D Musin Polynomial, Universal Gegenbauer Lower Bound, and Ordered-Ring Cap Certificate (Cap4D)

Unifies Musin's 4D kissing number proof directly onto the universal d-dimensional
Gegenbauer engine (UniversalGegenbauer at d = 4), replacing ad-hoc complex SU(2)
extensions with a single kernel-checked UPoly.trim identity:
1254113280 * musinF500(t) = gegenSum 4 coeffsF4 t.

Combines this with the count-free 9-block degree-8 Putinar SOS and degree-2 traceless
harmonic tensor certificate (musin_cap_bound_3110_oring) to prove X.length ≤ 24 over
every linearly ordered commutative ring O : ORing R.

Zero Mathlib, zero Classical.choice, zero sorry, zero 
ative_decide.
-/

-- ============================================================================
-- Section 1: Musin Degree-9 Polynomial musinF500 and Universal d = 4 Gegenbauer Expansion
-- ============================================================================

/-- Evaluate a univariate polynomial `∑ c_k t^k` (lowest-to-highest list) over any `CRing R`. -/
def evalPoly1 {R : Type} (C : CRing R) (t : R) : List Int → R
  | [] => C.zero
  | c :: cs => C.add (C.ofInt c) (C.mul t (evalPoly1 C t cs))

/-- `NormPoly` builder for `evalPoly1`. -/
def poly1N (p : NormPoly) : List Int → NormPoly
  | [] => []
  | c :: cs => pMerge (pConst c) (pMul p (poly1N p cs))

theorem evalNorm_poly1N {R : Type} (C : CRing R) (env : Nat → R) (p : NormPoly) :
    ∀ cs : List Int, evalNorm C env (poly1N p cs) = evalPoly1 C (evalNorm C env p) cs
  | [] => rfl
  | c :: cs => by
    unfold poly1N evalPoly1
    rw [evalNorm_pMerge, evalNorm_pConst, evalNorm_pMul, evalNorm_poly1N C env p cs]

/-- Coefficients of `500 · f₄(t)` (Musin 2008, Annals of Math), degrees 0..9. -/
def musinF500Coeffs : List Int :=
  [-8, -217, -2064, -4916, 8192, 35280, 0, -53760, 0, 26880]

/-- Coefficients of `H(t)` where `500 · f₄(t) = (2t - 1) · H(t)`, degrees 0..8. -/
def musinH500Coeffs : List Int :=
  [8, 233, 2530, 9976, 11760, -11760, -23520, 6720, 13440]

/-- Musin's scaled polynomial `500 · f₄(t)` over any `CRing R`. -/
def musinF500 {R : Type} (C : CRing R) (t : R) : R :=
  evalPoly1 C t musinF500Coeffs

/-- Cofactor polynomial `H(t)` over any `CRing R`. -/
def musinH500 {R : Type} (C : CRing R) (t : R) : R :=
  evalPoly1 C t musinH500Coeffs


/-- Exact Factorization Over any `CRing R`: `500 f₄(t) = (2t - 1) H(t)`. -/
private def musinFactorRHS : NormPoly :=
  pMul (pSub (pScale 2 (pVar 0)) (pConst 1)) (poly1N (pVar 0) musinH500Coeffs)

private theorem musinFactor_norm_eq : poly1N (pVar 0) musinF500Coeffs = musinFactorRHS := rfl

theorem musinF_factor {R : Type} (C : CRing R) (t : R) :
    musinF500 C t = C.mul (C.sub (C.rZMul 2 t) C.one) (musinH500 C t) := by
  let env : Nat → R := fun _ => t
  have h := cring_norm_eq C env (poly1N (pVar 0) musinF500Coeffs) musinFactorRHS musinFactor_norm_eq
  unfold musinFactorRHS at h
  rw [evalNorm_poly1N, evalNorm_pMul, evalNorm_pSub, evalNorm_pScale, evalNorm_pConst,
      evalNorm_poly1N, evalNorm_pVar] at h
  have h1 : C.ofInt 1 = C.one := C.rZMul_one C.one
  rw [h1] at h
  exact h

/-- Diagonal Value Over any `CRing R`: `500 f₄(1) = 9387`. -/
private theorem musinDiag_norm_eq : poly1N (pConst 1) musinF500Coeffs = pConst 9387 := rfl

theorem musinF_diag {R : Type} (C : CRing R) :
    musinF500 C C.one = C.ofInt 9387 := by
  let env : Nat → R := fun _ => C.zero
  have h := cring_norm_eq C env (poly1N (pConst 1) musinF500Coeffs) (pConst 9387) musinDiag_norm_eq
  rw [evalNorm_poly1N, evalNorm_pConst, evalNorm_pConst] at h
  have h1 : C.ofInt 1 = C.one := C.rZMul_one C.one
  rw [h1] at h; exact h

/-- Bernstein polynomial evaluator `∑ g_k u^k v^{d-k}` over any `CRing R`. -/
def bpolyR {R : Type} (C : CRing R) : List Int → R → R → R
  | [], _, _ => C.zero
  | g :: gs, u, v => C.add (C.rZMul g (C.rPow v gs.length)) (C.mul u (bpolyR C gs u v))

/-- `NormPoly` builder for `bpolyR`. -/
def bpolyN : List Int → NormPoly → NormPoly → NormPoly
  | [], _, _ => []
  | g :: gs, u, v => pMerge (pScale g (pPow v gs.length)) (pMul u (bpolyN gs u v))

theorem evalNorm_bpolyN {R : Type} (C : CRing R) (env : Nat → R) (u v : NormPoly) :
    ∀ gs : List Int,
      evalNorm C env (bpolyN gs u v) = bpolyR C gs (evalNorm C env u) (evalNorm C env v)
  | [] => rfl
  | g :: gs => by
    unfold bpolyN bpolyR
    rw [evalNorm_pMerge, evalNorm_pScale, evalNorm_pPow, evalNorm_pMul, evalNorm_bpolyN C env u v gs]

theorem bpolyR_nonneg {R : Type} (O : ORing R) (u v : R)
    (hu : O.le O.zero u) (hv : O.le O.zero v) :
    ∀ gs : List Int, (∀ g ∈ gs, 0 ≤ g) → O.le O.zero (bpolyR O.toCRing gs u v)
  | [], _ => O.le_refl O.zero
  | g :: gs, h => by
    unfold bpolyR
    have hg : 0 ≤ g := h g List.mem_cons_self
    have ht1 : O.le O.zero (O.toCRing.rZMul g (O.toCRing.rPow v gs.length)) := by
      rw [← O.toCRing.ofInt_mul]
      exact O.mul_nonneg _ _ (O.ofInt_nonneg g hg) (O.rPow_nonneg hv gs.length)
    have ht2 : O.le O.zero (O.mul u (bpolyR O.toCRing gs u v)) :=
      O.mul_nonneg u _ hu (bpolyR_nonneg O u v hu hv gs (fun x hx => h x (List.mem_cons_of_mem g hx)))
    exact O.add_nonneg ht1 ht2

/-- Exact 4-subinterval Bernstein coefficients certifying `H(t) ≥ 0` on `[-3/5, 1/2]`
    over every linearly ordered ring `ORing R`. -/
def bernGam1 : List Int :=
  [1176515, 374597995, 11755913170, 148541832840, 950538624800, 3405354329840,
   7816635533920, 13828396509120, 14905655552640]

def bernGam2 : List Int :=
  [14905655552640, 49421712238080, 77332770396160, 71120307136000, 40397448546560,
   14171449655808, 2963717561344, 336421614080, 15900186752]

def bernGam3 : List Int :=
  [15900186752, 149792928000, 579772948736, 1177504632064, 1330868840960, 830313337600,
   302324893440, 109640707840, 38522951040]

def bernGam4 : List Int :=
  [38522951040, 99271450240, 153370641920, 104808302080, 35834834560, 6537365888,
   631248256, 29654400, 539904]

private theorem bernGam1_nonneg : ∀ g ∈ bernGam1, 0 ≤ g := by decide
private theorem bernGam2_nonneg : ∀ g ∈ bernGam2, 0 ≤ g := by decide
private theorem bernGam3_nonneg : ∀ g ∈ bernGam3, 0 ≤ g := by decide
private theorem bernGam4_nonneg : ∀ g ∈ bernGam4, 0 ≤ g := by decide

private def pLin (a b : Int) : NormPoly := pMerge (pScale a (pVar 0)) (pConst b)

private theorem evalNorm_pLin {R : Type} (C : CRing R) (t : R) (a b : Int) :
    evalNorm C (fun _ => t) (pLin a b) = C.add (C.rZMul a t) (C.ofInt b) := by
  unfold pLin; rw [evalNorm_pMerge, evalNorm_pScale, evalNorm_pVar, evalNorm_pConst]

private theorem bern1_norm_eq :
    pScale (55 ^ 8) (poly1N (pVar 0) musinH500Coeffs) =
      bpolyN bernGam1 (pLin 5 3) (pLin (-40) (-13)) := rfl

private theorem bern2_norm_eq :
    pScale (88 ^ 8) (poly1N (pVar 0) musinH500Coeffs) =
      bpolyN bernGam2 (pLin 40 13) (pLin (-16) (-3)) := rfl

private theorem bern3_norm_eq :
    pScale (44 ^ 8) (poly1N (pVar 0) musinH500Coeffs) =
      bpolyN bernGam3 (pLin 16 3) (pLin (-20) (-1)) := rfl

private theorem bern4_norm_eq :
    pScale (22 ^ 8) (poly1N (pVar 0) musinH500Coeffs) =
      bpolyN bernGam4 (pLin 20 1) (pLin (-2) 1) := rfl

private theorem musinH_bern_helper {R : Type} (O : ORing R) (t : R)
    (sc : Int) (hsc : 0 < sc) (gs : List Int) (hgs : ∀ g ∈ gs, 0 ≤ g)
    (a1 b1 a2 b2 : Int)
    (heq : pScale sc (poly1N (pVar 0) musinH500Coeffs) = bpolyN gs (pLin a1 b1) (pLin a2 b2))
    (hu : O.le O.zero (O.add (O.toCRing.rZMul a1 t) (O.toCRing.ofInt b1)))
    (hv : O.le O.zero (O.add (O.toCRing.rZMul a2 t) (O.toCRing.ofInt b2))) :
    O.le O.zero (musinH500 O.toCRing t) := by
  have h := cring_norm_eq O.toCRing (fun _ => t) _ _ heq
  rw [evalNorm_pScale, evalNorm_poly1N, evalNorm_pVar, evalNorm_bpolyN, evalNorm_pLin, evalNorm_pLin] at h
  rw [← O.toCRing.ofInt_mul] at h
  have hnn : O.le O.zero (O.mul (O.toCRing.ofInt sc) (musinH500 O.toCRing t)) := by
    unfold musinH500; rw [h]; exact bpolyR_nonneg O _ _ hu hv gs hgs
  exact O.nonneg_of_pos_mul_nonneg (O.ofInt_pos sc hsc) hnn

private theorem lin_nonneg_of_le {R : Type} (O : ORing R) {a b : Int} {t : R}
    (h : O.le (O.toCRing.ofInt (-b)) (O.toCRing.rZMul a t)) :
    O.le O.zero (O.add (O.toCRing.rZMul a t) (O.toCRing.ofInt b)) := by
  have h1 := O.sub_nonneg_iff.mpr h
  unfold CRing.sub at h1
  unfold CRing.ofInt at h1 ⊢
  rw [O.toCRing.rZMul_neg, O.toCRing.neg_neg] at h1
  exact h1

private theorem lin_neg_nonneg_of_le {R : Type} (O : ORing R) {a b : Int} {t : R}
    (h : O.le (O.toCRing.rZMul a t) (O.toCRing.ofInt b)) :
    O.le O.zero (O.add (O.toCRing.rZMul (-a) t) (O.toCRing.ofInt b)) := by
  have h1 := O.sub_nonneg_iff.mpr h
  unfold CRing.sub at h1
  rw [O.add_comm, ← O.toCRing.rZMul_neg] at h1
  exact h1

/-- Reflective positivity of `H(t)` on `[-3/5, 1/2]` over an arbitrary `ORing R`:
    For every linearly ordered ring given as an `ORing R` value and every `t : R`
    with `-3 ≤ 5 t` and `2 t ≤ 1`, `musinH500 t ≥ 0`. -/
theorem musinH_nonneg_oring {R : Type} (O : ORing R) (t : R)
    (hlo : O.le (O.toCRing.ofInt (-3)) (O.toCRing.rZMul 5 t))
    (hhi : O.le (O.toCRing.rZMul 2 t) O.one) :
    O.le O.zero (musinH500 O.toCRing t) := by
  rcases O.le_total (O.toCRing.ofInt (-13)) (O.toCRing.rZMul 40 t) with h1 | h1
  · rcases O.le_total (O.toCRing.ofInt (-3)) (O.toCRing.rZMul 16 t) with h2 | h2
    · rcases O.le_total (O.toCRing.ofInt (-1)) (O.toCRing.rZMul 20 t) with h3 | h3
      · exact musinH_bern_helper O t (22 ^ 8) (by decide) bernGam4 bernGam4_nonneg
          20 1 (-2) 1 bern4_norm_eq
          (lin_nonneg_of_le O h3)
          (lin_neg_nonneg_of_le O (by rw [show O.toCRing.ofInt 1 = O.one from O.toCRing.rZMul_one O.one]; exact hhi))
      · exact musinH_bern_helper O t (44 ^ 8) (by decide) bernGam3 bernGam3_nonneg
          16 3 (-20) (-1) bern3_norm_eq
          (lin_nonneg_of_le O h2) (lin_neg_nonneg_of_le O h3)
    · exact musinH_bern_helper O t (88 ^ 8) (by decide) bernGam2 bernGam2_nonneg
        40 13 (-16) (-3) bern2_norm_eq
        (lin_nonneg_of_le O h1) (lin_neg_nonneg_of_le O h2)
  · exact musinH_bern_helper O t (55 ^ 8) (by decide) bernGam1 bernGam1_nonneg
      5 3 (-40) (-13) bern1_norm_eq
      (lin_nonneg_of_le O hlo) (lin_neg_nonneg_of_le O h1)

/-- Reflective negativity of Musin's `f₄(t)` on `[-3/5, 1/2]` over an arbitrary `ORing R`:
    For every linearly ordered ring given as an `ORing R` value and every `t : R`
    with `-3 ≤ 5 t` and `2 t ≤ 1`, `musinF500 t ≤ 0`. -/
theorem musinF_nonpos_oring {R : Type} (O : ORing R) (t : R)
    (hlo : O.le (O.toCRing.ofInt (-3)) (O.toCRing.rZMul 5 t))
    (hhi : O.le (O.toCRing.rZMul 2 t) O.one) :
    O.le (musinF500 O.toCRing t) O.zero := by
  rw [musinF_factor O.toCRing t]
  have hH := musinH_nonneg_oring O t hlo hhi
  have h1m2t : O.le O.zero (O.toCRing.sub O.one (O.toCRing.rZMul 2 t)) :=
    O.sub_nonneg_iff.mpr hhi
  have hprod := O.mul_nonneg _ _ h1m2t hH
  have hneg := O.neg_le_neg hprod
  rw [O.toCRing.neg_zero, ← O.toCRing.neg_mul, O.toCRing.neg_sub] at hneg
  exact hneg


/-- 4D Euclidean inner product over any `CRing R`. -/
def dot4 {R : Type} (C : CRing R) (x y : Fin 4 → R) : R :=
  C.add (C.add (C.mul (x 0) (y 0)) (C.mul (x 1) (y 1)))
        (C.add (C.mul (x 2) (y 2)) (C.mul (x 3) (y 3)))

/-- Vector addition in `R⁴`. -/
def vecAdd {R : Type} (C : CRing R) (x y : Fin 4 → R) : Fin 4 → R :=
  fun i => C.add (x i) (y i)

/-- Vector subtraction in `R⁴`. -/
def vecSub {R : Type} (C : CRing R) (x y : Fin 4 → R) : Fin 4 → R :=
  fun i => C.sub (x i) (y i)

/-- Scalar multiplication in `R⁴`. -/
def vecScale {R : Type} (C : CRing R) (c : R) (x : Fin 4 → R) : Fin 4 → R :=
  fun i => C.mul c (x i)

/-- Zero vector in `R⁴`. -/
def vecZero {R : Type} (C : CRing R) : Fin 4 → R := fun _ => C.zero

theorem dot4_comm {R : Type} (C : CRing R) (x y : Fin 4 → R) :
    dot4 C x y = dot4 C y x := by
  unfold dot4
  rw [C.mul_comm (x 0), C.mul_comm (x 1), C.mul_comm (x 2), C.mul_comm (x 3)]

theorem dot4_zero_left {R : Type} (C : CRing R) (y : Fin 4 → R) :
    dot4 C (vecZero C) y = C.zero := by
  unfold dot4 vecZero
  rw [C.zero_mul, C.zero_mul, C.zero_mul, C.zero_mul, C.zero_add, C.zero_add]

theorem dot4_zero_right {R : Type} (C : CRing R) (x : Fin 4 → R) :
    dot4 C x (vecZero C) = C.zero := by
  rw [dot4_comm]; exact dot4_zero_left C x

theorem dot4_add_left {R : Type} (C : CRing R) (x y z : Fin 4 → R) :
    dot4 C (vecAdd C x y) z = C.add (dot4 C x z) (dot4 C y z) := by
  unfold dot4 vecAdd
  let env : Nat → R := fun
    | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => x 3
    | 4 => y 0 | 5 => y 1 | 6 => y 2 | 7 => y 3
    | 8 => z 0 | 9 => z 1 | 10 => z 2 | _ => z 3
  let pL : NormPoly :=
    pMerge (pMerge (pMul (pMerge (pVar 0) (pVar 4)) (pVar 8)) (pMul (pMerge (pVar 1) (pVar 5)) (pVar 9)))
           (pMerge (pMul (pMerge (pVar 2) (pVar 6)) (pVar 10)) (pMul (pMerge (pVar 3) (pVar 7)) (pVar 11)))
  let pR : NormPoly :=
    pMerge (pMerge (pMerge (pMul (pVar 0) (pVar 8)) (pMul (pVar 1) (pVar 9)))
                   (pMerge (pMul (pVar 2) (pVar 10)) (pMul (pVar 3) (pVar 11))))
           (pMerge (pMerge (pMul (pVar 4) (pVar 8)) (pMul (pVar 5) (pVar 9)))
                   (pMerge (pMul (pVar 6) (pVar 10)) (pMul (pVar 7) (pVar 11))))
  have heq : pL = pR := rfl
  have h := cring_norm_eq C env pL pR heq
  dsimp only [pL, pR] at h
  simp only [evalNorm_pMerge, evalNorm_pMul, evalNorm_pVar] at h
  exact h

theorem dot4_add_right {R : Type} (C : CRing R) (x y z : Fin 4 → R) :
    dot4 C x (vecAdd C y z) = C.add (dot4 C x y) (dot4 C x z) := by
  rw [dot4_comm, dot4_add_left, dot4_comm C y x, dot4_comm C z x]

theorem dot4_scale_left {R : Type} (C : CRing R) (c : R) (x y : Fin 4 → R) :
    dot4 C (vecScale C c x) y = C.mul c (dot4 C x y) := by
  unfold dot4 vecScale
  rw [C.left_distrib, C.left_distrib, C.left_distrib,
      C.mul_assoc, C.mul_assoc, C.mul_assoc, C.mul_assoc]

theorem dot4_scale_right {R : Type} (C : CRing R) (c : R) (x y : Fin 4 → R) :
    dot4 C x (vecScale C c y) = C.mul c (dot4 C x y) := by
  rw [dot4_comm, dot4_scale_left, dot4_comm]

theorem dot4_sub_left {R : Type} (C : CRing R) (x y z : Fin 4 → R) :
    dot4 C (vecSub C x y) z = C.sub (dot4 C x z) (dot4 C y z) := by
  have hsub : vecSub C x y = vecAdd C x (vecScale C (C.neg C.one) y) := by
    funext i; unfold vecSub vecAdd vecScale CRing.sub
    rw [C.neg_mul, C.one_mul]
  rw [hsub, dot4_add_left, dot4_scale_left, C.neg_mul, C.one_mul]; rfl

theorem dot4_sub_right {R : Type} (C : CRing R) (x y z : Fin 4 → R) :
    dot4 C x (vecSub C y z) = C.sub (dot4 C x y) (dot4 C x z) := by
  rw [dot4_comm, dot4_sub_left, dot4_comm C y x, dot4_comm C z x]

theorem dot4_self_nonneg {R : Type} (O : ORing R) (x : Fin 4 → R) :
    O.le O.zero (dot4 O.toCRing x x) := by
  unfold dot4
  exact O.add_nonneg (O.add_nonneg (O.sq_nonneg _) (O.sq_nonneg _))
                     (O.add_nonneg (O.sq_nonneg _) (O.sq_nonneg _))

theorem dot4_self_eq_zero_iff {R : Type} (O : ORing R) (x : Fin 4 → R) :
    dot4 O.toCRing x x = O.zero ↔ ∀ i : Fin 4, x i = O.zero := by
  constructor
  · intro h
    unfold dot4 at h
    have h01 := O.add_nonneg (O.sq_nonneg (x 0)) (O.sq_nonneg (x 1))
    have h23 := O.add_nonneg (O.sq_nonneg (x 2)) (O.sq_nonneg (x 3))
    have ⟨e01, e23⟩ := O.eq_zero_of_add_eq_zero_of_nonneg h01 h23 h
    have ⟨e0, e1⟩ := O.eq_zero_of_add_eq_zero_of_nonneg (O.sq_nonneg (x 0)) (O.sq_nonneg (x 1)) e01
    have ⟨e2, e3⟩ := O.eq_zero_of_add_eq_zero_of_nonneg (O.sq_nonneg (x 2)) (O.sq_nonneg (x 3)) e23
    have h0 : x 0 = O.zero := by rcases O.mul_eq_zero_iff.mp e0 with ha | ha <;> exact ha
    have h1 : x 1 = O.zero := by rcases O.mul_eq_zero_iff.mp e1 with ha | ha <;> exact ha
    have h2 : x 2 = O.zero := by rcases O.mul_eq_zero_iff.mp e2 with ha | ha <;> exact ha
    have h3 : x 3 = O.zero := by rcases O.mul_eq_zero_iff.mp e3 with ha | ha <;> exact ha
    intro ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | _
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exfalso; omega
  · intro h
    unfold dot4
    rw [h 0, h 1, h 2, h 3, O.toCRing.zero_mul, O.zero_add, O.zero_add]

/-- Lagrange's 4D Cauchy–Schwarz Identity Over any `ORing R`, Zero Division:
    `⟨u, u⟩⟨v, v⟩ - ⟨u, v⟩² = ∑_{0 ≤ a < b < 4} (u_a v_b - u_b v_a)² ≥ 0`. -/
private def lagrangeLHS : NormPoly :=
  let uu := pMerge (pMerge (pMul (pVar 0) (pVar 0)) (pMul (pVar 1) (pVar 1)))
                   (pMerge (pMul (pVar 2) (pVar 2)) (pMul (pVar 3) (pVar 3)))
  let vv := pMerge (pMerge (pMul (pVar 4) (pVar 4)) (pMul (pVar 5) (pVar 5)))
                   (pMerge (pMul (pVar 6) (pVar 6)) (pMul (pVar 7) (pVar 7)))
  let uv := pMerge (pMerge (pMul (pVar 0) (pVar 4)) (pMul (pVar 1) (pVar 5)))
                   (pMerge (pMul (pVar 2) (pVar 6)) (pMul (pVar 3) (pVar 7)))
  pSub (pMul uu vv) (pMul uv uv)

private def lagrangeRHS : NormPoly :=
  let sq (p : NormPoly) := pMul p p
  let d (a b : Nat) := pSub (pMul (pVar a) (pVar (b + 4))) (pMul (pVar b) (pVar (a + 4)))
  pMerge (pMerge (sq (d 0 1)) (sq (d 0 2)))
    (pMerge (pMerge (sq (d 0 3)) (sq (d 1 2)))
            (pMerge (sq (d 1 3)) (sq (d 2 3))))

private theorem lagrange4_norm_eq : lagrangeLHS = lagrangeRHS := rfl

theorem cauchy_schwarz_4d {R : Type} (O : ORing R) (u v : Fin 4 → R) :
    O.le (O.mul (dot4 O.toCRing u v) (dot4 O.toCRing u v))
         (O.mul (dot4 O.toCRing u u) (dot4 O.toCRing v v)) := by
  apply O.sub_nonneg_iff.mp
  let env : Nat → R := fun
    | 0 => u 0 | 1 => u 1 | 2 => u 2 | 3 => u 3
    | 4 => v 0 | 5 => v 1 | 6 => v 2 | _ => v 3
  have h := cring_norm_eq O.toCRing env lagrangeLHS lagrangeRHS lagrange4_norm_eq
  unfold lagrangeLHS lagrangeRHS at h
  simp only [evalNorm_pSub, evalNorm_pMul, evalNorm_pMerge, evalNorm_pVar] at h
  have h' : O.toCRing.sub (O.mul (dot4 O.toCRing u u) (dot4 O.toCRing v v))
              (O.mul (dot4 O.toCRing u v) (dot4 O.toCRing u v)) =
            O.add (O.add (O.mul (O.toCRing.sub (O.mul (u 0) (v 1)) (O.mul (u 1) (v 0)))
                                (O.toCRing.sub (O.mul (u 0) (v 1)) (O.mul (u 1) (v 0))))
                         (O.mul (O.toCRing.sub (O.mul (u 0) (v 2)) (O.mul (u 2) (v 0)))
                                (O.toCRing.sub (O.mul (u 0) (v 2)) (O.mul (u 2) (v 0)))))
                  (O.add (O.add (O.mul (O.toCRing.sub (O.mul (u 0) (v 3)) (O.mul (u 3) (v 0)))
                                       (O.toCRing.sub (O.mul (u 0) (v 3)) (O.mul (u 3) (v 0))))
                                (O.mul (O.toCRing.sub (O.mul (u 1) (v 2)) (O.mul (u 2) (v 1)))
                                       (O.toCRing.sub (O.mul (u 1) (v 2)) (O.mul (u 2) (v 1)))))
                         (O.add (O.mul (O.toCRing.sub (O.mul (u 1) (v 3)) (O.mul (u 3) (v 1)))
                                       (O.toCRing.sub (O.mul (u 1) (v 3)) (O.mul (u 3) (v 1))))
                                (O.mul (O.toCRing.sub (O.mul (u 2) (v 3)) (O.mul (u 3) (v 2)))
                                       (O.toCRing.sub (O.mul (u 2) (v 3)) (O.mul (u 3) (v 2)))))) := h
  rw [h']
  exact O.add_nonneg (O.add_nonneg (O.sq_nonneg _) (O.sq_nonneg _))
    (O.add_nonneg (O.add_nonneg (O.sq_nonneg _) (O.sq_nonneg _))
                  (O.add_nonneg (O.sq_nonneg _) (O.sq_nonneg _)))

/-- Orthogonal projection of `y` onto `x⊥` (for unit vector `x`): `projOrtho x y = y - ⟨x, y⟩ x`. -/
def projOrtho {R : Type} (C : CRing R) (x y : Fin 4 → R) : Fin 4 → R :=
  vecSub C y (vecScale C (dot4 C x y) x)

theorem dot4_projOrtho_self_eq_zero {R : Type} (C : CRing R) (x y : Fin 4 → R)
    (hx : dot4 C x x = C.one) :
    dot4 C x (projOrtho C x y) = C.zero := by
  unfold projOrtho
  rw [dot4_sub_right, dot4_scale_right, hx, C.mul_one, C.sub_self]

theorem dot4_projOrtho_pair {R : Type} (C : CRing R) (x y1 y2 : Fin 4 → R)
    (hx : dot4 C x x = C.one) :
    dot4 C (projOrtho C x y1) (projOrtho C x y2) =
      C.sub (dot4 C y1 y2) (C.mul (C.neg (dot4 C x y1)) (C.neg (dot4 C x y2))) := by
  unfold projOrtho
  rw [dot4_sub_left, dot4_sub_right, dot4_sub_right,
      dot4_scale_left, dot4_scale_right, dot4_scale_left, dot4_scale_right,
      hx, C.mul_one, dot4_comm C y1 x, C.neg_mul_neg]
  let env : Nat → R := fun | 0 => dot4 C y1 y2 | 1 => dot4 C x y1 | _ => dot4 C x y2
  have heq :
      pSub (pSub (pVar 0) (pMul (pVar 2) (pVar 1)))
           (pSub (pMul (pVar 1) (pVar 2)) (pMul (pVar 1) (pVar 2))) =
      pSub (pVar 0) (pMul (pVar 1) (pVar 2)) := rfl
  have h := cring_norm_eq C env _ _ heq
  simp only [evalNorm_pSub, evalNorm_pMul, evalNorm_pVar] at h
  exact h

theorem dot4_projOrtho_norm_sq {R : Type} (C : CRing R) (x y : Fin 4 → R)
    (hx : dot4 C x x = C.one) (hy : dot4 C y y = C.one) :
    dot4 C (projOrtho C x y) (projOrtho C x y) =
      C.sub C.one (C.mul (C.neg (dot4 C x y)) (C.neg (dot4 C x y))) := by
  rw [dot4_projOrtho_pair C x y y hx, hy]



/-- Exact positive integer coefficients of 1254113280 * musinF500(t) in the universal gegenQ 4 basis. -/
def coeffsF4 : List Nat :=
  [627056640000, 1254113280000, 639597772800, 30342574080, 2229534720, 0, 0, 0, 0, 1]

theorem evalPoly1_eq_UPoly_eval {R : Type} (C : CRing R) (t : R) :
    ∀ cs : List Int, evalPoly1 C t cs = UPoly.eval C cs t
  | [] => rfl
  | _ :: cs => by
      simp only [evalPoly1, UPoly.eval]
      rw [evalPoly1_eq_UPoly_eval C t cs]

theorem musinF500_trim_eq :
    UPoly.trim (UPoly.scale 1254113280 musinF500Coeffs) = UPoly.trim (gegenSumPoly 4 coeffsF4) := by
  decide +kernel

/-- Universal d = 4 Gegenbauer expansion of Musin's polynomial over every CRing R. -/
theorem musinF500_gegenQ4_expansion {R : Type} (C : CRing R) (t : R) :
    C.rNMul 1254113280 (musinF500 C t) = gegenSum C 4 coeffsF4 t := by
  have h1 : C.rNMul 1254113280 (musinF500 C t) = UPoly.eval C (UPoly.scale 1254113280 musinF500Coeffs) t := by
    rw [UPoly.eval_scale, ← evalPoly1_eq_UPoly_eval]
    rfl
  rw [h1, ← eval_gegenSumPoly]
  exact UPoly.eval_eq_of_trim_eq C musinF500_trim_eq t

/-- Equivalence between dot4 and general CRing.dot 4. -/
theorem dot4_eq_dot {R : Type} (C : CRing R) (x y : Fin 4 → R) :
    dot4 C x y = C.dot 4 x y := by
  unfold dot4 CRing.dot CRing.fSum
  change C.add (C.add (C.mul (x 0) (y 0)) (C.mul (x 1) (y 1)))
               (C.add (C.mul (x 2) (y 2)) (C.mul (x 3) (y 3))) =
         C.add (C.mul (x 0) (y 0))
               (C.add (C.mul (x 1) (y 1))
                      (C.add (C.mul (x 2) (y 2)) (C.add (C.mul (x 3) (y 3)) C.zero)))
  rw [C.add_zero, C.add_assoc]

/-- Musin's Delsarte lower bound over every ORing R, proved directly via UniversalGegenbauer (d = 4). -/
theorem musinF_delsarte_lower_oring {R : Type} (O : ORing R) (X : List (Fin 4 → R))
    (hunit : ∀ x ∈ X, O.toCRing.dot 4 x x = O.one) :
    O.le (O.toCRing.rNMul (500 * (X.length * X.length)) O.one)
         (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y => musinF500 O.toCRing (O.toCRing.dot 4 x y)) X) X) := by
  let C := O.toCRing
  apply O.le_of_sub_nonneg
  apply O.rNMul_cancel_nonneg 1254113280 (by decide)
  rw [C.rNMul_sub_right]
  have hLHS : C.rNMul 1254113280 (C.rSumL (fun x => C.rSumL (fun y => musinF500 C (C.dot 4 x y)) X) X) =
      C.add (C.rNMul 1254113280 (C.rNMul (500 * (X.length * X.length)) O.one))
            (C.rSumL (fun x => C.rSumL (fun y =>
              gegenSumGo C 4 1 [1254113280000, 639597772800, 30342574080, 2229534720, 0, 0, 0, 0, 1] (C.dot 4 x y)) X) X) := by
    rw [← C.rSumL_rNMul]
    have hcongr : C.rSumL (fun x => C.rNMul 1254113280 (C.rSumL (fun y => musinF500 C (C.dot 4 x y)) X)) X =
        C.rSumL (fun x => C.rSumL (fun y => gegenSum C 4 coeffsF4 (C.dot 4 x y)) X) X :=
      C.rSumL_congr _ _ X (fun x _ => by
        rw [← C.rSumL_rNMul]
        exact C.rSumL_congr _ _ X (fun y _ => musinF500_gegenQ4_expansion C (C.dot 4 x y)))
    rw [hcongr]
    simp only [coeffsF4, gegenSum, gegenSumGo, gegenQ]
    rw [C.rSumL_congr _ _ X (fun x _ => C.rSumL_add _ _ X), C.rSumL_add]
    congr 1
    rw [C.rSumL_congr _ (fun _ => C.rNMul X.length (C.rNMul 627056640000 O.one)) X
          (fun _ _ => C.rSumL_const _ X),
        C.rSumL_const, ← C.rNMul_mul_left, ← C.rNMul_mul_left, ← C.rNMul_mul_left]
    congr 1
    have hmul : X.length * X.length * 627056640000 = 1254113280 * (500 * (X.length * X.length)) := by
      have hc : 1254113280 * 500 = 627056640000 := by decide
      rw [← Nat.mul_assoc 1254113280 500, hc, Nat.mul_comm 627056640000]
    exact hmul
  rw [hLHS]
  unfold CRing.sub
  rw [C.add_comm (C.rNMul 1254113280 _), C.add_assoc, C.add_neg, C.add_zero]
  exact gegenSumGo_psd O 4 (by decide) X hunit 1 [1254113280000, 639597772800, 30342574080, 2229534720, 0, 0, 0, 0, 1]

-- Section 7: Ordered-Ring DD-Cholesky Positivity, S³ Degree-2 Tensor Harmonic A₄,
--            and Spherical-Harmonic Double-Sum PSD Lifting
-- ============================================================================

/-- Entry lookup `(i, j)` in a 2D integer matrix (zero-padded). -/
def getMatInt (M : List (List Int)) (i j : Nat) : Int :=
  (M.getD i []).getD j 0

/-- Finite `Int` sum `∑_{k=0}^{n-1} f k`. -/
def sumFinInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n f + f n

/-- Scaled Cholesky residual entry `E_{ij} = sr² · M_{ij} - lcm · ∑_k R_{ki} R_{kj}`. -/
def resEntryInt (n : Nat) (M R_mat : List (List Int)) (lcm sr : Int) (i j : Nat) : Int :=
  sr * sr * getMatInt M i j - lcm * sumFinInt n (fun k => getMatInt R_mat k i * getMatInt R_mat k j)

/-- Quadratic form `vᵀ M v = ∑_{i<n} ∑_{j<n} M_{ij} v_i v_j` over any `CRing R`. -/
def quadFormR {R : Type} (C : CRing R) (n : Nat) (M : List (List Int)) (v : Nat → R) : R :=
  C.rSum n (fun i => C.rSum n (fun j => C.rZMul (getMatInt M i j) (C.mul (v i) (v j))))

private theorem rSum_swap {R : Type} (C : CRing R) (m n : Nat) (f : Nat → Nat → R) :
    C.rSum m (fun i => C.rSum n (fun j => f i j)) = C.rSum n (fun j => C.rSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (C.rSum_zero n).symm
  | succ k ih =>
    show C.add (C.rSum k (fun i => C.rSum n (fun j => f i j))) (C.rSum n (fun j => f k j)) =
      C.rSum n (fun j => C.add (C.rSum k (fun i => f i j)) (f k j))
    rw [ih, C.rSum_add]

private theorem rSum_ofInt {R : Type} (C : CRing R) (n : Nat) (f : Nat → Int) :
    C.ofInt (sumFinInt n f) = C.rSum n (fun i => C.ofInt (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show C.ofInt (sumFinInt k f + f k) = C.add (C.rSum k (fun i => C.ofInt (f i))) (C.ofInt (f k))
    unfold CRing.ofInt at ih ⊢
    rw [C.rZMul_add, ih]

private theorem nat_beq_refl (n : Nat) : (n == n) = true := by
  show decide (n = n) = true
  exact decide_eq_true rfl

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  show decide (a = b) = false
  exact decide_eq_false h

private theorem rSum_neg {R : Type} (C : CRing R) (n : Nat) (f : Nat → R) :
    C.neg (C.rSum n f) = C.rSum n (fun j => C.neg (f j)) := by
  induction n with
  | zero => exact C.neg_zero
  | succ m ih => unfold CRing.rSum; rw [C.neg_add_distrib, ih]

private theorem rSum_nonneg {R : Type} (O : ORing R) (n : Nat) (f : Nat → R)
    (h : ∀ i, i < n → O.le O.zero (f i)) : O.le O.zero (O.toCRing.rSum n f) := by
  induction n with
  | zero => exact O.le_refl O.zero
  | succ k ih =>
    show O.le O.zero (O.add (O.toCRing.rSum k f) (f k))
    exact O.add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private theorem rSum_le_rSum {R : Type} (O : ORing R) (n : Nat) (f g : Nat → R)
    (h : ∀ i, i < n → O.le (f i) (g i)) : O.le (O.toCRing.rSum n f) (O.toCRing.rSum n g) := by
  induction n with
  | zero => exact O.le_refl O.zero
  | succ k ih =>
    show O.le (O.add (O.toCRing.rSum k f) (f k)) (O.add (O.toCRing.rSum k g) (g k))
    exact O.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private theorem two_e_ab_ge_neg_abs {R : Type} (O : ORing R) (e : Int) (a b : R) :
    O.le (O.neg (O.toCRing.rZMul (Int.natAbs e : Int) (O.add (O.mul a a) (O.mul b b))))
         (O.toCRing.rZMul (2 * e) (O.mul a b)) := by
  have hsq1 : O.le O.zero (O.mul (O.add a b) (O.add a b)) := O.sq_nonneg _
  have hsq2 : O.le O.zero (O.mul (O.toCRing.sub a b) (O.toCRing.sub a b)) := O.sq_nonneg _
  have hexp1 : O.mul (O.add a b) (O.add a b) =
      O.add (O.add (O.mul a a) (O.mul b b)) (O.toCRing.rZMul 2 (O.mul a b)) := by
    let env : Nat → R := fun | 0 => a | _ => b
    have heq : pMul (pMerge (pVar 0) (pVar 1)) (pMerge (pVar 0) (pVar 1)) =
               pMerge (pMerge (pMul (pVar 0) (pVar 0)) (pMul (pVar 1) (pVar 1)))
                      (pScale 2 (pMul (pVar 0) (pVar 1))) := rfl
    have h := cring_norm_eq O.toCRing env _ _ heq
    simp only [evalNorm_pMul, evalNorm_pMerge, evalNorm_pScale, evalNorm_pVar] at h
    exact h
  have hexp2 : O.mul (O.toCRing.sub a b) (O.toCRing.sub a b) =
      O.toCRing.sub (O.add (O.mul a a) (O.mul b b)) (O.toCRing.rZMul 2 (O.mul a b)) := by
    let env : Nat → R := fun | 0 => a | _ => b
    have heq : pMul (pSub (pVar 0) (pVar 1)) (pSub (pVar 0) (pVar 1)) =
               pSub (pMerge (pMul (pVar 0) (pVar 0)) (pMul (pVar 1) (pVar 1)))
                    (pScale 2 (pMul (pVar 0) (pVar 1))) := rfl
    have h := cring_norm_eq O.toCRing env _ _ heq
    simp only [evalNorm_pMul, evalNorm_pSub, evalNorm_pMerge, evalNorm_pScale, evalNorm_pVar] at h
    exact h
  rw [hexp1] at hsq1
  rw [hexp2] at hsq2
  have hb1 : O.le (O.neg (O.add (O.mul a a) (O.mul b b))) (O.toCRing.rZMul 2 (O.mul a b)) := by
    have h := O.add_le_add_left O.zero _ (O.neg (O.add (O.mul a a) (O.mul b b))) hsq1
    rw [O.toCRing.add_zero, ← O.add_assoc, O.toCRing.neg_add, O.zero_add] at h
    exact h
  have hb2 : O.le (O.neg (O.add (O.mul a a) (O.mul b b))) (O.neg (O.toCRing.rZMul 2 (O.mul a b))) :=
    O.neg_le_neg (O.sub_nonneg_iff.mp hsq2)
  rcases Int.le_total 0 e with he | he
  · have hne : (Int.natAbs e : Int) = e := Int.natAbs_of_nonneg he
    rw [hne]
    have hm := O.mul_le_mul_of_nonneg_left (O.ofInt_nonneg e he) hb1
    rw [O.toCRing.mul_neg, O.toCRing.ofInt_mul, O.toCRing.ofInt_mul,
        ← O.toCRing.rZMul_mul_left, Int.mul_comm e 2] at hm
    exact hm
  · have hne : (Int.natAbs e : Int) = -e := by omega
    have hne_nn : 0 ≤ -e := by omega
    rw [hne]
    have hm := O.mul_le_mul_of_nonneg_left (O.ofInt_nonneg (-e) hne_nn) hb2
    rw [O.toCRing.mul_neg, O.toCRing.mul_neg, O.toCRing.ofInt_mul, O.toCRing.ofInt_mul,
        ← O.toCRing.rZMul_mul_left, ← O.toCRing.rZMul_neg (-e * 2)] at hm
    have hze : -(-e * 2) = 2 * e := by omega
    rw [hze] at hm; exact hm

/-- Diagonally-dominant Cholesky positivity over an arbitrary `ORing R`:
    if the scaled residual `E_{ij} = sr² M_{ij} - lcm ∑_k R_{ki} R_{kj}` is symmetric and
    diagonally dominant (`∑_{j≠i} |E_{ij}| ≤ E_{ii}`), then `vᵀ M v ≥ 0` for all `v : Nat → R`. -/
theorem dd_cholesky_quadForm_nonneg {R : Type} (O : ORing R) (n : Nat)
    (M R_mat : List (List Int)) (lcm sr : Int)
    (hlcm : 0 < lcm) (hsr : 0 < sr)
    (hsym : ∀ i j, i < n → j < n → resEntryInt n M R_mat lcm sr i j = resEntryInt n M R_mat lcm sr j i)
    (hdd : ∀ i, i < n →
      sumFinInt n (fun j => if j == i then 0 else (Int.natAbs (resEntryInt n M R_mat lcm sr i j) : Int))
        ≤ resEntryInt n M R_mat lcm sr i i)
    (v : Nat → R) :
    O.le O.zero (quadFormR O.toCRing n M v) := by
  let C := O.toCRing
  let E : Nat → Nat → Int := resEntryInt n M R_mat lcm sr
  have hdecomp : C.rZMul (sr * sr) (quadFormR C n M v) =
      C.add (C.rZMul lcm (C.rSum n (fun k =>
                let s := C.rSum n (fun i => C.rZMul (getMatInt R_mat k i) (v i))
                C.mul s s)))
            (C.rSum n (fun i => C.rSum n (fun j => C.rZMul (E i j) (C.mul (v i) (v j))))) := by
    have hsq_exp : C.rSum n (fun k =>
        let s := C.rSum n (fun i => C.rZMul (getMatInt R_mat k i) (v i))
        C.mul s s) =
        C.rSum n (fun i => C.rSum n (fun j =>
          C.rZMul (sumFinInt n (fun k => getMatInt R_mat k i * getMatInt R_mat k j)) (C.mul (v i) (v j)))) := by
      have h1 : ∀ k, (let s := C.rSum n (fun i => C.rZMul (getMatInt R_mat k i) (v i)); C.mul s s) =
          C.rSum n (fun i => C.rSum n (fun j =>
            C.rZMul (getMatInt R_mat k i * getMatInt R_mat k j) (C.mul (v i) (v j)))) := by
        intro k; dsimp only
        rw [← C.rSum_mul_right]
        apply C.rSum_congr; intro i _
        rw [← C.rSum_mul_left]
        apply C.rSum_congr; intro j _
        exact C.rZMul_mul_rZMul _ _ (v i) (v j)
      rw [C.rSum_congr n _ _ (fun k _ => h1 k), rSum_swap]
      apply C.rSum_congr; intro i _
      rw [rSum_swap]
      apply C.rSum_congr; intro j _
      rw [← C.ofInt_mul, rSum_ofInt, ← C.rSum_mul_right]
      apply C.rSum_congr; intro k _
      exact (C.ofInt_mul _ _).symm
    rw [hsq_exp]
    unfold quadFormR
    rw [← C.ofInt_mul, ← C.rSum_mul_left, ← C.ofInt_mul, ← C.rSum_mul_left, ← C.rSum_add]
    apply C.rSum_congr; intro i _
    rw [← C.rSum_mul_left, ← C.rSum_mul_left, ← C.rSum_add]
    apply C.rSum_congr; intro j _
    rw [C.ofInt_mul, C.ofInt_mul, ← C.rZMul_mul_left, ← C.rZMul_mul_left, ← C.rZMul_add]
    congr 1; dsimp only [E, resEntryInt]; omega
  have hchol_nn : O.le O.zero (C.rZMul lcm (C.rSum n (fun k =>
      let s := C.rSum n (fun i => C.rZMul (getMatInt R_mat k i) (v i))
      C.mul s s))) := by
    rw [← C.ofInt_mul]
    exact O.mul_nonneg _ _ (O.ofInt_nonneg lcm (by omega))
      (rSum_nonneg O n _ (fun k _ => O.sq_nonneg _))
  have hres_nn : O.le O.zero
      (C.rZMul 2 (C.rSum n (fun i => C.rSum n (fun j => C.rZMul (E i j) (C.mul (v i) (v j)))))) := by
    have h2in : C.rZMul 2 (C.rSum n (fun i => C.rSum n (fun j => C.rZMul (E i j) (C.mul (v i) (v j))))) =
        C.rSum n (fun i => C.rSum n (fun j => C.rZMul (2 * E i j) (C.mul (v i) (v j)))) := by
      rw [← C.ofInt_mul, ← C.rSum_mul_left]
      apply C.rSum_congr; intro i _
      rw [← C.rSum_mul_left]
      apply C.rSum_congr; intro j _
      rw [C.ofInt_mul, ← C.rZMul_mul_left]
    rw [h2in]
    let lb : Nat → Nat → R := fun i j =>
      if j == i then C.rZMul (2 * E i i) (C.mul (v i) (v i))
      else C.neg (C.rZMul (Int.natAbs (E i j) : Int) (C.add (C.mul (v i) (v i)) (C.mul (v j) (v j))))
    have hterm_le : ∀ i, i < n → ∀ j, j < n →
        O.le (lb i j) (C.rZMul (2 * E i j) (C.mul (v i) (v j))) := by
      intro i _ j _
      dsimp only [lb]
      by_cases hji : j = i
      · subst hji; simp only [nat_beq_refl, ↓reduceIte]; exact O.le_refl _
      · have hbeq : (j == i) = false := nat_beq_false_of_ne hji
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact two_e_ab_ge_neg_abs O (E i j) (v i) (v j)
    have hsum_le : O.le (C.rSum n (fun i => C.rSum n (fun j => lb i j)))
                        (C.rSum n (fun i => C.rSum n (fun j => C.rZMul (2 * E i j) (C.mul (v i) (v j))))) :=
      rSum_le_rSum O n _ _ (fun i hi => rSum_le_rSum O n _ _ (fun j hj => hterm_le i hi j hj))
    let offA (i j : Nat) : R := if j == i then C.zero else C.neg (C.rZMul (Int.natAbs (E i j) : Int) (C.mul (v i) (v i)))
    let offB (i j : Nat) : R := if j == i then C.zero else C.neg (C.rZMul (Int.natAbs (E i j) : Int) (C.mul (v j) (v j)))
    let diagT (i j : Nat) : R := if j == i then C.rZMul (2 * E i i) (C.mul (v i) (v i)) else C.zero
    have hlb_split : ∀ i j, lb i j = C.add (diagT i j) (C.add (offA i j) (offB i j)) := by
      intro i j; dsimp only [lb, diagT, offA, offB]
      cases hji : (j == i)
      · simp only [Bool.false_eq_true, ↓reduceIte, C.zero_add]
        rw [← C.ofInt_mul, C.left_distrib, C.ofInt_mul, C.ofInt_mul, C.neg_add_distrib]
      · simp only [↓reduceIte, C.add_zero]
    have hlb_eq : C.rSum n (fun i => C.rSum n (fun j => lb i j)) =
        C.rSum n (fun i => C.rZMul (2 * (E i i - sumFinInt n (fun j => if j == i then 0 else (Int.natAbs (E i j) : Int))))
                                   (C.mul (v i) (v i))) := by
      have h1 : C.rSum n (fun i => C.rSum n (fun j => lb i j)) =
          C.add (C.rSum n (fun i => C.rSum n (fun j => diagT i j)))
                (C.add (C.rSum n (fun i => C.rSum n (fun j => offA i j)))
                       (C.rSum n (fun i => C.rSum n (fun j => offB i j)))) := by
        rw [← C.rSum_add, ← C.rSum_add]
        apply C.rSum_congr; intro i _
        rw [← C.rSum_add, ← C.rSum_add]
        apply C.rSum_congr; intro j _
        exact hlb_split i j
      rw [h1]
      have hoffB : C.rSum n (fun i => C.rSum n (fun j => offB i j)) =
          C.rSum n (fun i => C.rSum n (fun j => offA i j)) := by
        rw [rSum_swap]
        apply C.rSum_congr; intro i hi
        apply C.rSum_congr; intro j hj
        dsimp only [offA, offB]
        by_cases hji : j = i
        · subst hji; simp only [nat_beq_refl, ↓reduceIte]
        · have hb1 : (i == j) = false := nat_beq_false_of_ne (Ne.symm hji)
          have hb2 : (j == i) = false := nat_beq_false_of_ne hji
          simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
          dsimp only [E]
          rw [hsym j i hj hi]
      rw [hoffB, ← C.rSum_add, ← C.rSum_add]
      apply C.rSum_congr; intro i hi
      have hdiag_i : C.rSum n (fun j => diagT i j) = C.rZMul (2 * E i i) (C.mul (v i) (v i)) := by
        rw [C.rSum_congr n _ (fun j => if j = i then C.rZMul (2 * E i i) (C.mul (v i) (v i)) else C.zero)
            (fun j _ => by
              dsimp only [diagT]
              by_cases hji : j = i
              · subst hji; simp only [nat_beq_refl, ↓reduceIte]
              · have hb : (j == i) = false := nat_beq_false_of_ne hji
                simp only [hb, hji, Bool.false_eq_true, ↓reduceIte])]
        exact C.rSum_single n i hi _
      have hoff_i : C.rSum n (fun j => offA i j) =
          C.rZMul (-(sumFinInt n (fun j => if j == i then 0 else (Int.natAbs (E i j) : Int)))) (C.mul (v i) (v i)) := by
        rw [C.rZMul_neg, ← C.ofInt_mul, rSum_ofInt, ← C.rSum_mul_right, rSum_neg]
        apply C.rSum_congr; intro j _
        dsimp only [offA]
        cases hji : (j == i)
        · simp only [Bool.false_eq_true, ↓reduceIte, C.ofInt_mul]
        · simp only [↓reduceIte, C.ofInt_mul, C.rZMul_zero, C.neg_zero]
      rw [hdiag_i, hoff_i, ← C.rZMul_add, ← C.rZMul_add]
      congr 1; omega
    have hlb_nn : O.le O.zero (C.rSum n (fun i => C.rSum n (fun j => lb i j))) := by
      rw [hlb_eq]
      apply rSum_nonneg O n _
      intro i hi
      rw [← C.ofInt_mul]
      have hdi := hdd i hi
      dsimp only [E]
      exact O.mul_nonneg _ _ (O.ofInt_nonneg _ (by omega)) (O.sq_nonneg _)
    exact O.le_trans _ _ _ hlb_nn hsum_le
  have h2sr_nn : O.le O.zero (O.mul (C.ofInt (2 * (sr * sr))) (quadFormR C n M v)) := by
    rw [C.ofInt_mul, C.rZMul_mul_left, hdecomp, ← C.ofInt_mul, C.left_distrib, C.ofInt_mul, C.ofInt_mul]
    exact O.add_nonneg
      (by rw [← C.ofInt_mul]; exact O.mul_nonneg _ _ (O.ofInt_nonneg 2 (by decide)) hchol_nn)
      hres_nn
  have h2sr_pos : 0 < 2 * (sr * sr) := by
    have hsr2 : 0 < sr * sr := Int.mul_pos hsr hsr
    omega
  exact O.nonneg_of_pos_mul_nonneg (O.ofInt_pos _ h2sr_pos) h2sr_nn

/-- Spherical-Harmonic Kernel Double-Sum PSD Lifting Over any `ORing R`:
    For any finite list `Y : List α`, any vector feature map `Ψ : α → Nat → R` of dimension `d`,
    any polynomial feature map `φ : α → Nat → R` of dimension `n`, and any integer matrix `M`
    whose quadratic form is `≥ 0` on `R^n` (e.g. certified by `dd_cholesky_quadForm_nonneg`):
    `∑_{y₁ ∈ Y} ∑_{y₂ ∈ Y} (∑_{c<d} Ψ(y₁)_c Ψ(y₂)_c) · (∑_{a,b<n} M_{ab} φ(y₁)_a φ(y₂)_b) ≥ 0`. -/
theorem psd_kernel_double_sum_nonneg {R α : Type} (O : ORing R) (d n : Nat)
    (M : List (List Int))
    (hM : ∀ v : Nat → R, O.le O.zero (quadFormR O.toCRing n M v))
    (Ψ : α → Nat → R) (φ : α → Nat → R) (Y : List α) :
    let C := O.toCRing
    O.le O.zero
      (C.rSumL (fun y1 => C.rSumL (fun y2 =>
        C.mul (C.rSum d (fun c => C.mul (Ψ y1 c) (Ψ y2 c)))
              (C.rSum n (fun a => C.rSum n (fun b => C.rZMul (getMatInt M a b) (C.mul (φ y1 a) (φ y2 b)))))) Y) Y) := by
  let C := O.toCRing
  have hswapL_sum : ∀ {β : Type} (m : Nat) (L : List β) (g : β → Nat → R),
      C.rSumL (fun y => C.rSum m (fun k => g y k)) L = C.rSum m (fun k => C.rSumL (fun y => g y k) L) := by
    intro β m L g
    induction L with
    | nil => exact (C.rSum_zero m).symm
    | cons y ys ih =>
      show C.add (C.rSum m (fun k => g y k)) (C.rSumL (fun y => C.rSum m (fun k => g y k)) ys) =
           C.rSum m (fun k => C.add (g y k) (C.rSumL (fun y => g y k) ys))
      rw [ih, C.rSum_add]
  have hrew :
      C.rSumL (fun y1 => C.rSumL (fun y2 =>
        C.mul (C.rSum d (fun c => C.mul (Ψ y1 c) (Ψ y2 c)))
              (C.rSum n (fun a => C.rSum n (fun b => C.rZMul (getMatInt M a b) (C.mul (φ y1 a) (φ y2 b)))))) Y) Y =
      C.rSum d (fun c => quadFormR C n M (fun a => C.rSumL (fun y => C.mul (Ψ y c) (φ y a)) Y)) := by
    have hinner : ∀ y1 y2,
        C.mul (C.rSum d (fun c => C.mul (Ψ y1 c) (Ψ y2 c)))
              (C.rSum n (fun a => C.rSum n (fun b => C.rZMul (getMatInt M a b) (C.mul (φ y1 a) (φ y2 b))))) =
        C.rSum d (fun c => C.rSum n (fun a => C.rSum n (fun b =>
          C.rZMul (getMatInt M a b) (C.mul (C.mul (Ψ y1 c) (φ y1 a)) (C.mul (Ψ y2 c) (φ y2 b)))))) := by
      intro y1 y2
      rw [← C.rSum_mul_right]
      apply C.rSum_congr; intro c _
      rw [← C.rSum_mul_left]
      apply C.rSum_congr; intro a _
      rw [← C.rSum_mul_left]
      apply C.rSum_congr; intro b _
      rw [C.rZMul_mul_assoc_right]
      congr 1
      let env : Nat → R := fun | 0 => Ψ y1 c | 1 => Ψ y2 c | 2 => φ y1 a | _ => φ y2 b
      have heq : pMul (pMul (pVar 0) (pVar 1)) (pMul (pVar 2) (pVar 3)) =
                 pMul (pMul (pVar 0) (pVar 2)) (pMul (pVar 1) (pVar 3)) := rfl
      have h := cring_norm_eq C env _ _ heq
      simp only [evalNorm_pMul, evalNorm_pVar] at h; exact h
    rw [C.rSumL_congr _ _ Y (fun y1 _ => C.rSumL_congr _ _ Y (fun y2 _ => hinner y1 y2))]
    rw [C.rSumL_congr _ _ Y (fun y1 _ => hswapL_sum d Y _), hswapL_sum d Y _]
    apply C.rSum_congr; intro c _
    rw [C.rSumL_congr _ _ Y (fun y1 _ => hswapL_sum n Y _), hswapL_sum n Y _]
    unfold quadFormR
    apply C.rSum_congr; intro a _
    rw [C.rSumL_congr _ _ Y (fun y1 _ => hswapL_sum n Y _), hswapL_sum n Y _]
    apply C.rSum_congr; intro b _
    rw [← C.ofInt_mul, ← C.rSumL_mul_right, ← C.rSumL_mul_left]
    apply C.rSumL_congr; intro y1 _
    rw [← C.rSumL_mul_left, ← C.rSumL_mul_left]
    apply C.rSumL_congr; intro y2 _
    rw [C.ofInt_mul, C.mul_assoc]
  dsimp only
  rw [hrew]
  exact rSum_nonneg O d _ (fun c _ => hM _)

/-- Degree-2 traceless symmetric `4×4` tensor harmonic on `x⊥` over any `CRing R`:
    `A₄(x, y)_{ab} = 3 w_a w_b - ⟨w, w⟩ (δ_{ab} - x_a x_b)` where `w = projOrtho x y`. -/
def tensorA4 {R : Type} (C : CRing R) (x y : Fin 4 → R) (a b : Fin 4) : R :=
  let w := projOrtho C x y
  let delta := if a = b then C.one else C.zero
  let P := C.sub delta (C.mul (x a) (x b))
  C.sub (C.rZMul 3 (C.mul (w a) (w b))) (C.mul (dot4 C w w) P)

/-- Frobenius inner product of two `4×4` matrices over any `CRing R`. -/
def frob4 {R : Type} (C : CRing R) (A B : Fin 4 → Fin 4 → R) : R :=
  C.add (C.add (dot4 C (A 0) (B 0)) (dot4 C (A 1) (B 1)))
        (C.add (dot4 C (A 2) (B 2)) (dot4 C (A 3) (B 3)))

private theorem frob4_ww_ww {R : Type} (C : CRing R) (w1 w2 : Fin 4 → R) :
    frob4 C (fun a b => C.mul (w1 a) (w1 b)) (fun a b => C.mul (w2 a) (w2 b)) =
      C.mul (dot4 C w1 w2) (dot4 C w1 w2) := by
  unfold frob4 dot4
  let env : Nat → R := fun
    | 0 => w1 0 | 1 => w1 1 | 2 => w1 2 | 3 => w1 3
    | 4 => w2 0 | 5 => w2 1 | 6 => w2 2 | _ => w2 3
  let row (a : Nat) :=
    pMerge (pMerge (pMul (pMul (pVar a) (pVar 0)) (pMul (pVar (a + 4)) (pVar 4)))
                   (pMul (pMul (pVar a) (pVar 1)) (pMul (pVar (a + 4)) (pVar 5))))
           (pMerge (pMul (pMul (pVar a) (pVar 2)) (pMul (pVar (a + 4)) (pVar 6)))
                   (pMul (pMul (pVar a) (pVar 3)) (pMul (pVar (a + 4)) (pVar 7))))
  let pL := pMerge (pMerge (row 0) (row 1)) (pMerge (row 2) (row 3))
  let d := pMerge (pMerge (pMul (pVar 0) (pVar 4)) (pMul (pVar 1) (pVar 5)))
                  (pMerge (pMul (pVar 2) (pVar 6)) (pMul (pVar 3) (pVar 7)))
  let pR := pMul d d
  have heq : pL = pR := rfl
  have h := cring_norm_eq C env pL pR heq
  dsimp only [pL, pR, row, d] at h
  simp only [evalNorm_pMerge, evalNorm_pMul, evalNorm_pVar] at h
  exact h

private def frob4_ww_P_LHS : NormPoly :=
  let cell (a b : Nat) :=
    pMul (pMul (pVar (a + 4)) (pVar (b + 4)))
         (pSub (if a == b then pConst 1 else pConst 0) (pMul (pVar a) (pVar b)))
  let row (a : Nat) := pMerge (pMerge (cell a 0) (cell a 1)) (pMerge (cell a 2) (cell a 3))
  pMerge (pMerge (row 0) (row 1)) (pMerge (row 2) (row 3))

private def frob4_ww_P_RHS : NormPoly :=
  let ww := pMerge (pMerge (pMul (pVar 4) (pVar 4)) (pMul (pVar 5) (pVar 5)))
                   (pMerge (pMul (pVar 6) (pVar 6)) (pMul (pVar 7) (pVar 7)))
  let xw := pMerge (pMerge (pMul (pVar 0) (pVar 4)) (pMul (pVar 1) (pVar 5)))
                   (pMerge (pMul (pVar 2) (pVar 6)) (pMul (pVar 3) (pVar 7)))
  pSub ww (pMul xw xw)

private theorem frob4_ww_P_norm_eq : frob4_ww_P_LHS = frob4_ww_P_RHS := rfl

private theorem frob4_ww_P {R : Type} (C : CRing R) (x w : Fin 4 → R)
    (hxw : dot4 C x w = C.zero) :
    frob4 C (fun a b => C.mul (w a) (w b)) (fun a b => C.sub (if a = b then C.one else C.zero) (C.mul (x a) (x b))) =
      dot4 C w w := by
  have h1 : frob4 C (fun a b => C.mul (w a) (w b))
      (fun a b => C.sub (if a = b then C.one else C.zero) (C.mul (x a) (x b))) =
      C.sub (dot4 C w w) (C.mul (dot4 C x w) (dot4 C x w)) := by
    let env : Nat → R := fun
      | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => x 3
      | 4 => w 0 | 5 => w 1 | 6 => w 2 | _ => w 3
    have h := cring_norm_eq C env frob4_ww_P_LHS frob4_ww_P_RHS frob4_ww_P_norm_eq
    unfold frob4_ww_P_LHS frob4_ww_P_RHS at h
    simp only [nat_beq_refl, show (0 == 1) = false by decide, show (0 == 2) = false by decide,
      show (0 == 3) = false by decide, show (1 == 0) = false by decide, show (1 == 2) = false by decide,
      show (1 == 3) = false by decide, show (2 == 0) = false by decide, show (2 == 1) = false by decide,
      show (2 == 3) = false by decide, show (3 == 0) = false by decide, show (3 == 1) = false by decide,
      show (3 == 2) = false by decide, ↓reduceIte, Bool.false_eq_true,
      evalNorm_pMerge, evalNorm_pMul, evalNorm_pSub, evalNorm_pConst, evalNorm_pVar] at h
    have h1c : C.ofInt 1 = C.one := C.rZMul_one C.one
    have h0c : C.ofInt 0 = C.zero := rfl
    rw [h1c, h0c] at h
    exact h
  rw [h1, hxw, C.zero_mul, C.sub_zero]

private def frob4_P_P_LHS : NormPoly :=
  let cell (a b : Nat) :=
    let p := pSub (if a == b then pConst 1 else pConst 0) (pMul (pVar a) (pVar b))
    pMul p p
  let row (a : Nat) := pMerge (pMerge (cell a 0) (cell a 1)) (pMerge (cell a 2) (cell a 3))
  pMerge (pMerge (row 0) (row 1)) (pMerge (row 2) (row 3))

private def frob4_P_P_RHS : NormPoly :=
  let xx := pMerge (pMerge (pMul (pVar 0) (pVar 0)) (pMul (pVar 1) (pVar 1)))
                   (pMerge (pMul (pVar 2) (pVar 2)) (pMul (pVar 3) (pVar 3)))
  pMerge (pSub (pConst 4) (pScale 2 xx)) (pMul xx xx)

private theorem frob4_P_P_norm_eq : frob4_P_P_LHS = frob4_P_P_RHS := rfl

private theorem frob4_P_P {R : Type} (C : CRing R) (x : Fin 4 → R) (hx : dot4 C x x = C.one) :
    frob4 C (fun a b => C.sub (if a = b then C.one else C.zero) (C.mul (x a) (x b)))
            (fun a b => C.sub (if a = b then C.one else C.zero) (C.mul (x a) (x b))) =
      C.ofInt 3 := by
  have h1 : frob4 C (fun a b => C.sub (if a = b then C.one else C.zero) (C.mul (x a) (x b)))
      (fun a b => C.sub (if a = b then C.one else C.zero) (C.mul (x a) (x b))) =
      C.add (C.sub (C.ofInt 4) (C.rZMul 2 (dot4 C x x))) (C.mul (dot4 C x x) (dot4 C x x)) := by
    let env : Nat → R := fun | 0 => x 0 | 1 => x 1 | 2 => x 2 | _ => x 3
    have h := cring_norm_eq C env frob4_P_P_LHS frob4_P_P_RHS frob4_P_P_norm_eq
    unfold frob4_P_P_LHS frob4_P_P_RHS at h
    simp only [nat_beq_refl, show (0 == 1) = false by decide, show (0 == 2) = false by decide,
      show (0 == 3) = false by decide, show (1 == 0) = false by decide, show (1 == 2) = false by decide,
      show (1 == 3) = false by decide, show (2 == 0) = false by decide, show (2 == 1) = false by decide,
      show (2 == 3) = false by decide, show (3 == 0) = false by decide, show (3 == 1) = false by decide,
      show (3 == 2) = false by decide, ↓reduceIte, Bool.false_eq_true,
      evalNorm_pMerge, evalNorm_pMul, evalNorm_pSub, evalNorm_pScale, evalNorm_pConst, evalNorm_pVar] at h
    have h1c : C.ofInt 1 = C.one := C.rZMul_one C.one
    have h0c : C.ofInt 0 = C.zero := rfl
    rw [h1c, h0c] at h
    exact h
  rw [h1, hx, C.one_mul]
  unfold CRing.sub CRing.ofInt
  rw [← C.rZMul_neg, ← C.rZMul_add]
  have h42 : (4 + -2 : Int) = 2 := by decide
  rw [h42]
  rfl

/-- Exact `S²` Degree-2 Spherical Harmonic Identity Over any `CRing R`:
    For any unit vector `x ∈ S³(R)` and any `y₁, y₂ ∈ R⁴`, with `wᵢ = projOrtho x yᵢ`:
    `frob4 (tensorA4 x y₁) (tensorA4 x y₂) = 3 (3 ⟨w₁, w₂⟩² - ⟨w₁, w₁⟩ ⟨w₂, w₂⟩)`.
    (Certifies the `k = 2` harmonic kernel `P₂` over every commutative ring `CRing R`) -/
theorem frob4_tensorA4_eq_P2 {R : Type} (C : CRing R) (x y1 y2 : Fin 4 → R)
    (hx : dot4 C x x = C.one) :
    let w1 := projOrtho C x y1
    let w2 := projOrtho C x y2
    frob4 C (tensorA4 C x y1) (tensorA4 C x y2) =
      C.rZMul 3 (C.sub (C.rZMul 3 (C.mul (dot4 C w1 w2) (dot4 C w1 w2)))
                       (C.mul (dot4 C w1 w1) (dot4 C w2 w2))) := by
  let w1 := projOrtho C x y1
  let w2 := projOrtho C x y2
  let P : Fin 4 → Fin 4 → R := fun a b => C.sub (if a = b then C.one else C.zero) (C.mul (x a) (x b))
  let W1 : Fin 4 → Fin 4 → R := fun a b => C.mul (w1 a) (w1 b)
  let W2 : Fin 4 → Fin 4 → R := fun a b => C.mul (w2 a) (w2 b)
  let n1 := dot4 C w1 w1
  let n2 := dot4 C w2 w2
  have hf_sub_l : ∀ A1 A2 B, frob4 C (fun a b => C.sub (A1 a b) (A2 a b)) B =
      C.sub (frob4 C A1 B) (frob4 C A2 B) := by
    intro A1 A2 B; unfold frob4
    have hrow : ∀ r, dot4 C (fun b => C.sub (A1 r b) (A2 r b)) (B r) =
        C.sub (dot4 C (A1 r) (B r)) (dot4 C (A2 r) (B r)) := fun r => dot4_sub_left C (A1 r) (A2 r) (B r)
    rw [hrow 0, hrow 1, hrow 2, hrow 3]
    let env : Nat → R := fun
      | 0 => dot4 C (A1 0) (B 0) | 1 => dot4 C (A2 0) (B 0)
      | 2 => dot4 C (A1 1) (B 1) | 3 => dot4 C (A2 1) (B 1)
      | 4 => dot4 C (A1 2) (B 2) | 5 => dot4 C (A2 2) (B 2)
      | 6 => dot4 C (A1 3) (B 3) | _ => dot4 C (A2 3) (B 3)
    have heq :
        pMerge (pMerge (pSub (pVar 0) (pVar 1)) (pSub (pVar 2) (pVar 3)))
               (pMerge (pSub (pVar 4) (pVar 5)) (pSub (pVar 6) (pVar 7))) =
        pSub (pMerge (pMerge (pVar 0) (pVar 2)) (pMerge (pVar 4) (pVar 6)))
             (pMerge (pMerge (pVar 1) (pVar 3)) (pMerge (pVar 5) (pVar 7))) := rfl
    have h := cring_norm_eq C env _ _ heq
    simp only [evalNorm_pMerge, evalNorm_pSub, evalNorm_pVar] at h; exact h
  have hf_comm : ∀ A B, frob4 C A B = frob4 C B A := fun A B => by
    unfold frob4; rw [dot4_comm C (A 0), dot4_comm C (A 1), dot4_comm C (A 2), dot4_comm C (A 3)]
  have hf_sub_r : ∀ A B1 B2, frob4 C A (fun a b => C.sub (B1 a b) (B2 a b)) =
      C.sub (frob4 C A B1) (frob4 C A B2) := fun A B1 B2 => by
    rw [hf_comm, hf_sub_l, hf_comm B1 A, hf_comm B2 A]
  have hf_scale_l : ∀ c A B, frob4 C (fun a b => C.mul c (A a b)) B = C.mul c (frob4 C A B) := by
    intro c A B; unfold frob4
    have hrow : ∀ r, dot4 C (fun b => C.mul c (A r b)) (B r) = C.mul c (dot4 C (A r) (B r)) :=
      fun r => dot4_scale_left C c (A r) (B r)
    rw [hrow 0, hrow 1, hrow 2, hrow 3, C.left_distrib, C.left_distrib, C.left_distrib]
  have hf_scale_r : ∀ c A B, frob4 C A (fun a b => C.mul c (B a b)) = C.mul c (frob4 C A B) :=
    fun c A B => by rw [hf_comm, hf_scale_l, hf_comm]
  have hA1 : tensorA4 C x y1 = fun a b => C.sub (C.mul (C.ofInt 3) (W1 a b)) (C.mul n1 (P a b)) := by
    funext a b; unfold tensorA4; rw [C.ofInt_mul]
  have hA2 : tensorA4 C x y2 = fun a b => C.sub (C.mul (C.ofInt 3) (W2 a b)) (C.mul n2 (P a b)) := by
    funext a b; unfold tensorA4; rw [C.ofInt_mul]
  dsimp only
  rw [hA1, hA2, hf_sub_l, hf_sub_r, hf_sub_r,
      hf_scale_l, hf_scale_r, hf_scale_l, hf_scale_r, hf_scale_l, hf_scale_r, hf_scale_l, hf_scale_r]
  rw [frob4_ww_ww C w1 w2,
      frob4_ww_P C x w1 (dot4_projOrtho_self_eq_zero C x y1 hx),
      hf_comm P W2, frob4_ww_P C x w2 (dot4_projOrtho_self_eq_zero C x y2 hx),
      frob4_P_P C x hx]
  let env : Nat → R := fun | 0 => C.mul (dot4 C w1 w2) (dot4 C w1 w2) | 1 => n1 | _ => n2
  have heq :
      pSub (pSub (pScale 3 (pScale 3 (pVar 0))) (pScale 3 (pMul (pVar 2) (pVar 1))))
           (pSub (pMul (pVar 1) (pScale 3 (pVar 2))) (pMul (pVar 1) (pMul (pVar 2) (pConst 3)))) =
      pScale 3 (pSub (pScale 3 (pVar 0)) (pMul (pVar 1) (pVar 2))) := rfl
  have h := cring_norm_eq C env _ _ heq
  simp only [evalNorm_pSub, evalNorm_pScale, evalNorm_pMul, evalNorm_pConst, evalNorm_pVar] at h
  simp only [C.ofInt_mul]
  exact h


-- ============================================================================
-- Section 1: Decidable DD-Cholesky Verifier & Lifting to any `ORing R`
-- ============================================================================

def checkDD (n : Nat) (M R_mat : List (List Int)) (lcm sr : Int) : Bool :=
  decide (0 < lcm) && decide (0 < sr) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      decide (resEntryInt n M R_mat lcm sr i j = resEntryInt n M R_mat lcm sr j i))) &&
  (List.range n).all (fun i =>
    decide (sumFinInt n (fun j => if j == i then 0 else (Int.natAbs (resEntryInt n M R_mat lcm sr i j) : Int))
            ≤ resEntryInt n M R_mat lcm sr i i))

theorem quadFormR_nonneg_of_checkDD {R : Type} (O : ORing R) (n : Nat)
    (M R_mat : List (List Int)) (lcm sr : Int)
    (hchk : checkDD n M R_mat lcm sr = true) (v : Nat → R) :
    O.le O.zero (quadFormR O.toCRing n M v) := by
  unfold checkDD at hchk
  have h1 := Bool.and_eq_true _ _ |>.mp hchk
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have h3 := Bool.and_eq_true _ _ |>.mp h2.1
  have hlcm : 0 < lcm := of_decide_eq_true h3.1
  have hsr : 0 < sr := of_decide_eq_true h3.2
  have hsym : ∀ i j, i < n → j < n → resEntryInt n M R_mat lcm sr i j = resEntryInt n M R_mat lcm sr j i := by
    intro i j hi hj
    have ha := List.all_eq_true.mp h2.2 i (List.mem_range.mpr hi)
    have hb := List.all_eq_true.mp ha j (List.mem_range.mpr hj)
    exact of_decide_eq_true hb
  have hdd : ∀ i, i < n →
      sumFinInt n (fun j => if j == i then 0 else (Int.natAbs (resEntryInt n M R_mat lcm sr i j) : Int))
        ≤ resEntryInt n M R_mat lcm sr i i := by
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp h1.2 i (List.mem_range.mpr hi))
  exact dd_cholesky_quadForm_nonneg O n M R_mat lcm sr hlcm hsr hsym hdd v

private theorem dd_M0 : checkDD 5 M_M0 R_M0 lcm_M0 sr_M0 = true := by decide +kernel
private theorem dd_M1 : checkDD 4 M_M1 R_M1 lcm_M1 sr_M1 = true := by decide +kernel
private theorem dd_M2 : checkDD 3 M_M2 R_M2 lcm_M2 sr_M2 = true := by decide +kernel
private theorem dd_Sd0 : checkDD 6 M_Sd0 R_Sd0 lcm_Sd0 sr_Sd0 = true := by decide +kernel
private theorem dd_Sd1 : checkDD 5 M_Sd1 R_Sd1 lcm_Sd1 sr_Sd1 = true := by decide +kernel
private theorem dd_one : checkDD 20 M_one R_one lcm_one sr_one = true := by decide +kernel
private theorem dd_half : checkDD 9 M_half R_half lcm_half sr_half = true := by decide +kernel
private theorem dd_gram : checkDD 5 M_gram R_gram lcm_gram sr_gram = true := by decide +kernel
private theorem dd_x1sq : checkDD 10 M_x1sq R_x1sq lcm_x1sq sr_x1sq = true := by decide +kernel

theorem pd_M0_oring {R : Type} (O : ORing R) (v : Nat → R) : O.le O.zero (quadFormR O.toCRing 5 M_M0 v) :=
  quadFormR_nonneg_of_checkDD O 5 M_M0 R_M0 lcm_M0 sr_M0 dd_M0 v
theorem pd_M1_oring {R : Type} (O : ORing R) (v : Nat → R) : O.le O.zero (quadFormR O.toCRing 4 M_M1 v) :=
  quadFormR_nonneg_of_checkDD O 4 M_M1 R_M1 lcm_M1 sr_M1 dd_M1 v
theorem pd_M2_oring {R : Type} (O : ORing R) (v : Nat → R) : O.le O.zero (quadFormR O.toCRing 3 M_M2 v) :=
  quadFormR_nonneg_of_checkDD O 3 M_M2 R_M2 lcm_M2 sr_M2 dd_M2 v
theorem pd_Sd0_oring {R : Type} (O : ORing R) (v : Nat → R) : O.le O.zero (quadFormR O.toCRing 6 M_Sd0 v) :=
  quadFormR_nonneg_of_checkDD O 6 M_Sd0 R_Sd0 lcm_Sd0 sr_Sd0 dd_Sd0 v
theorem pd_Sd1_oring {R : Type} (O : ORing R) (v : Nat → R) : O.le O.zero (quadFormR O.toCRing 5 M_Sd1 v) :=
  quadFormR_nonneg_of_checkDD O 5 M_Sd1 R_Sd1 lcm_Sd1 sr_Sd1 dd_Sd1 v
theorem pd_one_oring {R : Type} (O : ORing R) (v : Nat → R) : O.le O.zero (quadFormR O.toCRing 20 M_one v) :=
  quadFormR_nonneg_of_checkDD O 20 M_one R_one lcm_one sr_one dd_one v
theorem pd_half_oring {R : Type} (O : ORing R) (v : Nat → R) : O.le O.zero (quadFormR O.toCRing 9 M_half v) :=
  quadFormR_nonneg_of_checkDD O 9 M_half R_half lcm_half sr_half dd_half v
theorem pd_gram_oring {R : Type} (O : ORing R) (v : Nat → R) : O.le O.zero (quadFormR O.toCRing 5 M_gram v) :=
  quadFormR_nonneg_of_checkDD O 5 M_gram R_gram lcm_gram sr_gram dd_gram v
theorem pd_x1sq_oring {R : Type} (O : ORing R) (v : Nat → R) : O.le O.zero (quadFormR O.toCRing 10 M_x1sq v) :=
  quadFormR_nonneg_of_checkDD O 10 M_x1sq R_x1sq lcm_x1sq sr_x1sq dd_x1sq v

private theorem getMat_M0_sub (a b : Nat) (ha : a < 4) (hb : b < 4) :
    getMatInt M_M0_sub a b = getMatInt M_M0 (a + 1) (b + 1) := by
  have h : (List.range 4).all (fun i => (List.range 4).all (fun j =>
      decide (getMatInt M_M0_sub i j = getMatInt M_M0 (i + 1) (j + 1)))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))

private theorem getMat_M0_sym0 (a : Nat) (ha : a < 4) :
    getMatInt M_M0 (a + 1) 0 = getMatInt M_M0 0 (a + 1) := by
  have h : (List.range 4).all (fun i => decide (getMatInt M_M0 (i + 1) 0 = getMatInt M_M0 0 (i + 1))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_range.mpr ha))

-- ============================================================================
-- Section 2: Sparse 3-Variable Polynomial Engine Over any `CRing R`
-- ============================================================================

abbrev Poly3 := List (Nat × Nat × Nat × Int)

def monom3R {R : Type} (C : CRing R) (u1 u2 v : R) (a b c : Nat) : R :=
  C.mul (C.rPow u1 a) (C.mul (C.rPow u2 b) (C.rPow v c))

def evalP3R {R : Type} (C : CRing R) (u1 u2 v : R) : Poly3 → R
  | [] => C.zero
  | (a, b, c, k) :: rest => C.add (C.rZMul k (monom3R C u1 u2 v a b c)) (evalP3R C u1 u2 v rest)

theorem evalP3R_append {R : Type} (C : CRing R) (u1 u2 v : R) :
    ∀ p q : Poly3, evalP3R C u1 u2 v (p ++ q) = C.add (evalP3R C u1 u2 v p) (evalP3R C u1 u2 v q)
  | [], q => by show evalP3R C u1 u2 v q = C.add C.zero (evalP3R C u1 u2 v q); exact (C.zero_add _).symm
  | (a, b, c, k) :: rest, q => by
    show C.add (C.rZMul k (monom3R C u1 u2 v a b c)) (evalP3R C u1 u2 v (rest ++ q)) =
         C.add (C.add (C.rZMul k (monom3R C u1 u2 v a b c)) (evalP3R C u1 u2 v rest)) (evalP3R C u1 u2 v q)
    rw [evalP3R_append C u1 u2 v rest q, C.add_assoc]

def scaleP3 (s : Int) : Poly3 → Poly3
  | [] => []
  | (a, b, c, k) :: rest => (a, b, c, s * k) :: scaleP3 s rest

theorem evalP3R_scale {R : Type} (C : CRing R) (u1 u2 v : R) (s : Int) :
    ∀ p : Poly3, evalP3R C u1 u2 v (scaleP3 s p) = C.rZMul s (evalP3R C u1 u2 v p)
  | [] => (C.rZMul_of_zero s).symm
  | (a, b, c, k) :: rest => by
    show C.add (C.rZMul (s * k) (monom3R C u1 u2 v a b c)) (evalP3R C u1 u2 v (scaleP3 s rest)) =
         C.rZMul s (C.add (C.rZMul k (monom3R C u1 u2 v a b c)) (evalP3R C u1 u2 v rest))
    rw [evalP3R_scale C u1 u2 v s rest, C.rZMul_mul_left,
        ← C.ofInt_mul s (C.rZMul k _), ← C.ofInt_mul s (evalP3R _ _ _ _ rest),
        ← C.left_distrib, C.ofInt_mul]

def swapP3 : Poly3 → Poly3
  | [] => []
  | (a, b, c, k) :: rest => (b, a, c, k) :: swapP3 rest

theorem evalP3R_swap {R : Type} (C : CRing R) (u1 u2 v : R) :
    ∀ p : Poly3, evalP3R C u1 u2 v (swapP3 p) = evalP3R C u2 u1 v p
  | [] => rfl
  | (a, b, c, k) :: rest => by
    show C.add (C.rZMul k (monom3R C u1 u2 v b a c)) (evalP3R C u1 u2 v (swapP3 rest)) =
         C.add (C.rZMul k (monom3R C u2 u1 v a b c)) (evalP3R C u2 u1 v rest)
    rw [evalP3R_swap C u1 u2 v rest]
    congr 1; congr 1
    unfold monom3R
    rw [← C.mul_assoc, C.mul_comm (C.rPow u1 b), C.mul_assoc]

/-- Pure `Nat` lexicographic comparison on triples (zero `Ord` / zero `Classical.choice`). -/
def cmpTriple (a1 b1 c1 a2 b2 c2 : Nat) : Ordering :=
  if a1 < a2 then .lt else if a2 < a1 then .gt
  else if b1 < b2 then .lt else if b2 < b1 then .gt
  else if c1 < c2 then .lt else if c2 < c1 then .gt
  else .eq

private theorem eq_of_cmpTriple_eq {a1 b1 c1 a2 b2 c2 : Nat}
    (h : cmpTriple a1 b1 c1 a2 b2 c2 = .eq) : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  unfold cmpTriple at h
  by_cases ha1 : a1 < a2
  · simp only [ha1, ↓reduceIte] at h; cases h
  · by_cases ha2 : a2 < a1
    · simp only [ha1, ha2, ↓reduceIte] at h; cases h
    · by_cases hb1 : b1 < b2
      · simp only [ha1, ha2, hb1, ↓reduceIte] at h; cases h
      · by_cases hb2 : b2 < b1
        · simp only [ha1, ha2, hb1, hb2, ↓reduceIte] at h; cases h
        · by_cases hc1 : c1 < c2
          · simp only [ha1, ha2, hb1, hb2, hc1, ↓reduceIte] at h; cases h
          · by_cases hc2 : c2 < c1
            · simp only [ha1, ha2, hb1, hb2, hc1, hc2, ↓reduceIte] at h; cases h
            · exact ⟨by omega, by omega, by omega⟩

def insertP3 (a b c : Nat) (k : Int) : Poly3 → Poly3
  | [] => if k == 0 then [] else [(a, b, c, k)]
  | (a', b', c', k') :: rest =>
    match cmpTriple a b c a' b' c' with
    | .lt => if k == 0 then (a', b', c', k') :: rest else (a, b, c, k) :: (a', b', c', k') :: rest
    | .eq =>
      let s := k + k'
      if s == 0 then rest else (a', b', c', s) :: rest
    | .gt => (a', b', c', k') :: insertP3 a b c k rest

private theorem int_eq_zero_of_beq {k : Int} (h : (k == 0) = true) : k = 0 :=
  of_decide_eq_true h

theorem evalP3R_insert {R : Type} (C : CRing R) (u1 u2 v : R) (a b c : Nat) (k : Int) :
    ∀ p : Poly3, evalP3R C u1 u2 v (insertP3 a b c k p) =
      C.add (C.rZMul k (monom3R C u1 u2 v a b c)) (evalP3R C u1 u2 v p)
  | [] => by
    unfold insertP3
    cases hk : (k == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte, int_eq_zero_of_beq hk, C.rZMul_zero]
      show C.zero = C.add C.zero C.zero; exact (C.zero_add C.zero).symm
  | (a', b', c', k') :: rest => by
    unfold insertP3
    cases hcmp : cmpTriple a b c a' b' c' with
    | lt =>
      cases hk : (k == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [↓reduceIte, int_eq_zero_of_beq hk, C.rZMul_zero, C.zero_add]
    | eq =>
      have ⟨ea, eb, ec⟩ := eq_of_cmpTriple_eq hcmp
      subst ea; subst eb; subst ec
      dsimp only
      cases hs : (k + k' == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        show C.add (C.rZMul (k + k') (monom3R C u1 u2 v a b c)) (evalP3R C u1 u2 v rest) =
             C.add (C.rZMul k (monom3R C u1 u2 v a b c))
                   (C.add (C.rZMul k' (monom3R C u1 u2 v a b c)) (evalP3R C u1 u2 v rest))
        rw [C.rZMul_add, C.add_assoc]
      · simp only [↓reduceIte]
        have hs0 : k + k' = 0 := int_eq_zero_of_beq hs
        show evalP3R C u1 u2 v rest =
             C.add (C.rZMul k (monom3R C u1 u2 v a b c))
                   (C.add (C.rZMul k' (monom3R C u1 u2 v a b c)) (evalP3R C u1 u2 v rest))
        rw [← C.add_assoc, ← C.rZMul_add, hs0, C.rZMul_zero, C.zero_add]
    | gt =>
      show C.add (C.rZMul k' (monom3R C u1 u2 v a' b' c')) (evalP3R C u1 u2 v (insertP3 a b c k rest)) =
           C.add (C.rZMul k (monom3R C u1 u2 v a b c))
                 (C.add (C.rZMul k' (monom3R C u1 u2 v a' b' c')) (evalP3R C u1 u2 v rest))
      rw [evalP3R_insert C u1 u2 v a b c k rest, ← C.add_assoc, C.add_comm (C.rZMul k' _), C.add_assoc]

def normP3Aux : Poly3 → Poly3 → Poly3
  | [], acc => acc
  | (a, b, c, k) :: rest, acc => normP3Aux rest (insertP3 a b c k acc)

def normP3 (p : Poly3) : Poly3 := normP3Aux p []

private theorem evalP3R_normAux {R : Type} (C : CRing R) (u1 u2 v : R) :
    ∀ p acc : Poly3, evalP3R C u1 u2 v (normP3Aux p acc) =
      C.add (evalP3R C u1 u2 v p) (evalP3R C u1 u2 v acc)
  | [], acc => by unfold normP3Aux; exact (C.zero_add _).symm
  | (a, b, c, k) :: rest, acc => by
    unfold normP3Aux
    rw [evalP3R_normAux C u1 u2 v rest (insertP3 a b c k acc), evalP3R_insert]
    show C.add (evalP3R C u1 u2 v rest) (C.add (C.rZMul k (monom3R C u1 u2 v a b c)) (evalP3R C u1 u2 v acc)) =
         C.add (C.add (C.rZMul k (monom3R C u1 u2 v a b c)) (evalP3R C u1 u2 v rest)) (evalP3R C u1 u2 v acc)
    rw [← C.add_assoc, C.add_comm (evalP3R C u1 u2 v rest), C.add_assoc]

theorem evalP3R_norm {R : Type} (C : CRing R) (u1 u2 v : R) (p : Poly3) :
    evalP3R C u1 u2 v (normP3 p) = evalP3R C u1 u2 v p := by
  unfold normP3
  rw [evalP3R_normAux]; exact C.add_zero _

def mergeP3 (p q : Poly3) : Poly3 := normP3 (p ++ q)

theorem evalP3R_merge {R : Type} (C : CRing R) (u1 u2 v : R) (p q : Poly3) :
    evalP3R C u1 u2 v (mergeP3 p q) = C.add (evalP3R C u1 u2 v p) (evalP3R C u1 u2 v q) := by
  unfold mergeP3; rw [evalP3R_norm, evalP3R_append]

def mulTermP3 (a1 b1 c1 : Nat) (k1 : Int) : Poly3 → Poly3
  | [] => []
  | (a2, b2, c2, k2) :: rest => (a1 + a2, b1 + b2, c1 + c2, k1 * k2) :: mulTermP3 a1 b1 c1 k1 rest

def mulP3 : Poly3 → Poly3 → Poly3
  | [], _ => []
  | (a1, b1, c1, k1) :: rest, q => mergeP3 (mulTermP3 a1 b1 c1 k1 q) (mulP3 rest q)

private theorem rPow_add {R : Type} (C : CRing R) (x : R) :
    ∀ m n : Nat, C.rPow x (m + n) = C.mul (C.rPow x m) (C.rPow x n)
  | 0, n => by rw [Nat.zero_add]; exact (C.one_mul _).symm
  | m + 1, n => by
    rw [Nat.succ_add]
    show C.mul x (C.rPow x (m + n)) = C.mul (C.mul x (C.rPow x m)) (C.rPow x n)
    rw [rPow_add C x m n, C.mul_assoc]

private theorem monom3R_mul {R : Type} (C : CRing R) (u1 u2 v : R) (a1 b1 c1 a2 b2 c2 : Nat) :
    monom3R C u1 u2 v (a1 + a2) (b1 + b2) (c1 + c2) =
      C.mul (monom3R C u1 u2 v a1 b1 c1) (monom3R C u1 u2 v a2 b2 c2) := by
  unfold monom3R
  rw [rPow_add C u1 a1 a2, rPow_add C u2 b1 b2, rPow_add C v c1 c2]
  let env : Nat → R := fun
    | 0 => C.rPow u1 a1 | 1 => C.rPow u1 a2 | 2 => C.rPow u2 b1
    | 3 => C.rPow u2 b2 | 4 => C.rPow v c1 | _ => C.rPow v c2
  have heq :
      pMul (pMul (pVar 0) (pVar 1)) (pMul (pMul (pVar 2) (pVar 3)) (pMul (pVar 4) (pVar 5))) =
      pMul (pMul (pVar 0) (pMul (pVar 2) (pVar 4))) (pMul (pVar 1) (pMul (pVar 3) (pVar 5))) := rfl
  have h := cring_norm_eq C env _ _ heq
  simp only [evalNorm_pMul, evalNorm_pVar] at h; exact h

private theorem evalP3R_mulTerm {R : Type} (C : CRing R) (u1 u2 v : R) (a1 b1 c1 : Nat) (k1 : Int) :
    ∀ q : Poly3, evalP3R C u1 u2 v (mulTermP3 a1 b1 c1 k1 q) =
      C.mul (C.rZMul k1 (monom3R C u1 u2 v a1 b1 c1)) (evalP3R C u1 u2 v q)
  | [] => (C.mul_zero _).symm
  | (a2, b2, c2, k2) :: rest => by
    show C.add (C.rZMul (k1 * k2) (monom3R C u1 u2 v (a1 + a2) (b1 + b2) (c1 + c2)))
               (evalP3R C u1 u2 v (mulTermP3 a1 b1 c1 k1 rest)) =
         C.mul (C.rZMul k1 (monom3R C u1 u2 v a1 b1 c1))
               (C.add (C.rZMul k2 (monom3R C u1 u2 v a2 b2 c2)) (evalP3R C u1 u2 v rest))
    rw [evalP3R_mulTerm C u1 u2 v a1 b1 c1 k1 rest, monom3R_mul, ← C.rZMul_mul_rZMul, C.left_distrib]

theorem evalP3R_mul {R : Type} (C : CRing R) (u1 u2 v : R) :
    ∀ p q : Poly3, evalP3R C u1 u2 v (mulP3 p q) = C.mul (evalP3R C u1 u2 v p) (evalP3R C u1 u2 v q)
  | [], q => (C.zero_mul _).symm
  | (a1, b1, c1, k1) :: rest, q => by
    show evalP3R C u1 u2 v (mergeP3 (mulTermP3 a1 b1 c1 k1 q) (mulP3 rest q)) =
         C.mul (C.add (C.rZMul k1 (monom3R C u1 u2 v a1 b1 c1)) (evalP3R C u1 u2 v rest)) (evalP3R C u1 u2 v q)
    rw [evalP3R_merge, evalP3R_mulTerm, evalP3R_mul C u1 u2 v rest q, C.right_distrib]

def getBas (bas : List (Nat × Nat × Nat)) (i : Nat) : Nat × Nat × Nat := bas.getD i (0, 0, 0)

def biP3Row (M : List (List Int)) (b1 b2 : List (Nat × Nat × Nat)) (i : Nat) : Nat → Poly3
  | 0 => []
  | j + 1 =>
    let (a1, c1, d1) := getBas b1 i
    let (a2, c2, d2) := getBas b2 j
    let m := getMatInt M i j
    if m == 0 then biP3Row M b1 b2 i j
    else (a1 + a2, c1 + c2, d1 + d2, m) :: biP3Row M b1 b2 i j

def biP3Loop (n : Nat) (M : List (List Int)) (b1 b2 : List (Nat × Nat × Nat)) : Nat → Poly3
  | 0 => []
  | i + 1 => mergeP3 (biP3Loop n M b1 b2 i) (biP3Row M b1 b2 i n)

def biP3 (n : Nat) (M : List (List Int)) (b1 b2 : List (Nat × Nat × Nat)) : Poly3 :=
  biP3Loop n M b1 b2 n

private theorem evalP3R_biP3Row {R : Type} (C : CRing R) (u1 u2 v : R)
    (M : List (List Int)) (b1 b2 : List (Nat × Nat × Nat)) (i : Nat) :
    ∀ m : Nat, evalP3R C u1 u2 v (biP3Row M b1 b2 i m) =
      C.rSum m (fun j =>
        C.rZMul (getMatInt M i j)
          (C.mul (monom3R C u1 u2 v (getBas b1 i).1 (getBas b1 i).2.1 (getBas b1 i).2.2)
                 (monom3R C u1 u2 v (getBas b2 j).1 (getBas b2 j).2.1 (getBas b2 j).2.2)))
  | 0 => rfl
  | j + 1 => by
    unfold biP3Row
    show evalP3R C u1 u2 v
      (if getMatInt M i j == 0 then biP3Row M b1 b2 i j
       else ((getBas b1 i).1 + (getBas b2 j).1, (getBas b1 i).2.1 + (getBas b2 j).2.1,
             (getBas b1 i).2.2 + (getBas b2 j).2.2, getMatInt M i j) :: biP3Row M b1 b2 i j) =
      C.add (C.rSum j _) (C.rZMul (getMatInt M i j) _)
    cases hm : (getMatInt M i j == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      show C.add (C.rZMul (getMatInt M i j) (monom3R C u1 u2 v _ _ _)) (evalP3R C u1 u2 v (biP3Row M b1 b2 i j)) = _
      rw [evalP3R_biP3Row C u1 u2 v M b1 b2 i j, monom3R_mul, C.add_comm]
    · simp only [↓reduceIte]
      rw [evalP3R_biP3Row C u1 u2 v M b1 b2 i j, int_eq_zero_of_beq hm, C.rZMul_zero, C.add_zero]

private theorem evalP3R_biP3Loop {R : Type} (C : CRing R) (u1 u2 v : R) (n : Nat)
    (M : List (List Int)) (b1 b2 : List (Nat × Nat × Nat)) :
    ∀ m : Nat, evalP3R C u1 u2 v (biP3Loop n M b1 b2 m) =
      C.rSum m (fun i => C.rSum n (fun j =>
        C.rZMul (getMatInt M i j)
          (C.mul (monom3R C u1 u2 v (getBas b1 i).1 (getBas b1 i).2.1 (getBas b1 i).2.2)
                 (monom3R C u1 u2 v (getBas b2 j).1 (getBas b2 j).2.1 (getBas b2 j).2.2))))
  | 0 => rfl
  | i + 1 => by
    unfold biP3Loop
    rw [evalP3R_merge, evalP3R_biP3Loop C u1 u2 v n M b1 b2 i, evalP3R_biP3Row]; rfl

theorem evalP3R_biP3 {R : Type} (C : CRing R) (u1 u2 v : R) (n : Nat)
    (M : List (List Int)) (b1 b2 : List (Nat × Nat × Nat)) :
    evalP3R C u1 u2 v (biP3 n M b1 b2) =
      C.rSum n (fun i => C.rSum n (fun j =>
        C.rZMul (getMatInt M i j)
          (C.mul (monom3R C u1 u2 v (getBas b1 i).1 (getBas b1 i).2.1 (getBas b1 i).2.2)
                 (monom3R C u1 u2 v (getBas b2 j).1 (getBas b2 j).2.1 (getBas b2 j).2.2)))) :=
  evalP3R_biP3Loop C u1 u2 v n M b1 b2 n

theorem evalP3R_quadP3 {R : Type} (C : CRing R) (u1 u2 v : R) (n : Nat)
    (M : List (List Int)) (bas : List (Nat × Nat × Nat)) :
    evalP3R C u1 u2 v (biP3 n M bas bas) =
      quadFormR C n M (fun i => monom3R C u1 u2 v (getBas bas i).1 (getBas bas i).2.1 (getBas bas i).2.2) :=
  evalP3R_biP3 C u1 u2 v n M bas bas

-- ============================================================================
-- Section 3: Exact 1D Diagonal & 3D Off-Diagonal Polynomial Identities (`rfl` / `decide +kernel`)
-- ============================================================================

def musinF_u_P3 : Poly3 :=
  [(0, 0, 0, 1607502780), (1, 0, 0, 3492064505), (2, 0, 0, 2153006880),
   (3, 0, 0, -247787820), (4, 0, 0, -873005120), (5, 0, 0, -437507280),
   (6, 0, 0, -106874880), (7, 0, 0, -14138880), (8, 0, 0, -967680), (9, 0, 0, -26880)]

private def musinFuCoeffs : List Int :=
  [1607502780, 3492064505, 2153006880, -247787820, -873005120,
   -437507280, -106874880, -14138880, -967680, -26880]

private theorem musinF_u_norm_eq :
    pScale 1953125 (poly1N (pScale (-1) (pVar 0)) musinF500Coeffs) =
    poly1N (pMerge (pScale 5 (pVar 0)) (pConst (-4))) musinFuCoeffs := rfl

theorem musinF_u_P3_eq {R : Type} (C : CRing R) (t : R) :
    C.rZMul 1953125 (musinF500 C (C.neg t)) =
      evalP3R C (C.sub (C.rZMul 5 t) (C.ofInt 4)) C.zero C.zero musinF_u_P3 := by
  let u := C.sub (C.rZMul 5 t) (C.ofInt 4)
  have hu_eq : C.add (C.rZMul 5 t) (C.ofInt (-4)) = u := by
    unfold u CRing.sub CRing.ofInt; rw [C.rZMul_neg]
  have h := cring_norm_eq C (fun _ => t) _ _ musinF_u_norm_eq
  rw [evalNorm_pScale, evalNorm_poly1N, evalNorm_pScale, evalNorm_pVar,
      evalNorm_poly1N, evalNorm_pMerge, evalNorm_pScale, evalNorm_pVar, evalNorm_pConst,
      C.rZMul_neg, C.rZMul_one, hu_eq] at h
  unfold musinF500
  rw [h]
  simp only [evalPoly1, musinFuCoeffs, musinF_u_P3, evalP3R, monom3R, CRing.rPow, C.one_mul, C.mul_one, C.mul_zero, C.add_zero]
  let env : Nat → R := fun _ => u
  have hhorner :
      pMerge (pConst 1607502780) (pMul (pVar 0) (pMerge (pConst 3492064505) (pMul (pVar 0)
        (pMerge (pConst 2153006880) (pMul (pVar 0) (pMerge (pConst (-247787820)) (pMul (pVar 0)
          (pMerge (pConst (-873005120)) (pMul (pVar 0) (pMerge (pConst (-437507280)) (pMul (pVar 0)
            (pMerge (pConst (-106874880)) (pMul (pVar 0) (pMerge (pConst (-14138880)) (pMul (pVar 0)
              (pMerge (pConst (-967680)) (pMul (pVar 0) (pConst (-26880))))))))))))))))))) =
      pMerge (pScale 1607502780 (pConst 1))
       (pMerge (pScale 3492064505 (pVar 0))
        (pMerge (pScale 2153006880 (pPow (pVar 0) 2))
         (pMerge (pScale (-247787820) (pPow (pVar 0) 3))
          (pMerge (pScale (-873005120) (pPow (pVar 0) 4))
           (pMerge (pScale (-437507280) (pPow (pVar 0) 5))
            (pMerge (pScale (-106874880) (pPow (pVar 0) 6))
             (pMerge (pScale (-14138880) (pPow (pVar 0) 7))
              (pMerge (pScale (-967680) (pPow (pVar 0) 8))
                      (pScale (-26880) (pPow (pVar 0) 9)))))))))) := rfl
  have hh := cring_norm_eq C env _ _ hhorner
  simp only [evalNorm_pMerge, evalNorm_pMul, evalNorm_pScale, evalNorm_pPow, evalNorm_pConst, evalNorm_pVar] at hh
  have h1c : C.ofInt 1 = C.one := C.rZMul_one C.one
  rw [h1c] at hh
  simp only [CRing.rPow, C.mul_one] at hh
  dsimp only [env] at hh
  exact hh

def poly_R1_1d : Poly3 := [(0, 0, 0, 9), (1, 0, 0, -8), (2, 0, 0, -1)]
def poly_R2_1d : Poly3 := [(0, 0, 0, 81), (1, 0, 0, -144), (2, 0, 0, 46), (3, 0, 0, 16), (4, 0, 0, 1)]
def poly_1mu2 : Poly3 := [(0, 0, 0, 1), (2, 0, 0, -1)]
def poly_M0_lin_1d : Poly3 :=
  [(0, 0, 0, -210604269920000), (1, 0, 0, -395292500000000),
   (2, 0, 0, -240832500000000), (3, 0, 0, -51296663780000)]

def diagTotalP3 : Poly3 :=
  let pF   := scaleP3 64000 musinF_u_P3
  let pM0L := poly_M0_lin_1d
  let pM0Q := scaleP3 (5000 * mul_M0) (biP3 4 M_M0_sub bas_u1_4 bas_u1_4)
  let pM1  := scaleP3 (200 * mul_M1) (mulP3 poly_R1_1d (biP3 4 M_M1 bas_u1_4 bas_u1_4))
  let pM2  := scaleP3 (8 * mul_M2) (mulP3 poly_R2_1d (biP3 3 M_M2 bas_u1_3 bas_u1_3))
  let pSd0 := scaleP3 (5000 * mul_Sd0) (biP3 6 M_Sd0 bas_u1_6 bas_u1_6)
  let pSd1 := scaleP3 (5000 * mul_Sd1) (mulP3 poly_1mu2 (biP3 5 M_Sd1 bas_u1_5 bas_u1_5))
  mergeP3 pF (mergeP3 pM0L (mergeP3 pM0Q (mergeP3 pM1 (mergeP3 pM2 (mergeP3 pSd0 pSd1)))))

private theorem diagTotalP3_zero : normP3 diagTotalP3 = [] := by decide +kernel

def poly_P1 : Poly3 := [(0, 0, 0, -32), (1, 0, 0, -8), (0, 1, 0, -8), (1, 1, 0, -2), (0, 0, 1, 25)]
def poly_R1 : Poly3 := [(0, 0, 0, 9), (1, 0, 0, -8), (2, 0, 0, -1)]
def poly_R2 : Poly3 := [(0, 0, 0, 9), (0, 1, 0, -8), (0, 2, 0, -1)]
def poly_P2 : Poly3 := mergeP3 (scaleP3 3 (mulP3 poly_P1 poly_P1)) (scaleP3 (-4) (mulP3 poly_R1 poly_R2))
def poly_Hgram : Poly3 := mergeP3 (scaleP3 4 (mulP3 poly_R1 poly_R2)) (scaleP3 (-1) (mulP3 poly_P1 poly_P1))
def poly_Hhalf : Poly3 := [(0, 0, 0, 1), (0, 0, 1, -1)]
def poly_Hx1sq : Poly3 := [(0, 0, 0, 1), (2, 0, 0, -1)]

def symP3 (p : Poly3) : Poly3 := mergeP3 p (swapP3 p)

def offTotalP3 : Poly3 :=
  let pM0   := scaleP3 (5000 * mul_M0) (biP3 4 M_M0_sub bas_u1_4 bas_u2_4)
  let pM1   := scaleP3 (100 * mul_M1) (mulP3 poly_P1 (biP3 4 M_M1 bas_u1_4 bas_u2_4))
  let pM2   := scaleP3 mul_M2 (mulP3 poly_P2 (biP3 3 M_M2 bas_u1_3 bas_u2_3))
  let pOne  := scaleP3 (2500 * mul_one) (symP3 (biP3 20 M_one bas_one bas_one))
  let pHalf := scaleP3 (2500 * mul_half) (symP3 (mulP3 poly_Hhalf (biP3 9 M_half bas_half bas_half)))
  let pGram := scaleP3 mul_gram (symP3 (mulP3 poly_Hgram (biP3 5 M_gram bas_gram bas_gram)))
  let pX1sq := scaleP3 (2500 * mul_x1sq) (symP3 (mulP3 poly_Hx1sq (biP3 10 M_x1sq bas_x1sq bas_x1sq)))
  mergeP3 pM0 (mergeP3 pM1 (mergeP3 pM2 (mergeP3 pOne (mergeP3 pHalf (mergeP3 pGram pX1sq)))))

private theorem offTotalP3_zero : normP3 offTotalP3 = [] := by decide +kernel

-- ============================================================================
-- Section 4: Pointwise Diagonal & Off-Diagonal Inequalities Over any `ORing R`
-- ============================================================================

def R_valR {R : Type} (C : CRing R) (u : R) : R :=
  C.sub (C.sub (C.ofInt 9) (C.rZMul 8 u)) (C.mul u u)

def P1_valR {R : Type} (C : CRing R) (u1 u2 v : R) : R :=
  C.sub (C.rZMul 25 v) (C.rZMul 2 (C.mul (C.add (C.ofInt 4) u1) (C.add (C.ofInt 4) u2)))

def P2_valR {R : Type} (C : CRing R) (u1 u2 v : R) : R :=
  C.sub (C.rZMul 3 (C.mul (P1_valR C u1 u2 v) (P1_valR C u1 u2 v)))
        (C.rZMul 4 (C.mul (R_valR C u1) (R_valR C u2)))

def Hgram_valR {R : Type} (C : CRing R) (u1 u2 v : R) : R :=
  C.sub (C.rZMul 4 (C.mul (R_valR C u1) (R_valR C u2)))
        (C.mul (P1_valR C u1 u2 v) (P1_valR C u1 u2 v))

private theorem eval_poly_R1_R {R : Type} (C : CRing R) (u1 u2 v : R) :
    evalP3R C u1 u2 v poly_R1 = R_valR C u1 := by
  simp only [poly_R1, evalP3R, monom3R, R_valR, CRing.rPow, C.one_mul, C.mul_one, C.add_zero]
  let env : Nat → R := fun _ => u1
  have heq : pMerge (pScale 9 (pConst 1)) (pMerge (pScale (-8) (pVar 0)) (pScale (-1) (pMul (pVar 0) (pVar 0)))) =
             pSub (pSub (pConst 9) (pScale 8 (pVar 0))) (pMul (pVar 0) (pVar 0)) := rfl
  have h := cring_norm_eq C env _ _ heq
  simp only [evalNorm_pMerge, evalNorm_pSub, evalNorm_pScale, evalNorm_pMul, evalNorm_pConst, evalNorm_pVar] at h
  rw [show C.ofInt 1 = C.one from C.rZMul_one C.one] at h; exact h

private theorem eval_poly_R2_R {R : Type} (C : CRing R) (u1 u2 v : R) :
    evalP3R C u1 u2 v poly_R2 = R_valR C u2 := by
  simp only [poly_R2, evalP3R, monom3R, R_valR, CRing.rPow, C.one_mul, C.mul_one, C.add_zero]
  let env : Nat → R := fun _ => u2
  have heq : pMerge (pScale 9 (pConst 1)) (pMerge (pScale (-8) (pVar 0)) (pScale (-1) (pMul (pVar 0) (pVar 0)))) =
             pSub (pSub (pConst 9) (pScale 8 (pVar 0))) (pMul (pVar 0) (pVar 0)) := rfl
  have h := cring_norm_eq C env _ _ heq
  simp only [evalNorm_pMerge, evalNorm_pSub, evalNorm_pScale, evalNorm_pMul, evalNorm_pConst, evalNorm_pVar] at h
  rw [show C.ofInt 1 = C.one from C.rZMul_one C.one] at h; exact h

private theorem eval_poly_R2_1d_R {R : Type} (C : CRing R) (u : R) :
    evalP3R C u C.zero C.zero poly_R2_1d = C.mul (R_valR C u) (R_valR C u) := by
  simp only [poly_R2_1d, evalP3R, monom3R, R_valR, CRing.rPow, C.one_mul, C.mul_one, C.add_zero]
  let env : Nat → R := fun _ => u
  have heq :
      pMerge (pScale 81 (pConst 1))
       (pMerge (pScale (-144) (pVar 0))
        (pMerge (pScale 46 (pMul (pVar 0) (pVar 0)))
         (pMerge (pScale 16 (pMul (pVar 0) (pMul (pVar 0) (pVar 0))))
                 (pScale 1 (pMul (pVar 0) (pMul (pVar 0) (pMul (pVar 0) (pVar 0)))))))) =
      pMul (pSub (pSub (pConst 9) (pScale 8 (pVar 0))) (pMul (pVar 0) (pVar 0)))
           (pSub (pSub (pConst 9) (pScale 8 (pVar 0))) (pMul (pVar 0) (pVar 0))) := rfl
  have h := cring_norm_eq C env _ _ heq
  simp only [evalNorm_pMerge, evalNorm_pSub, evalNorm_pScale, evalNorm_pMul, evalNorm_pConst, evalNorm_pVar] at h
  rw [show C.ofInt 1 = C.one from C.rZMul_one C.one] at h; exact h

private theorem eval_poly_P1_R {R : Type} (C : CRing R) (u1 u2 v : R) :
    evalP3R C u1 u2 v poly_P1 = P1_valR C u1 u2 v := by
  simp only [poly_P1, evalP3R, monom3R, P1_valR, CRing.rPow, C.one_mul, C.mul_one, C.add_zero]
  let env : Nat → R := fun | 0 => u1 | 1 => u2 | _ => v
  have heq :
      pMerge (pScale (-32) (pConst 1))
       (pMerge (pScale (-8) (pVar 0))
        (pMerge (pScale (-8) (pVar 1))
         (pMerge (pScale (-2) (pMul (pVar 0) (pVar 1))) (pScale 25 (pVar 2))))) =
      pSub (pScale 25 (pVar 2)) (pScale 2 (pMul (pMerge (pConst 4) (pVar 0)) (pMerge (pConst 4) (pVar 1)))) := rfl
  have h := cring_norm_eq C env _ _ heq
  simp only [evalNorm_pMerge, evalNorm_pSub, evalNorm_pScale, evalNorm_pMul, evalNorm_pConst, evalNorm_pVar] at h
  rw [show C.ofInt 1 = C.one from C.rZMul_one C.one] at h; exact h

private theorem eval_poly_P2_R {R : Type} (C : CRing R) (u1 u2 v : R) :
    evalP3R C u1 u2 v poly_P2 = P2_valR C u1 u2 v := by
  unfold poly_P2 P2_valR
  rw [evalP3R_merge, evalP3R_scale, evalP3R_scale, evalP3R_mul, evalP3R_mul,
      eval_poly_P1_R, eval_poly_R1_R, eval_poly_R2_R, C.rZMul_neg]; rfl

private theorem eval_poly_Hgram_R {R : Type} (C : CRing R) (u1 u2 v : R) :
    evalP3R C u1 u2 v poly_Hgram = Hgram_valR C u1 u2 v := by
  unfold poly_Hgram Hgram_valR
  rw [evalP3R_merge, evalP3R_scale, evalP3R_scale, evalP3R_mul, evalP3R_mul,
      eval_poly_P1_R, eval_poly_R1_R, eval_poly_R2_R, C.rZMul_neg, C.rZMul_one]; rfl

private theorem eval_poly_Hhalf_R {R : Type} (C : CRing R) (u1 u2 v : R) :
    evalP3R C u1 u2 v poly_Hhalf = C.sub C.one v := by
  simp only [poly_Hhalf, evalP3R, monom3R, CRing.rPow, C.one_mul, C.mul_one, C.add_zero, C.rZMul_one, C.rZMul_neg]; rfl

private theorem eval_poly_Hx1sq_R {R : Type} (C : CRing R) (u1 u2 v : R) :
    evalP3R C u1 u2 v poly_Hx1sq = C.sub C.one (C.mul u1 u1) := by
  simp only [poly_Hx1sq, evalP3R, monom3R, CRing.rPow, C.one_mul, C.mul_one, C.add_zero, C.rZMul_one, C.rZMul_neg]; rfl

def D_diag_R {R : Type} (C : CRing R) (u : R) : R :=
  C.add (C.rZMul (10000 * mul_M0) (C.rSum 4 (fun a => C.rZMul (getMatInt M_M0 0 (a + 1)) (C.rPow u a))))
   (C.add (C.rZMul (5000 * mul_M0) (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (C.rPow u a) (C.rPow u b))))))
    (C.add (C.rZMul (200 * mul_M1) (C.mul (R_valR C u) (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M1 a b) (C.mul (C.rPow u a) (C.rPow u b)))))))
           (C.rZMul (8 * mul_M2) (C.mul (C.mul (R_valR C u) (R_valR C u)) (C.rSum 3 (fun a => C.rSum 3 (fun b => C.rZMul (getMatInt M_M2 a b) (C.mul (C.rPow u a) (C.rPow u b)))))))))

def F_off_R {R : Type} (C : CRing R) (u1 u2 v : R) : R :=
  C.add (C.rZMul (5000 * mul_M0) (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (C.rPow u1 a) (C.rPow u2 b))))))
   (C.add (C.rZMul (100 * mul_M1) (C.mul (P1_valR C u1 u2 v) (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M1 a b) (C.mul (C.rPow u1 a) (C.rPow u2 b)))))))
          (C.rZMul mul_M2 (C.mul (P2_valR C u1 u2 v) (C.rSum 3 (fun a => C.rSum 3 (fun b => C.rZMul (getMatInt M_M2 a b) (C.mul (C.rPow u1 a) (C.rPow u2 b))))))))

private theorem le_zero_of_add_nonneg_eq_zero {R : Type} (O : ORing R) {A B : R}
    (h0 : O.add A B = O.zero) (hB : O.le O.zero B) : O.le A O.zero := by
  have h1 := O.add_le_add_left O.zero B A hB
  rw [O.toCRing.add_zero, h0] at h1; exact h1

/-- Exact 1D Diagonal Putinar Inequality Over any `ORing R`:
    For any `t : R` with `u = 5 t - 4` and `1 - u² ≥ 0`:
    `10 · D_glob · musinF500(-t) + D_diag_R(u) ≤ 0`. -/
theorem diag_ineq_oring {R : Type} (O : ORing R) (t : R)
    (hu : O.le O.zero (O.toCRing.sub O.one (O.mul (O.toCRing.sub (O.toCRing.rZMul 5 t) (O.toCRing.ofInt 4))
                                                  (O.toCRing.sub (O.toCRing.rZMul 5 t) (O.toCRing.ofInt 4))))) :
    let C := O.toCRing
    let u := C.sub (C.rZMul 5 t) (C.ofInt 4)
    O.le (C.add (C.rZMul (10 * D_glob) (musinF500 C (C.neg t))) (D_diag_R C u)) O.zero := by
  let C := O.toCRing
  let u := C.sub (C.rZMul 5 t) (C.ofInt 4)
  have hzero : evalP3R C u C.zero C.zero diagTotalP3 = C.zero := by
    rw [← evalP3R_norm, diagTotalP3_zero]; rfl
  unfold diagTotalP3 at hzero
  rw [evalP3R_merge, evalP3R_merge, evalP3R_merge, evalP3R_merge, evalP3R_merge, evalP3R_merge] at hzero
  rw [evalP3R_scale, evalP3R_scale, evalP3R_scale, evalP3R_scale, evalP3R_scale, evalP3R_scale] at hzero
  rw [evalP3R_mul, evalP3R_mul, evalP3R_mul] at hzero
  rw [evalP3R_biP3, evalP3R_biP3, evalP3R_biP3, evalP3R_quadP3, evalP3R_quadP3] at hzero
  rw [show poly_R1_1d = poly_R1 from rfl, eval_poly_R1_R, eval_poly_R2_1d_R,
      show poly_1mu2 = poly_Hx1sq from rfl, eval_poly_Hx1sq_R] at hzero
  have hF : C.rZMul 64000 (evalP3R C u C.zero C.zero musinF_u_P3) =
      C.rZMul (10 * D_glob) (musinF500 C (C.neg t)) := by
    rw [← musinF_u_P3_eq C t, ← C.rZMul_mul_left]
    have hc : (64000 : Int) * 1953125 = 10 * D_glob := by decide
    rw [hc]
  have hM0L : evalP3R C u C.zero C.zero poly_M0_lin_1d =
      C.rZMul (10000 * mul_M0) (C.rSum 4 (fun a => C.rZMul (getMatInt M_M0 0 (a + 1)) (C.rPow u a))) := by
    have hc0 : getMatInt M_M0 0 1 = -21060426992 := by decide
    have hc1 : getMatInt M_M0 0 2 = -39529250000 := by decide
    have hc2 : getMatInt M_M0 0 3 = -24083250000 := by decide
    have hc3 : getMatInt M_M0 0 4 = -5129666378 := by decide
    have hm0 : (10000 * mul_M0 : Int) = 10000 := by decide
    simp only [poly_M0_lin_1d, evalP3R, monom3R, CRing.rSum, hm0, hc0, hc1, hc2, hc3,
               CRing.rPow, C.one_mul, C.mul_one, C.zero_add, C.add_zero]
    rw [← C.ofInt_mul 10000, C.left_distrib, C.left_distrib, C.left_distrib,
        C.ofInt_mul 10000, C.ofInt_mul 10000, C.ofInt_mul 10000, C.ofInt_mul 10000,
        ← C.rZMul_mul_left, ← C.rZMul_mul_left, ← C.rZMul_mul_left, ← C.rZMul_mul_left]
    have e0 : (10000 : Int) * (-21060426992) = -210604269920000 := by decide +kernel
    have e1 : (10000 : Int) * (-39529250000) = -395292500000000 := by decide +kernel
    have e2 : (10000 : Int) * (-24083250000) = -240832500000000 := by decide +kernel
    have e3 : (10000 : Int) * (-5129666378) = -51296663780000 := by decide +kernel
    rw [e0, e1, e2, e3, C.add_assoc, C.add_assoc]
  have hbas4 : ∀ i, i < 4 → monom3R C u C.zero C.zero (getBas bas_u1_4 i).1 (getBas bas_u1_4 i).2.1 (getBas bas_u1_4 i).2.2 = C.rPow u i := by
    intro i hi
    rcases i with _ | _ | _ | _ | _
    · show monom3R C u C.zero C.zero 0 0 0 = C.rPow u 0; simp only [monom3R, CRing.rPow, C.one_mul]
    · show monom3R C u C.zero C.zero 1 0 0 = C.rPow u 1; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · show monom3R C u C.zero C.zero 2 0 0 = C.rPow u 2; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · show monom3R C u C.zero C.zero 3 0 0 = C.rPow u 3; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · exfalso; omega
  have hbas3 : ∀ i, i < 3 → monom3R C u C.zero C.zero (getBas bas_u1_3 i).1 (getBas bas_u1_3 i).2.1 (getBas bas_u1_3 i).2.2 = C.rPow u i := by
    intro i hi
    rcases i with _ | _ | _ | _
    · show monom3R C u C.zero C.zero 0 0 0 = C.rPow u 0; simp only [monom3R, CRing.rPow, C.one_mul]
    · show monom3R C u C.zero C.zero 1 0 0 = C.rPow u 1; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · show monom3R C u C.zero C.zero 2 0 0 = C.rPow u 2; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · exfalso; omega
  have hM0Q : C.rSum 4 (fun i => C.rSum 4 (fun j => C.rZMul (getMatInt M_M0_sub i j)
      (C.mul (monom3R C u C.zero C.zero (getBas bas_u1_4 i).1 (getBas bas_u1_4 i).2.1 (getBas bas_u1_4 i).2.2)
             (monom3R C u C.zero C.zero (getBas bas_u1_4 j).1 (getBas bas_u1_4 j).2.1 (getBas bas_u1_4 j).2.2)))) =
      C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (C.rPow u a) (C.rPow u b)))) :=
    C.rSum_congr 4 _ _ (fun a ha => C.rSum_congr 4 _ _ (fun b hb => by rw [getMat_M0_sub a b ha hb, hbas4 a ha, hbas4 b hb]))
  have hM1Q : C.rSum 4 (fun i => C.rSum 4 (fun j => C.rZMul (getMatInt M_M1 i j)
      (C.mul (monom3R C u C.zero C.zero (getBas bas_u1_4 i).1 (getBas bas_u1_4 i).2.1 (getBas bas_u1_4 i).2.2)
             (monom3R C u C.zero C.zero (getBas bas_u1_4 j).1 (getBas bas_u1_4 j).2.1 (getBas bas_u1_4 j).2.2)))) =
      C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M1 a b) (C.mul (C.rPow u a) (C.rPow u b)))) :=
    C.rSum_congr 4 _ _ (fun a ha => C.rSum_congr 4 _ _ (fun b hb => by rw [hbas4 a ha, hbas4 b hb]))
  have hM2Q : C.rSum 3 (fun i => C.rSum 3 (fun j => C.rZMul (getMatInt M_M2 i j)
      (C.mul (monom3R C u C.zero C.zero (getBas bas_u1_3 i).1 (getBas bas_u1_3 i).2.1 (getBas bas_u1_3 i).2.2)
             (monom3R C u C.zero C.zero (getBas bas_u1_3 j).1 (getBas bas_u1_3 j).2.1 (getBas bas_u1_3 j).2.2)))) =
      C.rSum 3 (fun a => C.rSum 3 (fun b => C.rZMul (getMatInt M_M2 a b) (C.mul (C.rPow u a) (C.rPow u b)))) :=
    C.rSum_congr 3 _ _ (fun a ha => C.rSum_congr 3 _ _ (fun b hb => by rw [hbas3 a ha, hbas3 b hb]))
  rw [hF, hM0L, hM0Q, hM1Q, hM2Q] at hzero
  have hB_nn : O.le O.zero
      (C.add (C.rZMul (5000 * mul_Sd0) (quadFormR C 6 M_Sd0 (fun i => monom3R C u C.zero C.zero (getBas bas_u1_6 i).1 (getBas bas_u1_6 i).2.1 (getBas bas_u1_6 i).2.2)))
             (C.rZMul (5000 * mul_Sd1) (C.mul (C.sub C.one (C.mul u u)) (quadFormR C 5 M_Sd1 (fun i => monom3R C u C.zero C.zero (getBas bas_u1_5 i).1 (getBas bas_u1_5 i).2.1 (getBas bas_u1_5 i).2.2))))) := by
    apply O.add_nonneg
    · rw [← C.ofInt_mul]; exact O.mul_nonneg _ _ (O.ofInt_nonneg _ (by decide)) (pd_Sd0_oring O _)
    · rw [← C.ofInt_mul]; exact O.mul_nonneg _ _ (O.ofInt_nonneg _ (by decide)) (O.mul_nonneg _ _ hu (pd_Sd1_oring O _))
  have hgroup : C.add (C.add (C.rZMul (10 * D_glob) (musinF500 C (C.neg t))) (D_diag_R C u))
      (C.add (C.rZMul (5000 * mul_Sd0) (quadFormR C 6 M_Sd0 (fun i => monom3R C u C.zero C.zero (getBas bas_u1_6 i).1 (getBas bas_u1_6 i).2.1 (getBas bas_u1_6 i).2.2)))
             (C.rZMul (5000 * mul_Sd1) (C.mul (C.sub C.one (C.mul u u)) (quadFormR C 5 M_Sd1 (fun i => monom3R C u C.zero C.zero (getBas bas_u1_5 i).1 (getBas bas_u1_5 i).2.1 (getBas bas_u1_5 i).2.2))))) =
      C.zero := by
    unfold D_diag_R
    rw [C.add_assoc, C.add_assoc, C.add_assoc, C.add_assoc]
    exact hzero
  exact le_zero_of_add_nonneg_eq_zero O hgroup hB_nn

/-- Exact 3D Off-Diagonal Putinar Inequality Over any `ORing R`:
    For any `u1 u2 v : R` with `1 - v ≥ 0`, `Hgram_valR u1 u2 v ≥ 0`, `1 - u1² ≥ 0`, `1 - u2² ≥ 0`:
    `F_off_R u1 u2 v ≤ 0`. -/
theorem off_ineq_oring {R : Type} (O : ORing R) (u1 u2 v : R)
    (hv : O.le O.zero (O.toCRing.sub O.one v))
    (hg : O.le O.zero (Hgram_valR O.toCRing u1 u2 v))
    (hu1 : O.le O.zero (O.toCRing.sub O.one (O.mul u1 u1)))
    (hu2 : O.le O.zero (O.toCRing.sub O.one (O.mul u2 u2))) :
    O.le (F_off_R O.toCRing u1 u2 v) O.zero := by
  let C := O.toCRing
  have hzero : evalP3R C u1 u2 v offTotalP3 = C.zero := by
    rw [← evalP3R_norm, offTotalP3_zero]; rfl
  unfold offTotalP3 symP3 at hzero
  rw [evalP3R_merge, evalP3R_merge, evalP3R_merge, evalP3R_merge, evalP3R_merge, evalP3R_merge] at hzero
  rw [evalP3R_scale, evalP3R_scale, evalP3R_scale, evalP3R_scale, evalP3R_scale, evalP3R_scale, evalP3R_scale] at hzero
  rw [evalP3R_merge, evalP3R_merge, evalP3R_merge, evalP3R_merge] at hzero
  rw [evalP3R_swap, evalP3R_swap, evalP3R_swap, evalP3R_swap] at hzero
  rw [evalP3R_mul, evalP3R_mul, evalP3R_mul, evalP3R_mul, evalP3R_mul, evalP3R_mul, evalP3R_mul, evalP3R_mul] at hzero
  rw [evalP3R_biP3, evalP3R_biP3, evalP3R_biP3] at hzero
  rw [evalP3R_quadP3, evalP3R_quadP3, evalP3R_quadP3, evalP3R_quadP3,
      evalP3R_quadP3, evalP3R_quadP3, evalP3R_quadP3, evalP3R_quadP3] at hzero
  rw [eval_poly_P1_R, eval_poly_P2_R, eval_poly_Hhalf_R, eval_poly_Hhalf_R,
      eval_poly_Hgram_R, eval_poly_Hgram_R, eval_poly_Hx1sq_R, eval_poly_Hx1sq_R] at hzero
  have hb1_4 : ∀ i, i < 4 → monom3R C u1 u2 v (getBas bas_u1_4 i).1 (getBas bas_u1_4 i).2.1 (getBas bas_u1_4 i).2.2 = C.rPow u1 i := by
    intro i hi; rcases i with _ | _ | _ | _ | _
    · show monom3R C u1 u2 v 0 0 0 = C.rPow u1 0; simp only [monom3R, CRing.rPow, C.one_mul]
    · show monom3R C u1 u2 v 1 0 0 = C.rPow u1 1; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · show monom3R C u1 u2 v 2 0 0 = C.rPow u1 2; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · show monom3R C u1 u2 v 3 0 0 = C.rPow u1 3; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · exfalso; omega
  have hb2_4 : ∀ i, i < 4 → monom3R C u1 u2 v (getBas bas_u2_4 i).1 (getBas bas_u2_4 i).2.1 (getBas bas_u2_4 i).2.2 = C.rPow u2 i := by
    intro i hi; rcases i with _ | _ | _ | _ | _
    · show monom3R C u1 u2 v 0 0 0 = C.rPow u2 0; simp only [monom3R, CRing.rPow, C.one_mul]
    · show monom3R C u1 u2 v 0 1 0 = C.rPow u2 1; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · show monom3R C u1 u2 v 0 2 0 = C.rPow u2 2; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · show monom3R C u1 u2 v 0 3 0 = C.rPow u2 3; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · exfalso; omega
  have hb1_3 : ∀ i, i < 3 → monom3R C u1 u2 v (getBas bas_u1_3 i).1 (getBas bas_u1_3 i).2.1 (getBas bas_u1_3 i).2.2 = C.rPow u1 i := by
    intro i hi; rcases i with _ | _ | _ | _
    · show monom3R C u1 u2 v 0 0 0 = C.rPow u1 0; simp only [monom3R, CRing.rPow, C.one_mul]
    · show monom3R C u1 u2 v 1 0 0 = C.rPow u1 1; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · show monom3R C u1 u2 v 2 0 0 = C.rPow u1 2; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · exfalso; omega
  have hb2_3 : ∀ i, i < 3 → monom3R C u1 u2 v (getBas bas_u2_3 i).1 (getBas bas_u2_3 i).2.1 (getBas bas_u2_3 i).2.2 = C.rPow u2 i := by
    intro i hi; rcases i with _ | _ | _ | _
    · show monom3R C u1 u2 v 0 0 0 = C.rPow u2 0; simp only [monom3R, CRing.rPow, C.one_mul]
    · show monom3R C u1 u2 v 0 1 0 = C.rPow u2 1; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · show monom3R C u1 u2 v 0 2 0 = C.rPow u2 2; simp only [monom3R, CRing.rPow, C.one_mul, C.mul_one]
    · exfalso; omega
  have hM0Q : C.rSum 4 (fun i => C.rSum 4 (fun j => C.rZMul (getMatInt M_M0_sub i j)
      (C.mul (monom3R C u1 u2 v (getBas bas_u1_4 i).1 (getBas bas_u1_4 i).2.1 (getBas bas_u1_4 i).2.2)
             (monom3R C u1 u2 v (getBas bas_u2_4 j).1 (getBas bas_u2_4 j).2.1 (getBas bas_u2_4 j).2.2)))) =
      C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (C.rPow u1 a) (C.rPow u2 b)))) :=
    C.rSum_congr 4 _ _ (fun a ha => C.rSum_congr 4 _ _ (fun b hb => by rw [getMat_M0_sub a b ha hb, hb1_4 a ha, hb2_4 b hb]))
  have hM1Q : C.rSum 4 (fun i => C.rSum 4 (fun j => C.rZMul (getMatInt M_M1 i j)
      (C.mul (monom3R C u1 u2 v (getBas bas_u1_4 i).1 (getBas bas_u1_4 i).2.1 (getBas bas_u1_4 i).2.2)
             (monom3R C u1 u2 v (getBas bas_u2_4 j).1 (getBas bas_u2_4 j).2.1 (getBas bas_u2_4 j).2.2)))) =
      C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M1 a b) (C.mul (C.rPow u1 a) (C.rPow u2 b)))) :=
    C.rSum_congr 4 _ _ (fun a ha => C.rSum_congr 4 _ _ (fun b hb => by rw [hb1_4 a ha, hb2_4 b hb]))
  have hM2Q : C.rSum 3 (fun i => C.rSum 3 (fun j => C.rZMul (getMatInt M_M2 i j)
      (C.mul (monom3R C u1 u2 v (getBas bas_u1_3 i).1 (getBas bas_u1_3 i).2.1 (getBas bas_u1_3 i).2.2)
             (monom3R C u1 u2 v (getBas bas_u2_3 j).1 (getBas bas_u2_3 j).2.1 (getBas bas_u2_3 j).2.2)))) =
      C.rSum 3 (fun a => C.rSum 3 (fun b => C.rZMul (getMatInt M_M2 a b) (C.mul (C.rPow u1 a) (C.rPow u2 b)))) :=
    C.rSum_congr 3 _ _ (fun a ha => C.rSum_congr 3 _ _ (fun b hb => by rw [hb1_3 a ha, hb2_3 b hb]))
  have hhg_sym : Hgram_valR C u2 u1 v = Hgram_valR C u1 u2 v := by
    unfold Hgram_valR P1_valR; rw [C.mul_comm (R_valR C u2), C.mul_comm (C.add (C.ofInt 4) u2)]
  rw [hM0Q, hM1Q, hM2Q, hhg_sym] at hzero
  let S :=
    C.add (C.rZMul (2500 * mul_one) (C.add (quadFormR C 20 M_one (fun i => monom3R C u1 u2 v (getBas bas_one i).1 (getBas bas_one i).2.1 (getBas bas_one i).2.2))
                                           (quadFormR C 20 M_one (fun i => monom3R C u2 u1 v (getBas bas_one i).1 (getBas bas_one i).2.1 (getBas bas_one i).2.2))))
     (C.add (C.rZMul (2500 * mul_half) (C.add (C.mul (C.sub C.one v) (quadFormR C 9 M_half (fun i => monom3R C u1 u2 v (getBas bas_half i).1 (getBas bas_half i).2.1 (getBas bas_half i).2.2)))
                                              (C.mul (C.sub C.one v) (quadFormR C 9 M_half (fun i => monom3R C u2 u1 v (getBas bas_half i).1 (getBas bas_half i).2.1 (getBas bas_half i).2.2)))))
      (C.add (C.rZMul mul_gram (C.add (C.mul (Hgram_valR C u1 u2 v) (quadFormR C 5 M_gram (fun i => monom3R C u1 u2 v (getBas bas_gram i).1 (getBas bas_gram i).2.1 (getBas bas_gram i).2.2)))
                                      (C.mul (Hgram_valR C u1 u2 v) (quadFormR C 5 M_gram (fun i => monom3R C u2 u1 v (getBas bas_gram i).1 (getBas bas_gram i).2.1 (getBas bas_gram i).2.2)))))
             (C.rZMul (2500 * mul_x1sq) (C.add (C.mul (C.sub C.one (C.mul u1 u1)) (quadFormR C 10 M_x1sq (fun i => monom3R C u1 u2 v (getBas bas_x1sq i).1 (getBas bas_x1sq i).2.1 (getBas bas_x1sq i).2.2)))
                                               (C.mul (C.sub C.one (C.mul u2 u2)) (quadFormR C 10 M_x1sq (fun i => monom3R C u2 u1 v (getBas bas_x1sq i).1 (getBas bas_x1sq i).2.1 (getBas bas_x1sq i).2.2)))))))
  have hS_nn : O.le O.zero S := by
    have hmul_z : ∀ (z : Int) (x : R), 0 ≤ z → O.le O.zero x → O.le O.zero (C.rZMul z x) := fun z x hz hx => by
      rw [← C.ofInt_mul]; exact O.mul_nonneg _ _ (O.ofInt_nonneg z hz) hx
    exact O.add_nonneg
      (hmul_z _ _ (by decide) (O.add_nonneg (pd_one_oring O _) (pd_one_oring O _)))
      (O.add_nonneg
        (hmul_z _ _ (by decide) (O.add_nonneg (O.mul_nonneg _ _ hv (pd_half_oring O _)) (O.mul_nonneg _ _ hv (pd_half_oring O _))))
        (O.add_nonneg
          (hmul_z _ _ (by decide) (O.add_nonneg (O.mul_nonneg _ _ hg (pd_gram_oring O _)) (O.mul_nonneg _ _ hg (pd_gram_oring O _))))
          (hmul_z _ _ (by decide) (O.add_nonneg (O.mul_nonneg _ _ hu1 (pd_x1sq_oring O _)) (O.mul_nonneg _ _ hu2 (pd_x1sq_oring O _))))))
  have hgroup : C.add (F_off_R C u1 u2 v) S = C.zero := by
    unfold F_off_R
    rw [C.add_assoc, C.add_assoc]
    exact hzero
  exact le_zero_of_add_nonneg_eq_zero O hgroup hS_nn

-- ============================================================================
-- Section 5: Cap Bound (`≤ 3110`) and `k(4) = 24` Over `ORing R` and `OField K`
-- ============================================================================

private theorem dsum_le_diag_of_pairwise {R α : Type} (O : ORing R) (F : α → α → R)
    (P : α → α → Prop)
    (hF : ∀ a b, P a b → O.le (F a b) O.zero ∧ O.le (F b a) O.zero) :
    ∀ Y : List α, Y.Pairwise P →
      O.le (O.toCRing.rSumL (fun y1 => O.toCRing.rSumL (fun y2 => F y1 y2) Y) Y)
           (O.toCRing.rSumL (fun y => F y y) Y)
  | [], _ => O.le_refl O.zero
  | y :: ys, hpw => by
    let C := O.toCRing
    have hc := List.pairwise_cons.mp hpw
    have ih := dsum_le_diag_of_pairwise O F P hF ys hc.2
    show O.le (C.add (C.add (F y y) (C.rSumL (fun y2 => F y y2) ys))
                     (C.rSumL (fun y1 => C.add (F y1 y) (C.rSumL (fun y2 => F y1 y2) ys)) ys))
              (C.add (F y y) (C.rSumL (fun z => F z z) ys))
    rw [C.rSumL_add]
    have h1 : O.le (C.rSumL (fun y2 => F y y2) ys) O.zero := by
      have h := O.rSumL_le_rSumL _ (fun _ => O.zero) ys (fun z hz => (hF y z (hc.1 z hz)).1)
      rw [C.rSumL_const] at h
      have hz0 : C.rNMul ys.length O.zero = O.zero := C.rZMul_of_zero (Int.ofNat ys.length)
      rw [hz0] at h; exact h
    have h2 : O.le (C.rSumL (fun y1 => F y1 y) ys) O.zero := by
      have h := O.rSumL_le_rSumL _ (fun _ => O.zero) ys (fun z hz => (hF y z (hc.1 z hz)).2)
      rw [C.rSumL_const] at h
      have hz0 : C.rNMul ys.length O.zero = O.zero := C.rZMul_of_zero (Int.ofNat ys.length)
      rw [hz0] at h; exact h
    have hsum1 := O.add_le_add_left _ _ (F y y) h1
    rw [C.add_zero] at hsum1
    have hsum2 := O.add_le_add h2 ih
    rw [C.zero_add] at hsum2
    exact O.add_le_add hsum1 hsum2

/-- Musin's Lemma B over an arbitrary `ORing R`:
    For every linearly ordered ring `R`, every unit vector `x ∈ S³(R)`, and every kissing cap
    `Y ⊂ S³(R)` (`⟨y, y⟩ = 1`, `5 ⟨x, y⟩ < -3`, and `Y.Pairwise (2 ⟨y₁, y₂⟩ ≤ 1)`):
    `∑_{y ∈ Y} musinF500(⟨x, y⟩) ≤ 3110` (i.e. `∑ f₄(⟨x, y⟩) ≤ 311/50 = 6.22 < 6.226`). -/
theorem musin_cap_bound_3110_oring {R : Type} (O : ORing R) (x : Fin 4 → R) (Y : List (Fin 4 → R))
    (hx : dot4 O.toCRing x x = O.one)
    (hunit : ∀ y ∈ Y, dot4 O.toCRing y y = O.one)
    (hcap : ∀ y ∈ Y, O.lt (O.toCRing.rZMul 5 (dot4 O.toCRing x y)) (O.toCRing.ofInt (-3)))
    (hkiss : Y.Pairwise (fun a b => O.le (O.toCRing.rZMul 2 (dot4 O.toCRing a b)) O.one)) :
    O.le (O.toCRing.rSumL (fun y => musinF500 O.toCRing (dot4 O.toCRing x y)) Y)
         (O.toCRing.ofInt 3110) := by
  let C := O.toCRing
  let tOf (y : Fin 4 → R) : R := C.neg (dot4 C x y)
  let uOf (y : Fin 4 → R) : R := C.sub (C.rZMul 5 (tOf y)) (C.ofInt 4)
  have hu_sq : ∀ y ∈ Y, O.le O.zero (C.sub C.one (C.mul (uOf y) (uOf y))) := by
    intro y hy
    have ht_gt : O.lt (C.ofInt 3) (C.rZMul 5 (tOf y)) := by
      have hc := hcap y hy
      have hle := O.neg_le_neg hc.1
      have hne : C.neg (C.ofInt (-3)) ≠ C.neg (C.rZMul 5 (dot4 C x y)) := fun e =>
        hc.2 (by have := congrArg C.neg e; rw [C.neg_neg, C.neg_neg] at this; exact this.symm)
      have h3 : C.neg (C.ofInt (-3)) = C.ofInt 3 := by
        unfold CRing.ofInt; rw [← C.rZMul_neg]; rfl
      have h5t : C.neg (C.rZMul 5 (dot4 C x y)) = C.rZMul 5 (tOf y) := by
        dsimp only [tOf]; rw [← C.ofInt_mul, ← C.ofInt_mul, C.mul_neg]
      rw [h3, h5t] at hle hne
      exact ⟨hle, hne⟩
    have ht_le1 : O.le (tOf y) C.one := by
      have hcs := cauchy_schwarz_4d O x y
      rw [hx, hunit y hy, C.one_mul] at hcs
      have hsq : O.le (C.mul (tOf y) (tOf y)) (C.mul C.one C.one) := by
        dsimp only [tOf]; rw [C.neg_mul_neg, C.one_mul]; exact hcs
      exact O.le_of_sq_le_sq O.zero_lt_one.1 hsq
    have hu_lo : O.le O.zero (C.add C.one (uOf y)) := by
      have h1 : O.le (C.ofInt 3) (C.rZMul 5 (tOf y)) := ht_gt.1
      have h2 := O.sub_nonneg_iff.mpr h1
      have heq : C.add C.one (uOf y) = C.sub (C.rZMul 5 (tOf y)) (C.ofInt 3) := by
        dsimp only [uOf]
        let env : Nat → R := fun _ => tOf y
        have hn : pMerge (pConst 1) (pSub (pScale 5 (pVar 0)) (pConst 4)) =
                  pSub (pScale 5 (pVar 0)) (pConst 3) := rfl
        have h := cring_norm_eq C env _ _ hn
        simp only [evalNorm_pMerge, evalNorm_pSub, evalNorm_pScale, evalNorm_pConst, evalNorm_pVar] at h
        rw [show C.ofInt 1 = C.one from C.rZMul_one C.one] at h; exact h
      rw [heq]; exact h2
    have hu_hi : O.le O.zero (C.sub C.one (uOf y)) := by
      have h5 := O.mul_le_mul_of_nonneg_left (O.ofInt_nonneg 5 (by decide)) ht_le1
      rw [C.ofInt_mul, C.mul_one] at h5
      have h2 := O.sub_nonneg_iff.mpr h5
      have heq : C.sub C.one (uOf y) = C.sub (C.ofInt 5) (C.rZMul 5 (tOf y)) := by
        dsimp only [uOf]
        let env : Nat → R := fun _ => tOf y
        have hn : pSub (pConst 1) (pSub (pScale 5 (pVar 0)) (pConst 4)) =
                  pSub (pConst 5) (pScale 5 (pVar 0)) := rfl
        have h := cring_norm_eq C env _ _ hn
        simp only [evalNorm_pSub, evalNorm_pScale, evalNorm_pConst, evalNorm_pVar] at h
        rw [show C.ofInt 1 = C.one from C.rZMul_one C.one] at h; exact h
      rw [heq]; exact h2
    have hprod := O.mul_nonneg _ _ hu_lo hu_hi
    have hfac : C.mul (C.add C.one (uOf y)) (C.sub C.one (uOf y)) = C.sub C.one (C.mul (uOf y) (uOf y)) := by
      let env : Nat → R := fun _ => uOf y
      have heq : pMul (pMerge (pConst 1) (pVar 0)) (pSub (pConst 1) (pVar 0)) =
                 pSub (pConst 1) (pMul (pVar 0) (pVar 0)) := rfl
      have h := cring_norm_eq C env _ _ heq
      simp only [evalNorm_pMul, evalNorm_pMerge, evalNorm_pSub, evalNorm_pConst, evalNorm_pVar] at h
      rw [show C.ofInt 1 = C.one from C.rZMul_one C.one] at h; exact h
    rw [hfac] at hprod; exact hprod
  have hP1_w : ∀ y1 y2, P1_valR C (uOf y1) (uOf y2) (C.rZMul 2 (dot4 C y1 y2)) =
      C.rZMul 50 (dot4 C (projOrtho C x y1) (projOrtho C x y2)) := by
    intro y1 y2
    rw [dot4_projOrtho_pair C x y1 y2 hx]
    unfold P1_valR; dsimp only [uOf, tOf]
    have h4u : ∀ z, C.add (C.ofInt 4) (C.sub (C.rZMul 5 z) (C.ofInt 4)) = C.rZMul 5 z := fun z => by
      unfold CRing.sub; rw [C.add_comm (C.ofInt 4), C.add_assoc, C.add_comm (C.neg _), C.add_neg, C.add_zero]
    rw [h4u, h4u, C.rZMul_mul_rZMul, ← C.rZMul_mul_left, ← C.rZMul_mul_left,
        ← C.ofInt_mul 50, C.mul_sub, C.ofInt_mul, C.ofInt_mul]
    rfl
  have hR_w : ∀ y ∈ Y, R_valR C (uOf y) = C.rZMul 25 (dot4 C (projOrtho C x y) (projOrtho C x y)) := by
    intro y hy
    rw [dot4_projOrtho_norm_sq C x y hx (hunit y hy)]
    unfold R_valR; dsimp only [uOf, tOf]
    let env : Nat → R := fun _ => C.neg (dot4 C x y)
    have heq : pSub (pSub (pConst 9) (pScale 8 (pSub (pScale 5 (pVar 0)) (pConst 4))))
                    (pMul (pSub (pScale 5 (pVar 0)) (pConst 4)) (pSub (pScale 5 (pVar 0)) (pConst 4))) =
               pScale 25 (pSub (pConst 1) (pMul (pVar 0) (pVar 0))) := rfl
    have h := cring_norm_eq C env _ _ heq
    simp only [evalNorm_pSub, evalNorm_pScale, evalNorm_pMul, evalNorm_pConst, evalNorm_pVar] at h
    rw [show C.ofInt 1 = C.one from C.rZMul_one C.one] at h; exact h
  have hP2_A4 : ∀ y1 ∈ Y, ∀ y2 ∈ Y,
      C.rZMul 2500 (frob4 C (tensorA4 C x y1) (tensorA4 C x y2)) =
        C.rZMul 3 (P2_valR C (uOf y1) (uOf y2) (C.rZMul 2 (dot4 C y1 y2))) := by
    intro y1 hy1 y2 hy2
    rw [frob4_tensorA4_eq_P2 C x y1 y2 hx]
    unfold P2_valR
    rw [hP1_w y1 y2, hR_w y1 hy1, hR_w y2 hy2, C.rZMul_mul_rZMul, C.rZMul_mul_rZMul]
    let env : Nat → R := fun
      | 0 => C.mul (dot4 C (projOrtho C x y1) (projOrtho C x y2)) (dot4 C (projOrtho C x y1) (projOrtho C x y2))
      | _ => C.mul (dot4 C (projOrtho C x y1) (projOrtho C x y1)) (dot4 C (projOrtho C x y2) (projOrtho C x y2))
    have heq :
        pScale 2500 (pScale 3 (pSub (pScale 3 (pVar 0)) (pVar 1))) =
        pScale 3 (pSub (pScale 3 (pScale (50 * 50) (pVar 0))) (pScale 4 (pScale (25 * 25) (pVar 1)))) := rfl
    have h := cring_norm_eq C env _ _ heq
    simp only [evalNorm_pScale, evalNorm_pSub, evalNorm_pVar] at h; exact h
  let v0 : Nat → R := fun
    | 0 => C.one
    | a + 1 => C.rSumL (fun y => C.rPow (uOf y) a) Y
  have hQ0_nn : O.le O.zero (quadFormR C 5 M_M0 v0) := pd_M0_oring O v0
  have hQ0_exp : quadFormR C 5 M_M0 v0 =
      C.add (C.ofInt (getMatInt M_M0 0 0))
       (C.add (C.rZMul 2 (C.rSumL (fun y => C.rSum 4 (fun a => C.rZMul (getMatInt M_M0 0 (a + 1)) (C.rPow (uOf y) a))) Y))
              (C.rSumL (fun y1 => C.rSumL (fun y2 => C.rSum 4 (fun a => C.rSum 4 (fun b =>
                C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b))))) Y) Y)) := by
    unfold quadFormR
    have hsplit5 : ∀ F : Nat → R, C.rSum 5 F = C.add (F 0) (C.rSum 4 (fun a => F (a + 1))) := by
      intro F; simp only [CRing.rSum, C.zero_add, C.add_assoc]
    rw [hsplit5, hsplit5 (fun b => C.rZMul (getMatInt M_M0 0 b) (C.mul (v0 0) (v0 b)))]
    rw [C.rSum_congr 4 _ (fun a => C.add (C.rZMul (getMatInt M_M0 (a + 1) 0) (C.mul (v0 (a + 1)) (v0 0)))
        (C.rSum 4 (fun b => C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (v0 (a + 1)) (v0 (b + 1))))))
      (fun a _ => hsplit5 (fun b => C.rZMul (getMatInt M_M0 (a + 1) b) (C.mul (v0 (a + 1)) (v0 b))))]
    rw [C.rSum_add]
    have h00 : C.rZMul (getMatInt M_M0 0 0) (C.mul (v0 0) (v0 0)) = C.ofInt (getMatInt M_M0 0 0) := by
      dsimp only [v0]; rw [C.one_mul]; rfl
    have hswap : ∀ (m : Nat) (L : List (Fin 4 → R)) (g : (Fin 4 → R) → Nat → R),
        C.rSumL (fun y => C.rSum m (fun a => g y a)) L = C.rSum m (fun a => C.rSumL (fun y => g y a) L) := by
      intro m L g; induction L with
      | nil => exact (C.rSum_zero m).symm
      | cons y ys ih => show C.add (C.rSum m _) _ = C.rSum m (fun a => C.add _ _); rw [ih, ← C.rSum_add]
    have hrow0 : C.rSum 4 (fun b => C.rZMul (getMatInt M_M0 0 (b + 1)) (C.mul (v0 0) (v0 (b + 1)))) =
        C.rSumL (fun y => C.rSum 4 (fun a => C.rZMul (getMatInt M_M0 0 (a + 1)) (C.rPow (uOf y) a))) Y := by
      rw [hswap 4 Y]
      apply C.rSum_congr; intro a _
      dsimp only [v0]; rw [C.one_mul, ← C.ofInt_mul, ← C.rSumL_mul_left]
      apply C.rSumL_congr; intro y _; exact C.ofInt_mul _ _
    have hcol0 : C.rSum 4 (fun a => C.rZMul (getMatInt M_M0 (a + 1) 0) (C.mul (v0 (a + 1)) (v0 0))) =
        C.rSumL (fun y => C.rSum 4 (fun a => C.rZMul (getMatInt M_M0 0 (a + 1)) (C.rPow (uOf y) a))) Y := by
      rw [← hrow0]
      apply C.rSum_congr; intro a ha
      rw [getMat_M0_sym0 a ha, C.mul_comm]
    have hsubQ : C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (v0 (a + 1)) (v0 (b + 1))))) =
        C.rSumL (fun y1 => C.rSumL (fun y2 => C.rSum 4 (fun a => C.rSum 4 (fun b =>
          C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b))))) Y) Y := by
      rw [C.rSumL_congr _ _ Y (fun y1 _ => hswap 4 Y _), hswap 4 Y _]
      apply C.rSum_congr; intro a _
      rw [C.rSumL_congr _ _ Y (fun y1 _ => hswap 4 Y _), hswap 4 Y _]
      apply C.rSum_congr; intro b _
      dsimp only [v0]
      rw [← C.ofInt_mul, ← C.rSumL_mul_right, ← C.rSumL_mul_left]
      apply C.rSumL_congr; intro y1 _
      rw [← C.rSumL_mul_left, ← C.rSumL_mul_left]
      apply C.rSumL_congr; intro y2 _
      exact C.ofInt_mul _ _
    rw [h00, hrow0, hcol0, hsubQ]
    let S1 := C.rSumL (fun y => C.rSum 4 (fun a => C.rZMul (getMatInt M_M0 0 (a + 1)) (C.rPow (uOf y) a))) Y
    let S2 := C.rSumL (fun y1 => C.rSumL (fun y2 => C.rSum 4 (fun a => C.rSum 4 (fun b =>
      C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b))))) Y) Y
    have h2S : C.add S1 S1 = C.rZMul 2 S1 := by show C.add S1 S1 = C.add (C.add C.zero S1) S1; rw [C.zero_add]
    rw [C.add_assoc, ← C.add_assoc S1 S1, h2S]
  have hQ1_nn : O.le O.zero
      (C.rSumL (fun y1 => C.rSumL (fun y2 =>
        C.mul (dot4 C (projOrtho C x y1) (projOrtho C x y2))
              (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M1 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b)))))) Y) Y) := by
    let Ψ1 (y : Fin 4 → R) (c : Nat) : R := if hc : c < 4 then projOrtho C x y ⟨c, hc⟩ else C.zero
    have hpsi1 : ∀ y1 y2, C.rSum 4 (fun c => C.mul (Ψ1 y1 c) (Ψ1 y2 c)) = dot4 C (projOrtho C x y1) (projOrtho C x y2) := by
      intro y1 y2
      simp only [CRing.rSum, dot4, Ψ1, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
                 show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceDIte, C.zero_add, C.add_assoc]
      rfl
    have h := psd_kernel_double_sum_nonneg O 4 4 M_M1 (pd_M1_oring O) Ψ1 (fun y a => C.rPow (uOf y) a) Y
    dsimp only at h
    rw [C.rSumL_congr _ _ Y (fun y1 _ => C.rSumL_congr _ _ Y (fun y2 _ => by rw [hpsi1 y1 y2]))] at h
    exact h
  have hQ2_nn : O.le O.zero
      (C.rSumL (fun y1 => C.rSumL (fun y2 =>
        C.mul (frob4 C (tensorA4 C x y1) (tensorA4 C x y2))
              (C.rSum 3 (fun a => C.rSum 3 (fun b => C.rZMul (getMatInt M_M2 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b)))))) Y) Y) := by
    let Ψ2 (y : Fin 4 → R) (c : Nat) : R :=
      if hc : c < 16 then tensorA4 C x y ⟨c / 4, by omega⟩ ⟨c % 4, Nat.mod_lt c (by decide)⟩ else C.zero
    have hpsi2 : ∀ y1 y2, C.rSum 16 (fun c => C.mul (Ψ2 y1 c) (Ψ2 y2 c)) = frob4 C (tensorA4 C x y1) (tensorA4 C x y2) := by
      intro y1 y2
      simp only [CRing.rSum, frob4, dot4, Ψ2,
        show (0:Nat) < 16 by decide, show (1:Nat) < 16 by decide, show (2:Nat) < 16 by decide,
        show (3:Nat) < 16 by decide, show (4:Nat) < 16 by decide, show (5:Nat) < 16 by decide,
        show (6:Nat) < 16 by decide, show (7:Nat) < 16 by decide, show (8:Nat) < 16 by decide,
        show (9:Nat) < 16 by decide, show (10:Nat) < 16 by decide, show (11:Nat) < 16 by decide,
        show (12:Nat) < 16 by decide, show (13:Nat) < 16 by decide, show (14:Nat) < 16 by decide,
        show (15:Nat) < 16 by decide, ↓reduceDIte, C.zero_add, C.add_assoc]
      rfl
    have h := psd_kernel_double_sum_nonneg O 16 3 M_M2 (pd_M2_oring O) Ψ2 (fun y a => C.rPow (uOf y) a) Y
    dsimp only at h
    rw [C.rSumL_congr _ _ Y (fun y1 _ => C.rSumL_congr _ _ Y (fun y2 _ => by rw [hpsi2 y1 y2]))] at h
    exact h
  let linSum := C.rZMul (10000 * mul_M0) (C.rSumL (fun y => C.rSum 4 (fun a => C.rZMul (getMatInt M_M0 0 (a + 1)) (C.rPow (uOf y) a))) Y)
  let Fpair (y1 y2 : Fin 4 → R) : R := F_off_R C (uOf y1) (uOf y2) (C.rZMul 2 (dot4 C y1 y2))
  have hcomb_nn : O.le O.zero
      (C.rZMul 3 (C.add (C.ofInt (10 * D_glob * 3110))
                        (C.add linSum (C.rSumL (fun y1 => C.rSumL (fun y2 => Fpair y1 y2) Y) Y)))) := by
    have hnn3 : O.le O.zero
        (C.add (C.rZMul (15000 * mul_M0) (quadFormR C 5 M_M0 v0))
         (C.add (C.rZMul (15000 * mul_M1) (C.rSumL (fun y1 => C.rSumL (fun y2 =>
                  C.mul (dot4 C (projOrtho C x y1) (projOrtho C x y2))
                        (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M1 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b)))))) Y) Y))
                (C.rZMul (2500 * mul_M2) (C.rSumL (fun y1 => C.rSumL (fun y2 =>
                  C.mul (frob4 C (tensorA4 C x y1) (tensorA4 C x y2))
                        (C.rSum 3 (fun a => C.rSum 3 (fun b => C.rZMul (getMatInt M_M2 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b)))))) Y) Y)))) := by
      have hm : ∀ (z : Int) (x : R), 0 ≤ z → O.le O.zero x → O.le O.zero (C.rZMul z x) := fun z x hz hx => by
        rw [← C.ofInt_mul]; exact O.mul_nonneg _ _ (O.ofInt_nonneg z hz) hx
      exact O.add_nonneg (hm _ _ (by decide) hQ0_nn)
        (O.add_nonneg (hm _ _ (by decide) hQ1_nn) (hm _ _ (by decide) hQ2_nn))
    have hcomb_eq :
        C.add (C.rZMul (15000 * mul_M0) (quadFormR C 5 M_M0 v0))
         (C.add (C.rZMul (15000 * mul_M1) (C.rSumL (fun y1 => C.rSumL (fun y2 =>
                  C.mul (dot4 C (projOrtho C x y1) (projOrtho C x y2))
                        (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M1 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b)))))) Y) Y))
                (C.rZMul (2500 * mul_M2) (C.rSumL (fun y1 => C.rSumL (fun y2 =>
                  C.mul (frob4 C (tensorA4 C x y1) (tensorA4 C x y2))
                        (C.rSum 3 (fun a => C.rSum 3 (fun b => C.rZMul (getMatInt M_M2 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b)))))) Y) Y))) =
        C.rZMul 3 (C.add (C.ofInt (10 * D_glob * 3110))
                         (C.add linSum (C.rSumL (fun y1 => C.rSumL (fun y2 => Fpair y1 y2) Y) Y))) := by
      have hpull : ∀ (z : Int) (f : (Fin 4 → R) → (Fin 4 → R) → R),
          C.rZMul z (C.rSumL (fun y1 => C.rSumL (fun y2 => f y1 y2) Y) Y) =
          C.rSumL (fun y1 => C.rSumL (fun y2 => C.rZMul z (f y1 y2)) Y) Y := fun z f => by
        rw [← C.ofInt_mul, ← C.rSumL_mul_left]
        apply C.rSumL_congr; intro y1 _
        rw [← C.rSumL_mul_left]; apply C.rSumL_congr; intro y2 _; exact C.ofInt_mul z _
      rw [hQ0_exp, ← C.ofInt_mul, C.left_distrib, C.left_distrib, C.ofInt_mul, C.ofInt_mul, C.ofInt_mul]
      rw [← C.ofInt_mul 3, C.left_distrib, C.left_distrib, C.ofInt_mul, C.ofInt_mul, C.ofInt_mul]
      have hC0 : C.rZMul (15000 * mul_M0) (C.ofInt (getMatInt M_M0 0 0)) = C.rZMul 3 (C.ofInt (10 * D_glob * 3110)) := by
        unfold CRing.ofInt; rw [← C.rZMul_mul_left, ← C.rZMul_mul_left]
        have hc : (15000 * mul_M0) * getMatInt M_M0 0 0 = 3 * (10 * D_glob * 3110) := by decide +kernel
        rw [hc]
      have hL0 : C.rZMul (15000 * mul_M0) (C.rZMul 2 (C.rSumL (fun y => C.rSum 4 (fun a => C.rZMul (getMatInt M_M0 0 (a + 1)) (C.rPow (uOf y) a))) Y)) =
          C.rZMul 3 linSum := by
        dsimp only [linSum]; rw [← C.rZMul_mul_left, ← C.rZMul_mul_left]
        have hc : (15000 * mul_M0) * 2 = 3 * (10000 * mul_M0) := by decide +kernel
        rw [hc]
      have hD0 :
          C.add (C.rZMul (15000 * mul_M0) (C.rSumL (fun y1 => C.rSumL (fun y2 => C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b))))) Y) Y))
           (C.add (C.rZMul (15000 * mul_M1) (C.rSumL (fun y1 => C.rSumL (fun y2 => C.mul (dot4 C (projOrtho C x y1) (projOrtho C x y2)) (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M1 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b)))))) Y) Y))
                  (C.rZMul (2500 * mul_M2) (C.rSumL (fun y1 => C.rSumL (fun y2 => C.mul (frob4 C (tensorA4 C x y1) (tensorA4 C x y2)) (C.rSum 3 (fun a => C.rSum 3 (fun b => C.rZMul (getMatInt M_M2 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b)))))) Y) Y))) =
          C.rZMul 3 (C.rSumL (fun y1 => C.rSumL (fun y2 => Fpair y1 y2) Y) Y) := by
        rw [hpull, hpull, hpull, hpull, ← C.rSumL_add, ← C.rSumL_add]
        apply C.rSumL_congr; intro y1 hy1
        rw [← C.rSumL_add, ← C.rSumL_add]
        apply C.rSumL_congr; intro y2 hy2
        dsimp only [Fpair]; unfold F_off_R
        rw [← C.ofInt_mul 3, C.left_distrib, C.left_distrib, C.ofInt_mul 3, C.ofInt_mul 3, C.ofInt_mul 3]
        have ht0 : C.rZMul (15000 * mul_M0) (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b))))) =
            C.rZMul 3 (C.rZMul (5000 * mul_M0) (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M0 (a + 1) (b + 1)) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b)))))) := by
          rw [← C.rZMul_mul_left]
          have hc : (15000 * mul_M0 : Int) = 3 * (5000 * mul_M0) := by decide
          rw [hc]
        have ht1 : C.rZMul (15000 * mul_M1) (C.mul (dot4 C (projOrtho C x y1) (projOrtho C x y2)) (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M1 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b)))))) =
            C.rZMul 3 (C.rZMul (100 * mul_M1) (C.mul (P1_valR C (uOf y1) (uOf y2) (C.rZMul 2 (dot4 C y1 y2))) (C.rSum 4 (fun a => C.rSum 4 (fun b => C.rZMul (getMatInt M_M1 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b))))))) := by
          rw [← C.rZMul_mul_left]
          have hc : (15000 * mul_M1 : Int) = (3 * (100 * mul_M1)) * 50 := by decide
          rw [hc, C.rZMul_mul_left, ← C.rZMul_mul_assoc, ← hP1_w y1 y2]
        have ht2 : C.rZMul (2500 * mul_M2) (C.mul (frob4 C (tensorA4 C x y1) (tensorA4 C x y2)) (C.rSum 3 (fun a => C.rSum 3 (fun b => C.rZMul (getMatInt M_M2 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b)))))) =
            C.rZMul 3 (C.rZMul mul_M2 (C.mul (P2_valR C (uOf y1) (uOf y2) (C.rZMul 2 (dot4 C y1 y2))) (C.rSum 3 (fun a => C.rSum 3 (fun b => C.rZMul (getMatInt M_M2 a b) (C.mul (C.rPow (uOf y1) a) (C.rPow (uOf y2) b))))))) := by
          rw [← C.rZMul_mul_left]
          have hc : (2500 * mul_M2 : Int) = mul_M2 * 2500 := by decide
          rw [hc, C.rZMul_mul_left, ← C.rZMul_mul_assoc, hP2_A4 y1 hy1 y2 hy2,
              C.rZMul_mul_assoc, ← C.rZMul_mul_left, Int.mul_comm mul_M2 3, C.rZMul_mul_left]
        rw [ht0, ht1, ht2]
      rw [hC0, C.add_assoc, C.add_assoc, hL0, hD0]
    rw [hcomb_eq] at hnn3; exact hnn3
  have hinner_nn : O.le O.zero
      (C.add (C.ofInt (10 * D_glob * 3110))
             (C.add linSum (C.rSumL (fun y1 => C.rSumL (fun y2 => Fpair y1 y2) Y) Y))) := by
    rw [← C.ofInt_mul] at hcomb_nn
    exact O.nonneg_of_pos_mul_nonneg (O.ofInt_pos 3 (by decide)) hcomb_nn
  have hoff_le : O.le (C.rSumL (fun y1 => C.rSumL (fun y2 => Fpair y1 y2) Y) Y)
                      (C.rSumL (fun y => Fpair y y) Y) := by
    have hpw' : Y.Pairwise (fun a b => a ∈ Y ∧ b ∈ Y ∧ O.le (C.rZMul 2 (dot4 C a b)) O.one) := by
      have hgen : ∀ L : List (Fin 4 → R), (∀ z ∈ L, z ∈ Y) →
          L.Pairwise (fun a b => O.le (C.rZMul 2 (dot4 C a b)) O.one) →
          L.Pairwise (fun a b => a ∈ Y ∧ b ∈ Y ∧ O.le (C.rZMul 2 (dot4 C a b)) O.one) := by
        intro L hsub hL; induction L with
        | nil => exact List.Pairwise.nil
        | cons a as ih =>
          have hc := List.pairwise_cons.mp hL
          exact List.pairwise_cons.mpr ⟨fun b hb => ⟨hsub a List.mem_cons_self, hsub b (List.mem_cons_of_mem a hb), hc.1 b hb⟩,
            ih (fun z hz => hsub z (List.mem_cons_of_mem a hz)) hc.2⟩
      exact hgen Y (fun _ hz => hz) hkiss
    apply dsum_le_diag_of_pairwise O Fpair (fun a b => a ∈ Y ∧ b ∈ Y ∧ O.le (C.rZMul 2 (dot4 C a b)) O.one) _ Y hpw'
    intro a b ⟨ha, hb, hab⟩
    have hpair_one : ∀ p q : Fin 4 → R, p ∈ Y → q ∈ Y → O.le (C.rZMul 2 (dot4 C p q)) O.one → O.le (Fpair p q) O.zero := by
      intro p q hp hq hpq
      have hv : O.le O.zero (C.sub O.one (C.rZMul 2 (dot4 C p q))) := O.sub_nonneg_iff.mpr hpq
      have hg : O.le O.zero (Hgram_valR C (uOf p) (uOf q) (C.rZMul 2 (dot4 C p q))) := by
        unfold Hgram_valR
        rw [hP1_w p q, hR_w p hp, hR_w q hq, C.rZMul_mul_rZMul, C.rZMul_mul_rZMul, ← C.rZMul_mul_left]
        have heq : C.sub (C.rZMul (4 * (25 * 25)) (C.mul (dot4 C (projOrtho C x p) (projOrtho C x p)) (dot4 C (projOrtho C x q) (projOrtho C x q))))
                         (C.rZMul (50 * 50) (C.mul (dot4 C (projOrtho C x p) (projOrtho C x q)) (dot4 C (projOrtho C x p) (projOrtho C x q)))) =
                   C.mul (C.ofInt 2500) (C.sub (C.mul (dot4 C (projOrtho C x p) (projOrtho C x p)) (dot4 C (projOrtho C x q) (projOrtho C x q)))
                                               (C.mul (dot4 C (projOrtho C x p) (projOrtho C x q)) (dot4 C (projOrtho C x p) (projOrtho C x q)))) := by
          rw [C.mul_sub, C.ofInt_mul, C.ofInt_mul]; rfl
        rw [heq]
        exact O.mul_nonneg _ _ (O.ofInt_nonneg 2500 (by decide))
          (O.sub_nonneg_iff.mpr (cauchy_schwarz_4d O (projOrtho C x p) (projOrtho C x q)))
      exact off_ineq_oring O (uOf p) (uOf q) (C.rZMul 2 (dot4 C p q)) hv hg (hu_sq p hp) (hu_sq q hq)
    exact ⟨hpair_one a b ha hb hab, hpair_one b a hb ha (by rw [dot4_comm]; exact hab)⟩
  have hdiag_sum : O.le (C.add (C.rZMul (10 * D_glob) (C.rSumL (fun y => musinF500 C (dot4 C x y)) Y))
                               (C.add linSum (C.rSumL (fun y => Fpair y y) Y))) O.zero := by
    dsimp only [linSum]
    rw [← C.ofInt_mul (10 * D_glob), ← C.rSumL_mul_left, ← C.ofInt_mul (10000 * mul_M0), ← C.rSumL_mul_left,
        ← C.rSumL_add, ← C.rSumL_add]
    have hle : O.le (C.rSumL (fun y => C.add (C.mul (C.ofInt (10 * D_glob)) (musinF500 C (dot4 C x y)))
        (C.add (C.mul (C.ofInt (10000 * mul_M0)) (C.rSum 4 (fun a => C.rZMul (getMatInt M_M0 0 (a + 1)) (C.rPow (uOf y) a)))) (Fpair y y))) Y)
        (C.rSumL (fun _ => O.zero) Y) := by
      apply O.rSumL_le_rSumL; intro y hy
      rw [C.ofInt_mul (10 * D_glob), C.ofInt_mul (10000 * mul_M0)]
      have hP1d : P1_valR C (uOf y) (uOf y) (C.rZMul 2 (dot4 C y y)) = C.rZMul 2 (R_valR C (uOf y)) := by
        rw [hP1_w y y, hR_w y hy, ← C.rZMul_mul_left]; rfl
      have hP2d : P2_valR C (uOf y) (uOf y) (C.rZMul 2 (dot4 C y y)) = C.rZMul 8 (C.mul (R_valR C (uOf y)) (R_valR C (uOf y))) := by
        unfold P2_valR; rw [hP1d, C.rZMul_mul_rZMul, ← C.rZMul_mul_left]
        unfold CRing.sub; rw [← C.rZMul_neg, ← C.rZMul_add]; rfl
      have hmatch : C.add (C.rZMul (10000 * mul_M0) (C.rSum 4 (fun a => C.rZMul (getMatInt M_M0 0 (a + 1)) (C.rPow (uOf y) a)))) (Fpair y y) =
          D_diag_R C (uOf y) := by
        dsimp only [Fpair]; unfold F_off_R D_diag_R
        rw [hP1d, hP2d, C.rZMul_mul_assoc, C.rZMul_mul_assoc, ← C.rZMul_mul_left, ← C.rZMul_mul_left]
        have hc1 : (100 * mul_M1) * 2 = 200 * mul_M1 := by decide +kernel
        have hc2 : mul_M2 * 8 = 8 * mul_M2 := by decide +kernel
        rw [hc1, hc2]
      rw [hmatch]
      have hd := diag_ineq_oring O (tOf y) (hu_sq y hy)
      dsimp only [tOf] at hd
      rw [C.neg_neg] at hd
      exact hd
    rw [C.rSumL_const] at hle
    have hz0 : C.rNMul Y.length O.zero = O.zero := C.rZMul_of_zero (Int.ofNat Y.length)
    rw [hz0] at hle; exact hle
  have hchain1 : O.le O.zero (C.add (C.ofInt (10 * D_glob * 3110)) (C.add linSum (C.rSumL (fun y => Fpair y y) Y))) :=
    O.le_trans _ _ _ hinner_nn (O.add_le_add_left _ _ _ (O.add_le_add_left _ _ _ hoff_le))
  have hchain2 : O.le O.zero
      (C.mul (C.ofInt (10 * D_glob)) (C.sub (C.ofInt 3110) (C.rSumL (fun y => musinF500 C (dot4 C x y)) Y))) := by
    have hdiff : O.le (C.rZMul (10 * D_glob) (C.rSumL (fun y => musinF500 C (dot4 C x y)) Y))
                      (C.ofInt (10 * D_glob * 3110)) := by
      have h1 := O.add_le_add hdiag_sum hchain1
      rw [C.zero_add, C.add_zero] at h1
      have h2 := O.add_le_add_right (C.neg (C.add linSum (C.rSumL (fun y => Fpair y y) Y))) h1
      rw [C.add_assoc, C.add_neg, C.add_zero, C.add_assoc, C.add_neg, C.add_zero] at h2
      exact h2
    have hsub := O.sub_nonneg_iff.mpr hdiff
    have hrew : C.mul (C.ofInt (10 * D_glob)) (C.sub (C.ofInt 3110) (C.rSumL (fun y => musinF500 C (dot4 C x y)) Y)) =
        C.sub (C.ofInt (10 * D_glob * 3110)) (C.rZMul (10 * D_glob) (C.rSumL (fun y => musinF500 C (dot4 C x y)) Y)) := by
      rw [C.mul_sub, C.ofInt_mul (10 * D_glob), C.ofInt_mul (10 * D_glob)]
      have h3110 : C.rZMul (10 * D_glob) (C.ofInt 3110) = C.ofInt (10 * D_glob * 3110) := by
        unfold CRing.ofInt; rw [← C.rZMul_mul_left]
      rw [h3110]
    rw [hrew]; exact hsub
  exact O.sub_nonneg_iff.mp (O.nonneg_of_pos_mul_nonneg (O.ofInt_pos (10 * D_glob) (by decide +kernel)) hchain2)



/-- Decidable antipodal cap membership test 5 ⟨x, y⟩ < -3 over any ORing R. -/
def isCapVec4 {R : Type} (O : ORing R) (x y : Fin 4 → R) : Bool :=
  match O.decLe (O.toCRing.ofInt (-3)) (O.toCRing.rZMul 5 (O.toCRing.dot 4 x y)) with
  | isTrue _ => false
  | isFalse _ => true

/-- Musin's reduction to Lemma B over every ORing R, driven by UniversalGegenbauer at d = 4. -/
theorem musin_kissing4_le_24_of_cap_bound_oring {R : Type} (O : ORing R) (B : Int) (hB : B < 3113)
    (X : List (Fin 4 → R)) (hK : IsUnitKissingRing 4 O X)
    (hcap : ∀ x ∈ X,
      O.le (O.toCRing.rSumL (fun y => musinF500 O.toCRing (O.toCRing.dot 4 x y)) (X.filter (isCapVec4 O x)))
           (O.toCRing.ofInt B)) :
    X.length ≤ 24 := by
  let C := O.toCRing
  let isCap := isCapVec4 O
  have hnoncap_le_of_all_kiss : ∀ (x : Fin 4 → R) (L : List (Fin 4 → R)),
      (∀ y ∈ L, O.le (C.rZMul 2 (C.dot 4 x y)) O.one) →
      O.le (C.rSumL (fun y => musinF500 C (C.dot 4 x y)) (L.filter (fun y => !(isCap x y)))) O.zero := by
    intro x L hLk
    have hmem_noncap : ∀ y ∈ L.filter (fun y => !(isCap x y)), O.le (musinF500 C (C.dot 4 x y)) O.zero := by
      intro y hy
      have hm := List.mem_filter.mp hy
      have hhi := hLk y hm.1
      have hlo : O.le (C.ofInt (-3)) (C.rZMul 5 (C.dot 4 x y)) := by
        have hf := hm.2; dsimp only [isCap, isCapVec4] at hf
        cases hd : O.decLe (C.ofInt (-3)) (C.rZMul 5 (C.dot 4 x y)) with
        | isTrue h => exact h
        | isFalse _ => rw [hd] at hf; cases hf
      exact musinF_nonpos_oring O (C.dot 4 x y) hlo hhi
    have hle := O.rSumL_le_rSumL (fun y => musinF500 C (C.dot 4 x y)) (fun _ => O.zero)
      (L.filter (fun y => !(isCap x y))) hmem_noncap
    rw [C.rSumL_const, C.rNMul_of_zero] at hle
    exact hle
  have hnoncap_le : ∀ (L : List (Fin 4 → R)),
      (∀ y ∈ L, C.dot 4 y y = O.one) →
      L.Pairwise (fun a b => O.le (C.rZMul 2 (C.dot 4 a b)) O.one) →
      ∀ x ∈ L, O.le (C.rSumL (fun y => musinF500 C (C.dot 4 x y)) (L.filter (fun y => !(isCap x y)))) (C.ofInt 9387) := by
    intro L hLu hLpw
    induction L with
    | nil => intro _ hx; cases hx
    | cons a as ih =>
      have hc := List.pairwise_cons.mp hLpw
      intro x hx
      rcases List.mem_cons.mp hx with hxa | hxas
      · rw [hxa]
        have hdiag_nc : isCap a a = false := by
          have haa : C.dot 4 a a = O.one := hLu a List.mem_cons_self
          have h5ge : O.le (C.ofInt (-3)) (C.rZMul 5 O.one) := O.ofInt_le_ofInt (by decide)
          dsimp only [isCap, isCapVec4]
          cases hd : O.decLe (C.ofInt (-3)) (C.rZMul 5 (C.dot 4 a a)) with
          | isTrue _ => rfl
          | isFalse hno => rw [haa] at hno; exact absurd h5ge hno
        have hflt : List.filter (fun y => !(isCap a y)) (a :: as) = a :: List.filter (fun y => !(isCap a y)) as := by
          simp only [List.filter, hdiag_nc, Bool.not_false]
        rw [hflt]
        show O.le (C.add (musinF500 C (C.dot 4 a a))
                         (C.rSumL (fun y => musinF500 C (C.dot 4 a y)) (as.filter (fun y => !(isCap a y)))))
                  (C.ofInt 9387)
        rw [hLu a List.mem_cons_self, musinF_diag C]
        have htail := hnoncap_le_of_all_kiss a as hc.1
        have h := O.add_le_add_left _ _ (C.ofInt 9387) htail
        rw [C.add_zero] at h; exact h
      · have htail := ih (fun y hy => hLu y (List.mem_cons_of_mem a hy)) hc.2 x hxas
        cases hfa : !(isCap x a) <;> simp only [List.filter, hfa]
        · exact htail
        · show O.le (C.add (musinF500 C (C.dot 4 x a))
                           (C.rSumL (fun y => musinF500 C (C.dot 4 x y)) (as.filter (fun y => !(isCap x y)))))
                    (C.ofInt 9387)
          have hhi : O.le (C.rZMul 2 (C.dot 4 x a)) O.one := by rw [C.dot_comm]; exact hc.1 x hxas
          have hlo : O.le (C.ofInt (-3)) (C.rZMul 5 (C.dot 4 x a)) := by
            dsimp only [isCap, isCapVec4] at hfa
            cases hd : O.decLe (C.ofInt (-3)) (C.rZMul 5 (C.dot 4 x a)) with
            | isTrue h => exact h
            | isFalse _ => rw [hd] at hfa; cases hfa
          have ha_np := musinF_nonpos_oring O (C.dot 4 x a) hlo hhi
          have h := O.add_le_add ha_np htail
          rw [C.zero_add] at h; exact h
  have hrow : ∀ x ∈ X, O.le (C.rSumL (fun y => musinF500 C (C.dot 4 x y)) X) (C.ofInt (B + 9387)) := by
    intro x hx
    rw [C.rSumL_filter_split (fun y => musinF500 C (C.dot 4 x y)) (isCap x) X]
    have h := O.add_le_add (hcap x hx) (hnoncap_le X hK.1 hK.2 x hx)
    have hBsum : C.add (C.ofInt B) (C.ofInt 9387) = C.ofInt (B + 9387) :=
      (C.rZMul_add B 9387 O.one).symm
    rw [hBsum] at h; exact h
  have hupper : O.le (C.rSumL (fun x => C.rSumL (fun y => musinF500 C (C.dot 4 x y)) X) X)
                     (C.rNMul X.length (C.ofInt (B + 9387))) := by
    have h := O.rSumL_le_rSumL _ (fun _ => C.ofInt (B + 9387)) X hrow
    rw [C.rSumL_const] at h; exact h
  have hlower := musinF_delsarte_lower_oring O X hK.1
  have hcomb := O.le_trans _ _ _ hlower hupper
  by_cases hle24 : X.length ≤ 24
  · exact hle24
  · exfalso
    have h25 : 25 ≤ X.length := by omega
    have hdiff_pos : (0 : Int) < (500 * (X.length * X.length) : Nat) - (X.length : Int) * (B + 9387) := by
      have h1 : B + 9387 ≤ 12499 := by omega
      have h2 : (X.length : Int) * (B + 9387) ≤ (X.length : Int) * 12499 :=
        Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg X.length)
      have h3 : (X.length : Int) * 12500 ≤ (X.length : Int) * (500 * (X.length : Int)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg X.length)
      have h4 : ((500 * (X.length * X.length) : Nat) : Int) = (X.length : Int) * (500 * (X.length : Int)) := by
        rw [Int.natCast_mul, Int.natCast_mul, Int.mul_left_comm]; rfl
      omega
    have hpos_R : O.lt O.zero (C.ofInt (((500 * (X.length * X.length) : Nat) : Int) - (X.length : Int) * (B + 9387))) :=
      O.ofInt_pos _ hdiff_pos
    have hrew : C.ofInt (((500 * (X.length * X.length) : Nat) : Int) - (X.length : Int) * (B + 9387)) =
        C.sub (C.rNMul (500 * (X.length * X.length)) O.one) (C.rNMul X.length (C.ofInt (B + 9387))) := by
      unfold CRing.ofInt CRing.sub
      rw [Int.sub_eq_add_neg, C.rZMul_add, C.rZMul_neg, C.rZMul_mul_left]
      rfl
    rw [hrew] at hpos_R
    have hlt := O.sub_pos_iff.mp hpos_R
    exact O.lt_irrefl _ (O.lt_of_lt_of_le hlt hcomb)

/-- **Theorem (kissing4_le_24_oring):** Over every linearly ordered commutative ring O : ORing R,
    every finite unit-sphere kissing configuration in R⁴ has at most 24 vectors. -/
theorem kissing4_le_24_oring {R : Type} (O : ORing R)
    (X : List (Fin 4 → R)) (hK : IsUnitKissingRing 4 O X) :
    X.length ≤ 24 := by
  apply musin_kissing4_le_24_of_cap_bound_oring O 3110 (by decide) X hK
  intro x hx
  let Y := X.filter (isCapVec4 O x)
  have hY_unit : ∀ y ∈ Y, dot4 O.toCRing y y = O.one := fun y hy => by
    rw [dot4_eq_dot]; exact hK.1 y (List.mem_filter.mp hy).1
  have hY_cap : ∀ y ∈ Y, O.lt (O.toCRing.rZMul 5 (dot4 O.toCRing x y)) (O.toCRing.ofInt (-3)) := by
    intro y hy
    rw [dot4_eq_dot]
    have hf := (List.mem_filter.mp hy).2
    dsimp only [isCapVec4] at hf
    cases hd : O.decLe (O.toCRing.ofInt (-3)) (O.toCRing.rZMul 5 (O.toCRing.dot 4 x y)) with
    | isTrue _ => rw [hd] at hf; cases hf
    | isFalse hnot =>
      rcases O.le_total (O.toCRing.rZMul 5 (O.toCRing.dot 4 x y)) (O.toCRing.ofInt (-3)) with hle | hge
      · exact ⟨hle, fun he => hnot (he ▸ O.le_refl _)⟩
      · exact absurd hge hnot
  have hY_kiss : Y.Pairwise (fun a b => O.le (O.toCRing.rZMul 2 (dot4 O.toCRing a b)) O.one) := by
    have hpf : ∀ (L : List (Fin 4 → R)),
        L.Pairwise (fun a b => O.le (O.toCRing.rZMul 2 (O.toCRing.dot 4 a b)) O.one) →
        (L.filter (isCapVec4 O x)).Pairwise (fun a b => O.le (O.toCRing.rZMul 2 (dot4 O.toCRing a b)) O.one) := by
      intro L hL; induction L with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
        have hc := List.pairwise_cons.mp hL
        cases h : isCapVec4 O x a <;> simp only [List.filter, h]
        · exact ih hc.2
        · exact List.pairwise_cons.mpr ⟨fun b hb => by
            rw [dot4_eq_dot]; exact hc.1 b (List.mem_filter.mp hb).1, ih hc.2⟩
    exact hpf X hK.2
  have hcap := musin_cap_bound_3110_oring O x Y (by rw [dot4_eq_dot]; exact hK.1 x hx) hY_unit hY_cap hY_kiss
  have hrew : O.toCRing.rSumL (fun y => musinF500 O.toCRing (O.toCRing.dot 4 x y)) Y =
      O.toCRing.rSumL (fun y => musinF500 O.toCRing (dot4 O.toCRing x y)) Y :=
    O.toCRing.rSumL_congr _ _ Y (fun y _ => by rw [dot4_eq_dot])
  rw [hrew]
  exact hcap

end UnifiedKissing
