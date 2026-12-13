/-
SPDX-License-Identifier: Apache-2.0

New Original Theorems — Nonlinear CAT(0) Local-to-Global Trickling-Down,
2-Step Energy Contraction, Multiplicative Global Poincare Boosting,
Barycentric Spectral Gap, Harmonic Fixed-Point Rigidity, and Sturm Variance Decay.

100% Choice-Free, Zero-Axiom Lean 4 (`0` Classical.choice, `0` propext,
`0` Quot.sound, `0` sorryAx, `0` Mathlib).
-/

import HdxLocalToGlobalCat0.Core
import HdxLocalToGlobalCat0.LinkSpectralLinear

namespace HdxLocalToGlobalCat0.NonlinearCat0HDX

open HdxLocalToGlobalCat0.Core
open HdxLocalToGlobalCat0.LinkSpectralLinear

/-! ## 1. Weighted Metric Triangle Inequality over `Z` (Zero Axioms) -/

/-- Exact integer weighted squared-triangle inequality:
    If `0 <= a`, `0 <= b`, `0 < p`, `0 < q`, and `(a + b - c)^2 <= 4 a b`, then
      `p * q * c <= (p + q) * (q * a + p * b)`.
    Equivalently, setting `theta = p / q`: `c <= (1 + 1/theta) a + (1 + theta) b`. -/
theorem z_weighted_tri_2_exact {a b c p q : Z}
    (ha : zLe zZero a) (hb : zLe zZero b) (_hp : zLt zZero p) (_hq : zLt zZero q)
    (htri : zLe ((a + b - c) * (a + b - c)) (zOfNat 4 * (a * b))) :
    zLe (p * q * c) ((p + q) * (q * a + p * b)) := by
  let t := c - (a + b)
  have ht_sq : zLe (t * t) (zOfNat 4 * (a * b)) := by
    have hneg : zEq (a + b - c) (-t) := by
      unfold t
      rw [zSub_eq_add_neg, zSub_eq_add_neg, zNeg_add, zNeg_neg, zAdd_comm]
      exact zEq_refl _
    have hsq := zEq_mul_congr hneg hneg
    rw [zNeg_mul_neg] at hsq
    exact zLe_of_zEq_left (zEq_symm hsq) htri
  have hrhs_nn : zLe zZero (q * q * a + p * p * b) := by
    have t1 : zLe zZero (q * q * a) := zMul_nonneg (zSq_nonneg q) ha
    have t2 : zLe zZero (p * p * b) := zMul_nonneg (zSq_nonneg p) hb
    have hsum := zLe_add t1 t2
    rw [zAdd_zero] at hsum
    exact hsum
  have hsq_bound : zLe ((p * q * t) * (p * q * t)) ((q * q * a + p * p * b) * (q * q * a + p * p * b)) := by
    have hdiff_sq : zLe zZero ((q * q * a - p * p * b) * (q * q * a - p * p * b)) := zSq_nonneg _
    have hpq2_nn : zLe zZero ((p * q) * (p * q)) := zSq_nonneg _
    have hrem_nn : zLe zZero ((p * q) * (p * q) * (zOfNat 4 * (a * b) - t * t)) :=
      zMul_nonneg hpq2_nn (zSub_nonneg_of_le ht_sq)
    have htot_nn : zLe zZero ((q * q * a - p * p * b) * (q * q * a - p * p * b) +
                              (p * q) * (p * q) * (zOfNat 4 * (a * b) - t * t)) := by
      have hs := zLe_add hdiff_sq hrem_nn; rw [zAdd_zero] at hs; exact hs
    -- Identity: (X + Y)^2 - (pqt)^2 = (X - Y)^2 + (pq)^2 * (4ab - t^2)
    have hident : zEq ((q * q * a + p * p * b) * (q * q * a + p * p * b) - (p * q * t) * (p * q * t))
                      ((q * q * a - p * p * b) * (q * q * a - p * p * b) +
                       (p * q) * (p * q) * (zOfNat 4 * (a * b) - t * t)) := by
      let X := q * q * a
      let Y := p * p * b
      change zEq ((X + Y) * (X + Y) - (p * q * t) * (p * q * t))
                 ((X - Y) * (X - Y) + (p * q) * (p * q) * (zOfNat 4 * (a * b) - t * t))
      have h4XY : zOfNat 4 * (X * Y) = (p * q) * (p * q) * (zOfNat 4 * (a * b)) := by
        unfold X Y
        rw [zMul_comm (zOfNat 4) (a * b), ← zMul_assoc ((p * q) * (p * q)),
            zMul_comm ((p * q) * (p * q) * (a * b)) (zOfNat 4)]
        apply congrArg (zOfNat 4 * ·)
        rw [zMul4_swap (q * q) a (p * p) b, zMul_comm (q * q) (p * p),
            zMul4_swap p q p q]
      have hT : (p * q * t) * (p * q * t) = (p * q) * (p * q) * (t * t) :=
        zMul4_swap (p * q) t (p * q) t
      rw [zMul_sub ((p * q) * (p * q)), ← h4XY, ← hT]
      -- Need: (X+Y)^2 - T = (X-Y)^2 + (4XY - T)
      -- Note: it suffices to show (X+Y)^2 = (X-Y)^2 + 4XY!
      have hXY : zEq ((X + Y) * (X + Y)) ((X - Y) * (X - Y) + zOfNat 4 * (X * Y)) := by
        rw [zAdd_mul, zMul_add, zMul_add, zSub_mul, zMul_sub, zMul_sub, zMul_comm Y X]
        have h4 : zOfNat 4 * (X * Y) = (X * Y + X * Y) + (X * Y + X * Y) := by
          change ((zOne + zOne) + (zOne + zOne)) * (X * Y) = (X * Y + X * Y) + (X * Y + X * Y)
          rw [zAdd_mul, zAdd_mul, zOne_mul]
        rw [h4]
        -- Expand (X*X - XY) - (XY - Y*Y) + ((XY + XY) + (XY + XY))
        rw [zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg, zNeg_add, zNeg_neg]
        have hR : ((X * X + -(X * Y)) + (-(X * Y) + Y * Y)) + ((X * Y + X * Y) + (X * Y + X * Y)) =
            ((X * X + X * Y) + (X * Y + Y * Y)) + ((X * Y + -(X * Y)) + (X * Y + -(X * Y))) := by
          cases (X * X) with
          | mk x1 x2 =>
          cases (X * Y) with
          | mk y1 y2 =>
          cases (Y * Y) with
          | mk z1 z2 =>
            change Z.mk (x1 + y2 + (y2 + z1) + (y1 + y1 + (y1 + y1)))
                        (x2 + y1 + (y1 + z2) + (y2 + y2 + (y2 + y2))) =
                   Z.mk (x1 + y1 + (y1 + z1) + (y1 + y2 + (y1 + y2)))
                        (x2 + y2 + (y2 + z2) + (y2 + y1 + (y2 + y1)))
            have hA : ∀ a b c d : Nat,
                (a + c) + (c + d) + ((b + b) + (b + b)) =
                (a + b) + (b + d) + ((b + c) + (b + c)) := by
              intro a b c d
              rw [n_add_comm c d, n_add_comm b d,
                  n_add_add_add_comm a c d c, n_add_add_add_comm a b d b,
                  n_add_assoc (a + d) (c + c), n_add_assoc (a + d) (b + b)]
              apply congrArg ((a + d) + ·)
              rw [n_add_add_add_comm b c b c, n_add_comm (b + b) (c + c)]
              rw [← n_add_assoc (c + c) (b + b) (b + b), n_add_comm (c + c) (b + b),
                  n_add_assoc (b + b) (c + c) (b + b), n_add_comm (c + c) (b + b)]
            rw [hA x1 y1 y2 z1, hA x2 y2 y1 z2]
        rw [hR]
        have hc := zAdd_neg_self_eq_zero (X * Y)
        have hcc := zEq_add_congr hc hc
        rw [zAdd_zero] at hcc
        have hfin := zEq_add_congr (zEq_refl ((X * X + X * Y) + (X * Y + Y * Y))) hcc
        rw [zAdd_zero] at hfin
        exact zEq_symm hfin
      have hsub := zEq_sub_congr hXY (zEq_refl ((p * q * t) * (p * q * t)))
      rw [zSub_eq_add_neg ((X - Y) * (X - Y) + zOfNat 4 * (X * Y)),
          zAdd_assoc ((X - Y) * (X - Y)), ← zSub_eq_add_neg (zOfNat 4 * (X * Y))] at hsub
      exact hsub
    exact zLe_of_sub_nonneg (zLe_of_zEq_right htot_nn (zEq_symm hident))
  have hlin : zLe (p * q * t) (q * q * a + p * p * b) :=
    zLe_of_sq_le_sq_nonneg hrhs_nn hsq_bound
  -- p*q*t = p*q*c - p*q*(a+b), and (p+q)*(q*a + p*b) = q*q*a + p*p*b + p*q*(a+b)
  have hpt : p * q * t = p * q * c - p * q * (a + b) := zMul_sub (p * q) c (a + b)
  rw [hpt] at hlin
  have hbase : (q * q * a + p * p * b) + p * q * (a + b) = (p + q) * (q * a + p * b) := by
    rw [zAdd_mul p q (q * a + p * b), zMul_add p (q * a) (p * b), zMul_add q (q * a) (p * b),
        zMul_add (p * q) a b]
    have e1 : p * (q * a) = p * q * a := (zMul_assoc p q a).symm
    have e2 : q * (p * b) = p * q * b := by rw [← zMul_assoc, zMul_comm q p]
    have e3 : q * (q * a) = q * q * a := (zMul_assoc q q a).symm
    have e4 : p * (p * b) = p * p * b := (zMul_assoc p p b).symm
    rw [e1, e2, e3, e4]
    rw [zAdd_comm (p * q * a) (p * p * b), zAdd_comm (q * q * a) (p * q * b)]
    -- LHS: (qqa + ppb) + (pqa + pqb), RHS: (ppb + pqa) + (pqb + qqa)
    rw [zAdd_assoc (q * q * a) (p * p * b), ← zAdd_assoc (p * p * b) (p * q * a),
        zAdd_comm (q * q * a) (p * p * b + p * q * a + p * q * b),
        zAdd_assoc (p * p * b + p * q * a) (p * q * b) (q * q * a)]
  have hfinal := zLe_sub_iff_add hlin
  rw [hbase] at hfinal
  exact hfinal

/-! ## 2. Non-Degenerate Ordered-Field CAT(0) Space `RatCat0Sq` (Zero Axioms) -/

/-- Constructive ordered-field CAT(0) squared-metric space over `QRat` (zero axioms). -/
structure RatCat0Sq (V : Type) where
  d2 : V → V → QRat
  d2_nonneg : ∀ x y, qLe qZero (d2 x y)
  d2_symm : ∀ x y, qEq (d2 x y) (d2 y x)
  d2_self : ∀ x, qEq (d2 x x) qZero
  sq_tri : ∀ x y z,
    qLe (qSq (qSub (qAdd (d2 x y) (d2 y z)) (d2 x z))) (qSmulNat 4 (qMul (d2 x y) (d2 y z)))
  geod : (ln ld : Nat) → ln ≤ ld → 0 < ld → V → V → V
  cn_ineq : ∀ (ln ld : Nat) (h1 : ln ≤ ld) (hpos : 0 < ld) (x y z : V),
    qLe (qAdd (qSmulNat (ld * ld) (d2 x (geod ln ld h1 hpos y z)))
              (qSmulNat (ln * (ld - ln)) (d2 y z)))
        (qAdd (qSmulNat (ld * (ld - ln)) (d2 x y))
              (qSmulNat (ld * ln) (d2 x z)))
  geod_convex : ∀ (ln ld : Nat) (h1 : ln ≤ ld) (hpos : 0 < ld) (c m n : V),
    qLe (qSmulNat (ld * ld) (d2 (geod ln ld h1 hpos c m) (geod ln ld h1 hpos c n)))
        (qSmulNat (ln * ln) (d2 m n))

/-- Explicit constructive non-degenerate witness: the rational line `(QRat, (x - y)^2)`. -/
def ratLineD2 (x y : QRat) : QRat := qSq (qSub x y)

def ratLineGeod (ln ld : Nat) (hpos : 0 < ld) (y z : QRat) : QRat :=
  qDivPos (qAdd (qSmulNat (ld - ln) y) (qSmulNat ln z)) ld hpos

/-- Helper: scale 3 rationals to a common denominator `K = x.den * y.den * z.den`. -/
theorem qScaled_clear3 (x y z : QRat) :
    ∃ K : Nat, 0 < K ∧ ∃ zx zy zz : Z,
      qScaled K x zx ∧ qScaled K y zy ∧ qScaled K z zz := by
  let K := x.den * y.den * z.den
  have hK : 0 < K := n_mul_pos (n_mul_pos x.den_pos y.den_pos) z.den_pos
  have hx : x.den ∣ K := n_dvd_mul_right_of_dvd (n_dvd_mul_right x.den y.den) z.den
  have hy : y.den ∣ K := n_dvd_mul_right_of_dvd (n_dvd_mul_left y.den x.den) z.den
  have hz : z.den ∣ K := n_dvd_mul_left z.den (x.den * y.den)
  rcases qScaled_of_dvd x hx with ⟨zx, hzx⟩
  rcases qScaled_of_dvd y hy with ⟨zy, hzy⟩
  rcases qScaled_of_dvd z hz with ⟨zz, hzz⟩
  exact ⟨K, hK, zx, zy, zz, hzx, hzy, hzz⟩

theorem n_sub_add_cancel_of_le {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  rcases n_exists_add_of_le h with ⟨d, hd⟩
  have hsub : a - b = d := by
    rw [← hd, n_add_comm b d]
    exact n_add_sub_cancel d b
  rw [hsub, n_add_comm d b, hd]

theorem ratLine_sq_tri (x y z : QRat) :
    qLe (qSq (qSub (qAdd (ratLineD2 x y) (ratLineD2 y z)) (ratLineD2 x z)))
        (qSmulNat 4 (qMul (ratLineD2 x y) (ratLineD2 y z))) := by
  rcases qScaled_clear3 x y z with ⟨K, hK, zx, zy, zz, hx, hy, hz⟩
  have hK2 : 0 < K * K := n_mul_pos hK hK
  have hK4 : 0 < (K * K) * (K * K) := n_mul_pos hK2 hK2
  have dxy := qScaled_sq (qScaled_sub hx hy)
  have dyz := qScaled_sq (qScaled_sub hy hz)
  have dxz := qScaled_sq (qScaled_sub hx hz)
  apply qLe_of_qScaled hK4 (qScaled_sq (qScaled_sub (qScaled_add dxy dyz) dxz))
    (qScaled_smul (zOfNat 4) (qScaled_mul dxy dyz))
  let u := zx - zy
  let v := zy - zz
  have huv : zEq (zx - zz) (u + v) := by
    unfold u v
    rw [zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg,
        zAdd_assoc zx (-zy), ← zAdd_assoc (-zy) zy (-zz), zAdd_comm (-zy) zy]
    have hc := zAdd_neg_self_eq_zero zy
    have h1 := zEq_add_congr hc (zEq_refl (-zz))
    rw [zZero_add] at h1
    exact zEq_symm (zEq_add_congr (zEq_refl zx) h1)
  have huv_sq : zEq ((zx - zz) * (zx - zz)) ((u + v) * (u + v)) := zEq_mul_congr huv huv
  have h1 : zEq (u * u + v * v - (u + v) * (u + v)) (-(zTwo * (u * v))) := by
    rw [zAdd_mul, zMul_add, zMul_add, zMul_comm v u]
    have h2uv : zTwo * (u * v) = u * v + u * v := by
      change (zOne + zOne) * (u * v) = u * v + u * v; rw [zAdd_mul, zOne_mul]
    rw [h2uv, zSub_eq_add_neg, zNeg_add, zNeg_add, zNeg_add]
    -- (u^2 + v^2) + ((-u^2 + -uv) + (-uv + -v^2)) = -(uv + uv)
    have hrearr : (u * u + v * v) + ((-(u * u) + -(u * v)) + (-(u * v) + -(v * v))) =
        (-(u * v) + -(u * v)) + ((u * u + -(u * u)) + (v * v + -(v * v))) := by
      rw [zAdd_comm (-(u * v)) (-(v * v)),
          zAdd_assoc (-(u * u)) (-(u * v)),
          ← zAdd_assoc (-(u * v)) (-(v * v)) (-(u * v)),
          zAdd_comm (-(u * v)) (-(v * v)),
          zAdd_assoc (-(v * v)) (-(u * v)) (-(u * v)),
          ← zAdd_assoc (-(u * u)) (-(v * v)) (-(u * v) + -(u * v)),
          zAdd_comm (-(u * u) + -(v * v)) (-(u * v) + -(u * v)),
          ← zAdd_assoc (u * u + v * v) (-(u * v) + -(u * v)),
          zAdd_comm (u * u + v * v) (-(u * v) + -(u * v)),
          zAdd_assoc (-(u * v) + -(u * v)) (u * u + v * v)]
      apply congrArg ((-(u * v) + -(u * v)) + ·)
      rw [zAdd_assoc (u * u) (v * v), ← zAdd_assoc (v * v) (-(u * u)),
          zAdd_comm (v * v) (-(u * u)), zAdd_assoc (-(u * u)) (v * v) (-(v * v)),
          ← zAdd_assoc (u * u) (-(u * u)) (v * v + -(v * v))]
    rw [hrearr]
    have hc := zEq_add_congr (zAdd_neg_self_eq_zero (u * u)) (zAdd_neg_self_eq_zero (v * v))
    rw [zAdd_zero] at hc
    have hfin := zEq_add_congr (zEq_refl (-(u * v) + -(u * v))) hc
    rw [zAdd_zero] at hfin
    exact hfin
  have hL : zEq (u * u + v * v - (zx - zz) * (zx - zz)) (-(zTwo * (u * v))) :=
    zEq_trans (zEq_sub_congr (zEq_refl _) huv_sq) h1
  have hsq : zEq ((u * u + v * v - (zx - zz) * (zx - zz)) * (u * u + v * v - (zx - zz) * (zx - zz)))
                 (zOfNat 4 * (u * u * (v * v))) := by
    have hs := zEq_mul_congr hL hL
    rw [zNeg_mul_neg, zMul4_swap zTwo (u * v) zTwo (u * v), zMul4_swap u v u v] at hs
    have h22 : zTwo * zTwo = zOfNat 4 := rfl
    rw [h22] at hs
    exact hs
  exact zLe_of_zEq hsq

theorem ratLine_cn_ineq (ln ld : Nat) (h1 : ln ≤ ld) (hpos : 0 < ld) (x y z : QRat) :
    qLe (qAdd (qSmulNat (ld * ld) (ratLineD2 x (ratLineGeod ln ld hpos y z)))
              (qSmulNat (ln * (ld - ln)) (ratLineD2 y z)))
        (qAdd (qSmulNat (ld * (ld - ln)) (ratLineD2 x y))
              (qSmulNat (ld * ln) (ratLineD2 x z))) := by
  rcases qScaled_clear3 x y z with ⟨K, hK, zx, zy, zz, hx, hy, hz⟩
  have hKd : 0 < K * ld := n_mul_pos hK hpos
  have hKd2 : 0 < (K * ld) * (K * ld) := n_mul_pos hKd hKd
  have hx_up := qScaled_scale_up ld hx
  have hy_up := qScaled_scale_up ld hy
  have hz_up := qScaled_scale_up ld hz
  have hg := qScaled_divPos (qScaled_add (qScaled_smul (zOfNat (ld - ln)) hy) (qScaled_smul (zOfNat ln) hz)) hpos
  have dxg := qScaled_sq (qScaled_sub hx_up hg)
  have dyz := qScaled_sq (qScaled_sub hy_up hz_up)
  have dxy := qScaled_sq (qScaled_sub hx_up hy_up)
  have dxz := qScaled_sq (qScaled_sub hx_up hz_up)
  apply qLe_of_qScaled hKd2
    (qScaled_add (qScaled_smul (zOfNat (ld * ld)) dxg) (qScaled_smul (zOfNat (ln * (ld - ln))) dyz))
    (qScaled_add (qScaled_smul (zOfNat (ld * (ld - ln))) dxy) (qScaled_smul (zOfNat (ld * ln)) dxz))
  let a := zx - zy
  let b := zx - zz
  let t := zOfNat (ld - ln)
  let s := zOfNat ln
  have hld_eq : zOfNat ld = t + s := by
    unfold t s; rw [← zOfNat_add, n_sub_add_cancel_of_le h1]
  have e1 : zEq (zx * zOfNat ld - (t * zy + s * zz)) (t * a + s * b) := by
    unfold a b
    rw [hld_eq, zMul_add zx t s, zMul_comm zx t, zMul_comm zx s, zMul_sub t, zMul_sub s]
    rw [zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg, zNeg_add]
    rw [zAdd_assoc (t * zx) (s * zx), ← zAdd_assoc (s * zx) (-(t * zy)),
        zAdd_comm (s * zx) (-(t * zy)), zAdd_assoc (-(t * zy)) (s * zx) (-(s * zz)),
        ← zAdd_assoc (t * zx) (-(t * zy)) (s * zx + -(s * zz))]
    exact zEq_refl _
  have e2 : zEq (zy * zOfNat ld - zz * zOfNat ld) (zOfNat ld * (b - a)) := by
    unfold a b
    rw [← zSub_mul, zMul_comm (zy - zz) (zOfNat ld)]
    apply zEq_mul_left_congr (zOfNat ld)
    rw [zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg, zNeg_add, zNeg_neg]
    rw [zAdd_comm (-zx) zy, zAdd_assoc zx (-zz), ← zAdd_assoc (-zz) zy (-zx),
        zAdd_comm (-zz) zy, zAdd_assoc zy (-zz) (-zx),
        ← zAdd_assoc zy (-zz) (-zx), zAdd_comm (zy + -zz) (-zx),
        ← zAdd_assoc zx (-zx) (zy + -zz)]
    have hc := zEq_add_congr (zAdd_neg_self_eq_zero zx) (zEq_refl (zy + -zz))
    rw [zZero_add] at hc
    exact zEq_symm hc
  have e3 : zx * zOfNat ld - zy * zOfNat ld = zOfNat ld * a := by
    unfold a; rw [← zSub_mul, zMul_comm]
  have e4 : zx * zOfNat ld - zz * zOfNat ld = zOfNat ld * b := by
    unfold b; rw [← zSub_mul, zMul_comm]
  -- Core Euclidean Apollonius identity:
  -- (t*a + s*b)^2 + s*t*(b - a)^2 = (t+s)*t*a^2 + (t+s)*s*b^2
  have hcore : zEq ((t * a + s * b) * (t * a + s * b) + s * t * ((b - a) * (b - a)))
                   ((t + s) * t * (a * a) + (t + s) * s * (b * b)) := by
    rw [zAdd_mul (t * a) (s * b), zMul_add (t * a), zMul_add (s * b),
        zSub_mul b a, zMul_sub b b a, zMul_sub a b a, zMul_comm b a,
        zAdd_mul t s t, zAdd_mul (t * t) (s * t), zAdd_mul t s s, zAdd_mul (t * s) (s * s)]
    rw [zMul4_swap t a t a, zMul4_swap s b s b, zMul4_swap t a s b, zMul4_swap s b t a,
        zMul_comm t s, zMul_comm b a]
    rw [zMul_sub (s * t), zMul_sub (s * t), zMul_sub (s * t)]
    -- Note: let P := s*t*(a*b), A1 := t*t*(a*a), B1 := s*s*(b*b), A2 := s*t*(a*a), B2 := s*t*(b*b)
    have hP1 : s * t * (a * b) = s * t * (a * b) := rfl
    have h2 : s * t * (b * b) = s * t * (b * b) := rfl
    -- LHS = ((A1 + P) + (P + B1)) + ((B2 - P) - (P - A2))
    -- RHS = (A1 + A2) + (B2 + B1)
    let A1 := t * t * (a * a)
    let B1 := s * s * (b * b)
    let A2 := s * t * (a * a)
    let B2 := s * t * (b * b)
    let P := s * t * (a * b)
    change zEq ((A1 + P + (P + B1)) + ((B2 - P) - (P - A2))) ((A1 + A2) + (B2 + B1))
    rw [zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg, zNeg_add, zNeg_neg]
    -- Show LHS = ((A1 + A2) + (B2 + B1)) + ((P + -P) + (P + -P))!
    have hrearr : (A1 + P + (P + B1)) + ((B2 + -P) + (-P + A2)) =
        ((A1 + A2) + (B2 + B1)) + ((P + -P) + (P + -P)) := by
      cases A1 with | mk a1p a1n =>
      cases B1 with | mk b1p b1n =>
      cases A2 with | mk a2p a2n =>
      cases B2 with | mk b2p b2n =>
      cases P with | mk pp pn =>
      change Z.mk ((a1p + pp + (pp + b1p)) + ((b2p + pn) + (pn + a2p)))
                  ((a1n + pn + (pn + b1n)) + ((b2n + pp) + (pp + a2n))) =
             Z.mk (((a1p + a2p) + (b2p + b1p)) + ((pp + pn) + (pp + pn)))
                  (((a1n + a2n) + (b2n + b1n)) + ((pn + pp) + (pn + pp)))
      have hNat : ∀ u1 v1 u2 v2 p q : Nat,
          ((u1 + p) + (p + v1)) + ((v2 + q) + (q + u2)) =
          ((u1 + u2) + (v2 + v1)) + ((p + q) + (p + q)) := by
        intro u1 v1 u2 v2 p q
        rw [n_add_comm p v1, n_add_comm q u2,
            n_add_add_add_comm u1 p v1 p, n_add_add_add_comm v2 q u2 q,
            n_add_add_add_comm (u1 + v1) (p + p) (v2 + u2) (q + q),
            n_add_add_add_comm p p q q,
            n_add_comm v2 u2, n_add_add_add_comm u1 v1 u2 v2, n_add_comm v1 v2]
      rw [hNat a1p b1p a2p b2p pp pn, hNat a1n b1n a2n b2n pn pp]
    rw [hrearr]
    have hc := zAdd_neg_self_eq_zero P
    have hcc := zEq_add_congr hc hc
    rw [zAdd_zero] at hcc
    have hfin := zEq_add_congr (zEq_refl ((A1 + A2) + (B2 + B1))) hcc
    rw [zAdd_zero] at hfin
    exact hfin
  -- Scale hcore by ld * ld
  have hscaled := zEq_mul_left_congr (zOfNat (ld * ld)) hcore
  rw [zOfNat_mul, zOfNat_mul, zOfNat_mul, zOfNat_mul, e3, e4]
  have hL_eq : zEq (zOfNat ld * zOfNat ld * ((zx * zOfNat ld - (t * zy + s * zz)) * (zx * zOfNat ld - (t * zy + s * zz))) +
                    s * t * ((zy * zOfNat ld - zz * zOfNat ld) * (zy * zOfNat ld - zz * zOfNat ld)))
                   (zOfNat ld * zOfNat ld * ((t * a + s * b) * (t * a + s * b) + s * t * ((b - a) * (b - a)))) := by
    rw [zMul_add (zOfNat ld * zOfNat ld)]
    apply zEq_add_congr (zEq_mul_left_congr _ (zEq_mul_congr e1 e1))
    have h2 := zEq_mul_left_congr (s * t) (zEq_mul_congr e2 e2)
    rw [zMul4_swap (zOfNat ld) (b - a) (zOfNat ld) (b - a),
        ← zMul_assoc (s * t) (zOfNat ld * zOfNat ld),
        zMul_comm (s * t) (zOfNat ld * zOfNat ld), zMul_assoc (zOfNat ld * zOfNat ld)] at h2
    exact h2
  have hR_eq : zOfNat ld * zOfNat ld * ((t + s) * t * (a * a) + (t + s) * s * (b * b)) =
      zOfNat ld * t * (zOfNat ld * a * (zOfNat ld * a)) + zOfNat ld * s * (zOfNat ld * b * (zOfNat ld * b)) := by
    rw [← hld_eq, zMul_add (zOfNat ld * zOfNat ld),
        zMul4_swap (zOfNat ld) a (zOfNat ld) a, zMul4_swap (zOfNat ld) b (zOfNat ld) b]
    have h1 : zOfNat ld * zOfNat ld * (zOfNat ld * t * (a * a)) =
        zOfNat ld * t * (zOfNat ld * zOfNat ld * (a * a)) := by
      rw [← zMul_assoc (zOfNat ld * zOfNat ld), zMul_comm (zOfNat ld * zOfNat ld) (zOfNat ld * t), zMul_assoc]
    have h2 : zOfNat ld * zOfNat ld * (zOfNat ld * s * (b * b)) =
        zOfNat ld * s * (zOfNat ld * zOfNat ld * (b * b)) := by
      rw [← zMul_assoc (zOfNat ld * zOfNat ld), zMul_comm (zOfNat ld * zOfNat ld) (zOfNat ld * s), zMul_assoc]
    rw [h1, h2]
  rw [zOfNat_mul] at hscaled
  rw [hR_eq] at hscaled
  exact zLe_of_zEq (zEq_trans hL_eq hscaled)

theorem ratLine_geod_convex (ln ld : Nat) (_h1 : ln ≤ ld) (hpos : 0 < ld) (c m n : QRat) :
    qLe (qSmulNat (ld * ld) (ratLineD2 (ratLineGeod ln ld hpos c m) (ratLineGeod ln ld hpos c n)))
        (qSmulNat (ln * ln) (ratLineD2 m n)) := by
  rcases qScaled_clear3 c m n with ⟨K, hK, zc, zm, zn, hc, hm, hn⟩
  have hKd : 0 < K * ld := n_mul_pos hK hpos
  have hKd2 : 0 < (K * ld) * (K * ld) := n_mul_pos hKd hKd
  have gm := qScaled_divPos (qScaled_add (qScaled_smul (zOfNat (ld - ln)) hc) (qScaled_smul (zOfNat ln) hm)) hpos
  have gn := qScaled_divPos (qScaled_add (qScaled_smul (zOfNat (ld - ln)) hc) (qScaled_smul (zOfNat ln) hn)) hpos
  have hm_up := qScaled_scale_up ld hm
  have hn_up := qScaled_scale_up ld hn
  apply qLe_of_qScaled hKd2
    (qScaled_smul (zOfNat (ld * ld)) (qScaled_sq (qScaled_sub gm gn)))
    (qScaled_smul (zOfNat (ln * ln)) (qScaled_sq (qScaled_sub hm_up hn_up)))
  have e1 : zEq ((zOfNat (ld - ln) * zc + zOfNat ln * zm) - (zOfNat (ld - ln) * zc + zOfNat ln * zn))
                (zOfNat ln * (zm - zn)) := by
    rw [zMul_sub, zSub_eq_add_neg, zSub_eq_add_neg, zNeg_add]
    rw [zAdd_assoc (zOfNat (ld - ln) * zc), ← zAdd_assoc (zOfNat ln * zm),
        zAdd_comm (zOfNat ln * zm) (-(zOfNat (ld - ln) * zc)),
        zAdd_assoc (-(zOfNat (ld - ln) * zc)),
        ← zAdd_assoc (zOfNat (ld - ln) * zc) (-(zOfNat (ld - ln) * zc))]
    have hc0 := zEq_add_congr (zAdd_neg_self_eq_zero (zOfNat (ld - ln) * zc))
                              (zEq_refl (zOfNat ln * zm + -(zOfNat ln * zn)))
    rw [zZero_add] at hc0
    exact hc0
  have e2 : zm * zOfNat ld - zn * zOfNat ld = zOfNat ld * (zm - zn) := by
    rw [← zSub_mul, zMul_comm]
  rw [e2]
  have hsq := zEq_mul_left_congr (zOfNat (ld * ld)) (zEq_mul_congr e1 e1)
  have heqv : zOfNat (ld * ld) * ((zOfNat ln * (zm - zn)) * (zOfNat ln * (zm - zn))) =
              zOfNat (ln * ln) * ((zOfNat ld * (zm - zn)) * (zOfNat ld * (zm - zn))) := by
    rw [zMul4_swap (zOfNat ln) (zm - zn) (zOfNat ln) (zm - zn),
        zMul4_swap (zOfNat ld) (zm - zn) (zOfNat ld) (zm - zn),
        ← zOfNat_mul ln ln, ← zOfNat_mul ld ld,
        ← zMul_assoc, zMul_comm (zOfNat (ld * ld)) (zOfNat (ln * ln)), zMul_assoc]
  rw [heqv] at hsq
  exact zLe_of_zEq hsq

/-- Explicit inhabited non-degenerate CAT(0) space `(QRat, (x - y)^2)`. -/
def ratLine_isRatCat0Sq : RatCat0Sq QRat where
  d2 := ratLineD2
  d2_nonneg := fun x y => by
    rcases qScaled_clear3 x y qZero with ⟨K, hK, zx, zy, _, hx, hy, _⟩
    exact qLe_of_qScaled (n_mul_pos hK hK) (qScaled_zero (K * K)) (qScaled_sq (qScaled_sub hx hy)) (zSq_nonneg _)
  d2_symm := fun x y => by
    rcases qScaled_clear3 x y qZero with ⟨K, hK, zx, zy, _, hx, hy, _⟩
    apply qEq_of_qScaled (n_mul_pos hK hK) (qScaled_sq (qScaled_sub hx hy)) (qScaled_sq (qScaled_sub hy hx))
    have hneg : zEq (zx - zy) (-(zy - zx)) := by
      rw [zSub_eq_add_neg, zSub_eq_add_neg, zNeg_add, zNeg_neg, zAdd_comm]; exact zEq_refl _
    have hs := zEq_mul_congr hneg hneg; rw [zNeg_mul_neg] at hs; exact hs
  d2_self := fun x => by
    rcases qScaled_clear3 x qZero qZero with ⟨K, hK, zx, _, _, hx, _, _⟩
    apply qEq_of_qScaled (n_mul_pos hK hK) (qScaled_sq (qScaled_sub hx hx)) (qScaled_zero (K * K))
    have hs := zEq_mul_congr (zSub_self_eq_zero zx) (zSub_self_eq_zero zx)
    rw [zZero_mul] at hs; exact hs
  sq_tri := ratLine_sq_tri
  geod := fun ln ld _ hpos y z => ratLineGeod ln ld hpos y z
  cn_ineq := ratLine_cn_ineq
  geod_convex := ratLine_geod_convex

theorem ratLine_nondegenerate :
    qEq (ratLine_isRatCat0Sq.d2 qZero qOne) qOne ∧
    qLt qZero (ratLine_isRatCat0Sq.d2 qZero qOne) :=
  ⟨rfl, Nat.zero_lt_one⟩

/-! ## 3. Weighted Triangle & Reshetnyak 4-Point Inequalities Derived from `RatCat0Sq` -/

/-- Helper: clear denominators of `m` rationals simultaneously via `qDenProd`. -/
theorem qScaled_clear_arr (m : Nat) (arr : Nat → QRat) :
    ∃ K : Nat, 0 < K ∧ ∃ zarr : Nat → Z, ∀ i, i < m → qScaled K (arr i) (zarr i) := by
  let K := qDenProd m arr
  have hK : 0 < K := qDenProd_pos m arr
  let zarr : Nat → Z := fun i => (arr i).num * zOfNat (prodNatSkip m i (fun j => (arr j).den))
  refine ⟨K, hK, zarr, ?_⟩
  intro i hi
  unfold qScaled zarr K
  have hprod : prodNat m (fun j => (arr j).den) = qDenProd m arr := by
    have aux : ∀ k, prodNat k (fun j => (arr j).den) = qDenProd k arr := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => change prodNat k _ * (arr k).den = qDenProd k arr * (arr k).den; rw [ihk]
    exact aux m
  rw [zMul_assoc, ← zOfNat_mul, prodNatSkip_mul m i hi (fun j => (arr j).den), hprod]
  exact zEq_refl _

/-- Weighted squared-triangle inequality in any `RatCat0Sq V`:
    `r * s * d2(a, c) <= (r + s) * (s * d2(a, b) + r * d2(b, c))` for `r, s > 0`. -/
theorem ratCat0_weighted_tri {V : Type} (S : RatCat0Sq V) (a b c : V)
    (r s : Nat) (hr : 0 < r) (hs : 0 < s) :
    qLe (qSmulNat (r * s) (S.d2 a c))
        (qSmulNat (r + s) (qAdd (qSmulNat s (S.d2 a b)) (qSmulNat r (S.d2 b c)))) := by
  rcases qScaled_clear3 (S.d2 a b) (S.d2 b c) (S.d2 a c) with ⟨K, hK, zab, zbc, zac, hab, hbc, hac⟩
  have hK2 : 0 < K * K := n_mul_pos hK hK
  have hab_nn := qScaled_le_of_qLe (qScaled_zero K) hab (S.d2_nonneg a b)
  have hbc_nn := qScaled_le_of_qLe (qScaled_zero K) hbc (S.d2_nonneg b c)
  have htri_z := qScaled_le_of_qLe (qScaled_sq (qScaled_sub (qScaled_add hab hbc) hac))
    (qScaled_smul (zOfNat 4) (qScaled_mul hab hbc)) (S.sq_tri a b c)
  have hfin := z_weighted_tri_2_exact hab_nn hbc_nn (zOfNat_pos hr) (zOfNat_pos hs) htri_z
  rw [← zOfNat_mul r s, ← zOfNat_add r s] at hfin
  exact qLe_of_qScaled hK (qScaled_smul (zOfNat (r * s)) hac)
    (qScaled_smul (zOfNat (r + s)) (qScaled_add (qScaled_smul (zOfNat s) hab) (qScaled_smul (zOfNat r) hbc)))
    hfin

/-- Weighted Reshetnyak 4-point inequality derived directly from `RatCat0Sq` (ZERO AXIOMS):
    `p*q * (d2(a,c) + d2(b,d) - d2(a,b) - d2(c,d)) <= p^2 * d2(b,c) + q^2 * d2(a,d)`. -/
theorem ratCat0_reshetnyak_weighted {V : Type} (S : RatCat0Sq V) (a b c d : V)
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    qLe (qSmulNat (p * q) (qSub (qSub (qAdd (S.d2 a c) (S.d2 b d)) (S.d2 a b)) (S.d2 c d)))
        (qAdd (qSmulNat (p * p) (S.d2 b c)) (qSmulNat (q * q) (S.d2 a d))) := by
  let L := p + q
  have hL : 0 < L := Nat.lt_of_lt_of_le hp (Nat.le_add_right p q)
  have hpL : p ≤ L := Nat.le_add_right p q
  let m := S.geod p L hpL hL a c
  have hLp : L - p = q := by
    change (p + q) - p = q
    rw [n_add_comm p q]
    exact n_add_sub_cancel q p
  let arr : Nat → QRat := fun i =>
    match i with
    | 0 => S.d2 a c | 1 => S.d2 b d | 2 => S.d2 a b | 3 => S.d2 c d
    | 4 => S.d2 b c | 5 => S.d2 a d | 6 => S.d2 b m | 7 => S.d2 d m
    | 8 => S.d2 m d | 9 => S.d2 b a | 10 => S.d2 d a | _ => S.d2 d c
  rcases qScaled_clear_arr 12 arr with ⟨K, hK, zarr, hz⟩
  have cac : qScaled K (S.d2 a c) (zarr 0) := hz 0 (by decide)
  have cbd : qScaled K (S.d2 b d) (zarr 1) := hz 1 (by decide)
  have cab : qScaled K (S.d2 a b) (zarr 2) := hz 2 (by decide)
  have ccd : qScaled K (S.d2 c d) (zarr 3) := hz 3 (by decide)
  have cbc : qScaled K (S.d2 b c) (zarr 4) := hz 4 (by decide)
  have cad : qScaled K (S.d2 a d) (zarr 5) := hz 5 (by decide)
  have cbm : qScaled K (S.d2 b m) (zarr 6) := hz 6 (by decide)
  have cdm : qScaled K (S.d2 d m) (zarr 7) := hz 7 (by decide)
  have cmd : qScaled K (S.d2 m d) (zarr 8) := hz 8 (by decide)
  have cba : qScaled K (S.d2 b a) (zarr 9) := hz 9 (by decide)
  have cda : qScaled K (S.d2 d a) (zarr 10) := hz 10 (by decide)
  have cdc : qScaled K (S.d2 d c) (zarr 11) := hz 11 (by decide)
  have hbm_nn := qScaled_le_of_qLe (qScaled_zero K) cbm (S.d2_nonneg b m)
  have hmd_nn := qScaled_le_of_qLe (qScaled_zero K) cmd (S.d2_nonneg m d)
  have hsym_ba := qScaled_eq_of_qEq cba cab (S.d2_symm b a)
  have hsym_da := qScaled_eq_of_qEq cda cad (S.d2_symm d a)
  have hsym_dc := qScaled_eq_of_qEq cdc ccd (S.d2_symm d c)
  have hsym_md := qScaled_eq_of_qEq cmd cdm (S.d2_symm m d)
  have hcnB := qScaled_le_of_qLe
    (qScaled_add (qScaled_smul (zOfNat (L * L)) cbm) (qScaled_smul (zOfNat (p * (L - p))) cac))
    (qScaled_add (qScaled_smul (zOfNat (L * (L - p))) cba) (qScaled_smul (zOfNat (L * p)) cbc))
    (S.cn_ineq p L hpL hL b a c)
  have hcnD := qScaled_le_of_qLe
    (qScaled_add (qScaled_smul (zOfNat (L * L)) cdm) (qScaled_smul (zOfNat (p * (L - p))) cac))
    (qScaled_add (qScaled_smul (zOfNat (L * (L - p))) cda) (qScaled_smul (zOfNat (L * p)) cdc))
    (S.cn_ineq p L hpL hL d a c)
  have htri_raw := qScaled_le_of_qLe
    (qScaled_sq (qScaled_sub (qScaled_add cbm cmd) cbd))
    (qScaled_smul (zOfNat 4) (qScaled_mul cbm cmd))
    (S.sq_tri b m d)
  have htri := z_weighted_tri_2_exact hbm_nn hmd_nn (zOfNat_pos hq) (zOfNat_pos hp) htri_raw
  rw [hLp] at hcnB hcnD
  -- Replace symmetric distances via zEq
  have hcnB' : zLe (zOfNat (L * L) * zarr 6 + zOfNat (p * q) * zarr 0)
                   (zOfNat (L * q) * zarr 2 + zOfNat (L * p) * zarr 4) :=
    zLe_of_zEq_right hcnB (zEq_add_congr (zEq_mul_left_congr _ hsym_ba) (zEq_refl _))
  have hcnD' : zLe (zOfNat (L * L) * zarr 7 + zOfNat (p * q) * zarr 0)
                   (zOfNat (L * q) * zarr 5 + zOfNat (L * p) * zarr 3) :=
    zLe_of_zEq_right hcnD (zEq_add_congr (zEq_mul_left_congr _ hsym_da) (zEq_mul_left_congr _ hsym_dc))
  have htri' : zLe (zOfNat q * zOfNat p * zarr 1)
                   ((zOfNat q + zOfNat p) * (zOfNat p * zarr 6 + zOfNat q * zarr 7)) :=
    zLe_of_zEq_right htri (zEq_mul_left_congr _ (zEq_add_congr (zEq_refl _) (zEq_mul_left_congr _ hsym_md)))
  have h1 := zMul_le_mul_of_nonneg_left hcnB' (zOfNat_nonneg p)
  have h2 := zMul_le_mul_of_nonneg_left hcnD' (zOfNat_nonneg q)
  have htriL := zMul_le_mul_of_nonneg_left htri' (zOfNat_nonneg L)
  -- Sum h1 + h2 + htriL and cancel L * (p*L^2*z6 + q*L^2*z7)
  have hsum := zLe_add (zLe_add h1 h2) htriL
  -- Clean algebraic alignment:
  have hL_sum : zOfNat q + zOfNat p = zOfNat L := by rw [← zOfNat_add, n_add_comm q p]
  rw [hL_sum, zMul_add (zOfNat p), zMul_add (zOfNat p), zMul_add (zOfNat q), zMul_add (zOfNat q),
      zMul_add (zOfNat L), zMul_add (zOfNat L)] at hsum
  -- Let T_m = zOfNat (p * L * L) * zarr 6 + zOfNat (q * L * L) * zarr 7
  -- LHS of hsum = T_m + zOfNat (L * (p * q)) * (zarr 0 + zarr 1)
  -- RHS of hsum = T_m + zOfNat (L * (p * q)) * (zarr 2 + zarr 3) + zOfNat L * (zOfNat (p*p)*zarr 4 + zOfNat (q*q)*zarr 5)
  have eL_m1 : zOfNat p * (zOfNat (L * L) * zarr 6) = zOfNat (p * (L * L)) * zarr 6 := by
    rw [← zMul_assoc, ← zOfNat_mul]
  have eL_m2 : zOfNat q * (zOfNat (L * L) * zarr 7) = zOfNat (q * (L * L)) * zarr 7 := by
    rw [← zMul_assoc, ← zOfNat_mul]
  have eR_m1 : zOfNat L * (zOfNat L * (zOfNat p * zarr 6)) = zOfNat (p * (L * L)) * zarr 6 := by
    rw [← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul, n_mul_comm (L * L) p]
  have eR_m2 : zOfNat L * (zOfNat L * (zOfNat q * zarr 7)) = zOfNat (q * (L * L)) * zarr 7 := by
    rw [← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul, n_mul_comm (L * L) q]
  have e_ac : zOfNat p * (zOfNat (p * q) * zarr 0) + zOfNat q * (zOfNat (p * q) * zarr 0) =
      zOfNat L * (zOfNat (p * q) * zarr 0) := by
    rw [← zAdd_mul, ← zOfNat_add]
  have e_bd : zOfNat L * (zOfNat q * zOfNat p * zarr 1) = zOfNat L * (zOfNat (p * q) * zarr 1) := by
    rw [← zOfNat_mul, n_mul_comm q p]
  have e_ab : zOfNat p * (zOfNat (L * q) * zarr 2) = zOfNat L * (zOfNat (p * q) * zarr 2) := by
    rw [← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul, n_mul_comm p (L * q),
        n_mul_assoc L q p, n_mul_comm q p]
  have e_cd : zOfNat q * (zOfNat (L * p) * zarr 3) = zOfNat L * (zOfNat (p * q) * zarr 3) := by
    rw [← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul, n_mul_comm q (L * p), n_mul_assoc L p q]
  have e_bc : zOfNat p * (zOfNat (L * p) * zarr 4) = zOfNat L * (zOfNat (p * p) * zarr 4) := by
    rw [← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul, n_mul_comm p (L * p), n_mul_assoc L p p]
  have e_ad : zOfNat q * (zOfNat (L * q) * zarr 5) = zOfNat L * (zOfNat (q * q) * zarr 5) := by
    rw [← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul, n_mul_comm q (L * q), n_mul_assoc L q q]
  rw [eL_m1, eL_m2, e_ab, e_cd, e_bc, e_ad, e_bd] at hsum
  have hL_grp : (zOfNat (p * (L * L)) * zarr 6 + zOfNat p * (zOfNat (p * q) * zarr 0)) +
                (zOfNat (q * (L * L)) * zarr 7 + zOfNat q * (zOfNat (p * q) * zarr 0)) +
                zOfNat L * (zOfNat (p * q) * zarr 1) =
                (zOfNat (p * (L * L)) * zarr 6 + zOfNat (q * (L * L)) * zarr 7) +
                (zOfNat L * (zOfNat (p * q) * zarr 0) + zOfNat L * (zOfNat (p * q) * zarr 1)) := by
    rw [← e_ac, ← zAdd_assoc (zOfNat (p * (L * L)) * zarr 6 + zOfNat (q * (L * L)) * zarr 7)]
    apply congrArg (· + zOfNat L * (zOfNat (p * q) * zarr 1))
    rw [zAdd_assoc (zOfNat (p * (L * L)) * zarr 6), ← zAdd_assoc (zOfNat p * (zOfNat (p * q) * zarr 0)),
        zAdd_comm (zOfNat p * (zOfNat (p * q) * zarr 0)) (zOfNat (q * (L * L)) * zarr 7),
        zAdd_assoc (zOfNat (q * (L * L)) * zarr 7),
        ← zAdd_assoc (zOfNat (p * (L * L)) * zarr 6) (zOfNat (q * (L * L)) * zarr 7)]
  have hR_grp : (zOfNat L * (zOfNat (p * q) * zarr 2) + zOfNat L * (zOfNat (p * p) * zarr 4)) +
                (zOfNat L * (zOfNat (q * q) * zarr 5) + zOfNat L * (zOfNat (p * q) * zarr 3)) +
                (zOfNat L * (zOfNat L * (zOfNat p * zarr 6) + zOfNat L * (zOfNat q * zarr 7))) =
                (zOfNat (p * (L * L)) * zarr 6 + zOfNat (q * (L * L)) * zarr 7) +
                ((zOfNat L * (zOfNat (p * q) * zarr 2) + zOfNat L * (zOfNat (p * q) * zarr 3)) +
                 (zOfNat L * (zOfNat (p * p) * zarr 4) + zOfNat L * (zOfNat (q * q) * zarr 5))) := by
    rw [zMul_add (zOfNat L), eR_m1, eR_m2,
        zAdd_comm _ (zOfNat (p * (L * L)) * zarr 6 + zOfNat (q * (L * L)) * zarr 7)]
    apply congrArg ((zOfNat (p * (L * L)) * zarr 6 + zOfNat (q * (L * L)) * zarr 7) + ·)
    rw [zAdd_comm (zOfNat L * (zOfNat (q * q) * zarr 5)) (zOfNat L * (zOfNat (p * q) * zarr 3)),
        zAdd_assoc (zOfNat L * (zOfNat (p * q) * zarr 2)),
        ← zAdd_assoc (zOfNat L * (zOfNat (p * p) * zarr 4)),
        zAdd_comm (zOfNat L * (zOfNat (p * p) * zarr 4)) (zOfNat L * (zOfNat (p * q) * zarr 3)),
        zAdd_assoc (zOfNat L * (zOfNat (p * q) * zarr 3)),
        ← zAdd_assoc (zOfNat L * (zOfNat (p * q) * zarr 2)) (zOfNat L * (zOfNat (p * q) * zarr 3))]
  -- Notice hsum already expanded zMul_add (zOfNat L) inside htriL! Let's rewrite htriL cleanly:
  rw [eR_m1, eR_m2] at hsum
  have hR_grp' : (zOfNat L * (zOfNat (p * q) * zarr 2) + zOfNat L * (zOfNat (p * p) * zarr 4)) +
                 (zOfNat L * (zOfNat (q * q) * zarr 5) + zOfNat L * (zOfNat (p * q) * zarr 3)) +
                 (zOfNat (p * (L * L)) * zarr 6 + zOfNat (q * (L * L)) * zarr 7) =
                 (zOfNat (p * (L * L)) * zarr 6 + zOfNat (q * (L * L)) * zarr 7) +
                 ((zOfNat L * (zOfNat (p * q) * zarr 2) + zOfNat L * (zOfNat (p * q) * zarr 3)) +
                  (zOfNat L * (zOfNat (p * p) * zarr 4) + zOfNat L * (zOfNat (q * q) * zarr 5))) := by
    rw [zAdd_comm _ (zOfNat (p * (L * L)) * zarr 6 + zOfNat (q * (L * L)) * zarr 7)]
    apply congrArg ((zOfNat (p * (L * L)) * zarr 6 + zOfNat (q * (L * L)) * zarr 7) + ·)
    rw [zAdd_comm (zOfNat L * (zOfNat (q * q) * zarr 5)) (zOfNat L * (zOfNat (p * q) * zarr 3)),
        zAdd_assoc (zOfNat L * (zOfNat (p * q) * zarr 2)),
        ← zAdd_assoc (zOfNat L * (zOfNat (p * p) * zarr 4)),
        zAdd_comm (zOfNat L * (zOfNat (p * p) * zarr 4)) (zOfNat L * (zOfNat (p * q) * zarr 3)),
        zAdd_assoc (zOfNat L * (zOfNat (p * q) * zarr 3)),
        ← zAdd_assoc (zOfNat L * (zOfNat (p * q) * zarr 2)) (zOfNat L * (zOfNat (p * q) * zarr 3))]
  rw [hL_grp, hR_grp'] at hsum
  have hcancel_m := zLe_of_add_le_add_left hsum
  rw [← zMul_add (zOfNat L), ← zMul_add (zOfNat L), ← zMul_add (zOfNat L), ← zMul_add (zOfNat L)] at hcancel_m
  have hcancel_L := zLe_of_mul_pos_left (zOfNat_pos hL) hcancel_m
  -- hcancel_L : pq*z0 + pq*z1 <= (pq*z2 + pq*z3) + (p^2*z4 + q^2*z5)
  have hfin : zLe (zOfNat (p * q) * (zarr 0 + zarr 1 - zarr 2 - zarr 3))
                  (zOfNat (p * p) * zarr 4 + zOfNat (q * q) * zarr 5) := by
    apply zLe_of_add_le_add_right (c := zOfNat (p * q) * zarr 2 + zOfNat (p * q) * zarr 3)
    have hLHS : zEq (zOfNat (p * q) * (zarr 0 + zarr 1 - zarr 2 - zarr 3) +
                     (zOfNat (p * q) * zarr 2 + zOfNat (p * q) * zarr 3))
                    (zOfNat (p * q) * zarr 0 + zOfNat (p * q) * zarr 1) := by
      rw [zMul_sub, zMul_sub, zMul_add, zSub_eq_add_neg, zSub_eq_add_neg]
      rw [zAdd_assoc (zOfNat (p * q) * zarr 0 + zOfNat (p * q) * zarr 1) (-(zOfNat (p * q) * zarr 2)),
          zAdd_assoc (zOfNat (p * q) * zarr 0 + zOfNat (p * q) * zarr 1),
          zAdd_comm (zOfNat (p * q) * zarr 2) (zOfNat (p * q) * zarr 3),
          zAdd_assoc (-(zOfNat (p * q) * zarr 2)) (-(zOfNat (p * q) * zarr 3)),
          ← zAdd_assoc (-(zOfNat (p * q) * zarr 3)) (zOfNat (p * q) * zarr 3),
          zAdd_comm (-(zOfNat (p * q) * zarr 3)) (zOfNat (p * q) * zarr 3)]
      have hc3 := zEq_add_congr (zAdd_neg_self_eq_zero (zOfNat (p * q) * zarr 3))
                                (zEq_refl (zOfNat (p * q) * zarr 2))
      rw [zZero_add] at hc3
      have hc2 := zEq_add_congr (zEq_refl (-(zOfNat (p * q) * zarr 2))) hc3
      have hc2_comm : zEq (-(zOfNat (p * q) * zarr 2) + zOfNat (p * q) * zarr 2) zZero := by
        rw [zAdd_comm]; exact zAdd_neg_self_eq_zero (zOfNat (p * q) * zarr 2)
      have hc2' := zEq_trans hc2 hc2_comm
      have hfin0 := zEq_add_congr (zEq_refl (zOfNat (p * q) * zarr 0 + zOfNat (p * q) * zarr 1)) hc2'
      rw [zAdd_zero] at hfin0
      exact hfin0
    rw [zAdd_comm (zOfNat (p * p) * zarr 4 + zOfNat (q * q) * zarr 5)]
    exact zLe_of_zEq_left hLHS hcancel_L
  exact qLe_of_qScaled hK
    (qScaled_smul (zOfNat (p * q)) (qScaled_sub (qScaled_sub (qScaled_add cac cbd) cab) ccd))
    (qScaled_add (qScaled_smul (zOfNat (p * p)) cbc) (qScaled_smul (zOfNat (q * q)) cad))
    hfin

/-! ## 4. Nonlinear CAT(0) Energies & Exact Garland Identity -/

/-- Twice the global 1-skeleton CAT(0) edge energy `2 E_P(f) = sum_{u,w} m1(u,w) d^2(f(u), f(w))`. -/
def qTwoEdgeEnergy {V : Type} (X : Pure2Complex) (S : RatCat0Sq V) (f : Nat → V) : QRat :=
  qSum X.n (fun u => qSum X.n (fun w => qSmulNat (m1 X u w) (S.d2 (f u) (f w))))

/-- Twice the local link CAT(0) edge energy at vertex `v`: `sum_{u,w} W(v,u,w) d^2(f(u), f(w))`. -/
def qTwoLinkEnergy {V : Type} (X : Pure2Complex) (S : RatCat0Sq V) (v : Nat) (f : Nat → V) : QRat :=
  qSum X.n (fun u => qSum X.n (fun w => qSmulNat (X.W v u w) (S.d2 (f u) (f w))))

/-- Cleared pairwise link variance at vertex `v`: `sum_{u,w} m1(v,u) m1(v,w) d^2(f(u), f(w))`. -/
def qLinkPairVar {V : Type} (X : Pure2Complex) (S : RatCat0Sq V) (v : Nat) (f : Nat → V) : QRat :=
  qSum X.n (fun u => qSum X.n (fun w => qSmulNat (m1 X v u * m1 X v w) (S.d2 (f u) (f w))))

/-- Cleared global 2-step energy `2 * Pi0 * E_{P^2}(f) = sum_v cof(v) * qLinkPairVar(v, f)`. -/
def qTwoStepEnergyCleared {V : Type} (X : Pure2Complex) (S : RatCat0Sq V) (f : Nat → V) : QRat :=
  qSum X.n (fun v => qSmulNat (cof X v) (qLinkPairVar X S v f))

/-- Unnormalized global all-pairs energy `sum_{u,w} m0(u) m0(w) d^2(f(u), f(w)) = 2 M_tot E_Pi(f)`. -/
def qGlobalAllPairsEnergy {V : Type} (X : Pure2Complex) (S : RatCat0Sq V) (f : Nat → V) : QRat :=
  qSum X.n (fun u => qSum X.n (fun w => qSmulNat (m0 X u * m0 X w) (S.d2 (f u) (f w))))

/-- Helper: clear all `n × n` squared distances `S.d2 (f u) (f w)` to an integer matrix `D : Nat -> Nat -> Z`. -/
theorem qScaled_clear_dist_mat {V : Type} (n : Nat) (S : RatCat0Sq V) (f : Nat → V) :
    ∃ K : Nat, 0 < K ∧ ∃ D : Nat → Nat → Z,
      (∀ u w, u < n → w < n → qScaled K (S.d2 (f u) (f w)) (D u w)) ∧
      (∀ u w, u < n → w < n → zLe zZero (D u w)) ∧
      (∀ u w, u < n → w < n → zEq (D u w) (D w u)) := by
  let K := qMatDenProd n (fun u w => S.d2 (f u) (f w))
  have hK : 0 < K := qMatDenProd_pos n _
  -- Constructive entry-wise clearing via nested prodNatSkip
  let rowDen : Nat → Nat := fun u => qDenProd n (fun w => S.d2 (f u) (f w))
  let D : Nat → Nat → Z := fun u w =>
    (S.d2 (f u) (f w)).num *
    zOfNat (prodNatSkip n w (fun y => (S.d2 (f u) (f y)).den) * prodNatSkip n u rowDen)
  have hprod_aux : ∀ m (g : Nat → QRat), prodNat m (fun i => (g i).den) = qDenProd m g := by
    intro m g
    induction m with
    | zero => rfl
    | succ m ihm => change prodNat m _ * (g m).den = qDenProd m g * (g m).den; rw [ihm]
  have hprod_K : prodNat n rowDen = K := by
    have aux : ∀ m, prodNat m rowDen =
        qDenProd m (fun u => ⟨zZero, rowDen u, qDenProd_pos n (fun w => S.d2 (f u) (f w))⟩) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        change prodNat m rowDen * rowDen m =
          qDenProd m (fun u => ⟨zZero, rowDen u, qDenProd_pos n (fun w => S.d2 (f u) (f w))⟩) * rowDen m
        rw [ihm]
    exact aux n
  have hsc : ∀ u w, u < n → w < n → qScaled K (S.d2 (f u) (f w)) (D u w) := by
    intro u w hu hw
    unfold qScaled D
    rw [zMul_assoc, ← zOfNat_mul, n_mul_right_comm,
        prodNatSkip_mul n w hw (fun y => (S.d2 (f u) (f y)).den),
        hprod_aux n (fun y => S.d2 (f u) (f y)),
        n_mul_comm (rowDen u) (prodNatSkip n u rowDen),
        prodNatSkip_mul n u hu rowDen, hprod_K]
    exact zEq_refl _
  refine ⟨K, hK, D, hsc, ?_, ?_⟩
  · intro u w hu hw
    exact qScaled_le_of_qLe (qScaled_zero K) (hsc u w hu hw) (S.d2_nonneg (f u) (f w))
  · intro u w hu hw
    exact qScaled_eq_of_qEq (hsc u w hu hw) (hsc w u hw hu) (S.d2_symm (f u) (f w))

/-- **EXACT NONLINEAR GARLAND IDENTITY (ZERO AXIOMS):**
    In ANY CAT(0) space `(V, S)` and for ANY map `f : Nat -> V`:
      `sum_v qTwoLinkEnergy(v, f) = qTwoEdgeEnergy(f)`. -/
theorem nonlinear_garland_identity {V : Type} (X : Pure2Complex) (S : RatCat0Sq V) (f : Nat → V) :
    qEq (qSum X.n (fun v => qTwoLinkEnergy X S v f)) (qTwoEdgeEnergy X S f) := by
  rcases qScaled_clear_dist_mat X.n S f with ⟨K, hK, D, hD, _, _⟩
  have hL : qScaled K (qSum X.n (fun v => qTwoLinkEnergy X S v f))
      (sumZ X.n (fun v => sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (X.W v u w) * D u w)))) :=
    qScaled_qSum K X.n _ _ (fun v _ =>
      qScaled_qSum K X.n _ _ (fun u hu =>
        qScaled_qSum K X.n _ _ (fun w hw => qScaled_smul _ (hD u w hu hw))))
  have hR : qScaled K (qTwoEdgeEnergy X S f)
      (sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X u w) * D u w))) :=
    qScaled_qSum K X.n _ _ (fun u hu =>
      qScaled_qSum K X.n _ _ (fun w hw => qScaled_smul _ (hD u w hu hw)))
  apply qEq_of_qScaled hK hL hR
  rw [sumZ_swap]
  apply sumZ_zEq_congr; intro u hu
  rw [sumZ_swap]
  apply sumZ_zEq_congr; intro w hw
  rw [sumZ_mul_right, ← zOfNat_sumNat]
  have hm1 : sumNat X.n (fun v => X.W v u w) = m1 X u w := by
    unfold m1
    apply sumNat_congr; intro v hv
    rw [X.W_sym_12 v u w hv hu hw, X.W_sym_23 u v w hu hv hw]
  rw [hm1]
  exact zEq_refl _

/-! ## 5. HEADLINE THEOREM 2A: Nonlinear CAT(0) 2-Step Contraction & Local-to-Global Poincare Boosting -/

/-- Local link nonlinear CAT(0) Poincare inequality with constant `gamma_link = a / c` (`c > 0`):
    For every vertex `v < n`:
      `c * sum_{u,w} m1(v,u) m1(v,w) d^2(f(u), f(w)) <= a * m0(v) * sum_{u,w} W(v,u,w) d^2(f(u), f(w))`.
    This matches the exact Mendel-Naor / Bonus #6 normalization `PairVar_{X_v}(f) <= (a / c) * E_{X_v}(f)`. -/
def LinkCat0Poincare {V : Type} (X : Pure2Complex) (S : RatCat0Sq V) (f : Nat → V) (a c : Nat) : Prop :=
  ∀ v, v < X.n →
    qLe (qSmulNat c (qLinkPairVar X S v f))
        (qSmulNat (a * m0 X v) (qTwoLinkEnergy X S v f))

/-- **HEADLINE THEOREM 2A(i): EXACT NONLINEAR CAT(0) 2-STEP ENERGY CONTRACTION (ZERO AXIOMS).**
    If every vertex link `X_v` satisfies the local CAT(0) Poincare inequality with `gamma_link = a / c`,
    then globally for ANY CAT(0) space `(V, S)` and ANY map `f`:
      `c * qTwoStepEnergyCleared(f) <= a * Pi0 * qTwoEdgeEnergy(f)`,
    i.e. `E_{P^2}(f) <= gamma_link * E_P(f)`.
    (Holds for ALL `gamma_link > 0`, strictly beating the universal metric triangle-inequality
     bound `4` whenever `gamma_link < 4` — including ALL projective-plane `PG(2,q)` links!) -/
theorem nonlinear_cat0_2step_contraction {V : Type} (X : Pure2Complex) (S : RatCat0Sq V)
    (f : Nat → V) (a c : Nat) (hlink : LinkCat0Poincare X S f a c) :
    qLe (qSmulNat c (qTwoStepEnergyCleared X S f))
        (qSmulNat (a * Pi0 X) (qTwoEdgeEnergy X S f)) := by
  rcases qScaled_clear_dist_mat X.n S f with ⟨K, hK, D, hD, _, _⟩
  have hpair_sc : ∀ v, v < X.n →
      qScaled K (qLinkPairVar X S v f)
        (sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X v u * m1 X v w) * D u w))) := fun v _ =>
    qScaled_qSum K X.n _ _ (fun u hu =>
      qScaled_qSum K X.n _ _ (fun w hw => qScaled_smul _ (hD u w hu hw)))
  have hlink_sc : ∀ v, v < X.n →
      qScaled K (qTwoLinkEnergy X S v f)
        (sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (X.W v u w) * D u w))) := fun v _ =>
    qScaled_qSum K X.n _ _ (fun u hu =>
      qScaled_qSum K X.n _ _ (fun w hw => qScaled_smul _ (hD u w hu hw)))
  have h2step_sc : qScaled K (qTwoStepEnergyCleared X S f)
      (sumZ X.n (fun v => zOfNat (cof X v) *
        sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X v u * m1 X v w) * D u w)))) :=
    qScaled_qSum K X.n _ _ (fun v hv => qScaled_smul _ (hpair_sc v hv))
  have hedge_sc : qScaled K (qTwoEdgeEnergy X S f)
      (sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X u w) * D u w))) :=
    qScaled_qSum K X.n _ _ (fun u hu =>
      qScaled_qSum K X.n _ _ (fun w hw => qScaled_smul _ (hD u w hu hw)))
  apply qLe_of_qScaled hK (qScaled_smul (zOfNat c) h2step_sc) (qScaled_smul (zOfNat (a * Pi0 X)) hedge_sc)
  rw [← sumZ_mul_left]
  have hsum : zLe
      (sumZ X.n (fun v => zOfNat (cof X v) *
        (zOfNat c * sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X v u * m1 X v w) * D u w)))))
      (sumZ X.n (fun v => zOfNat (cof X v) *
        (zOfNat (a * m0 X v) * sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (X.W v u w) * D u w))))) := by
    apply sumZ_le; intro v hv
    have hv_z := qScaled_le_of_qLe
      (qScaled_smul (zOfNat c) (hpair_sc v hv))
      (qScaled_smul (zOfNat (a * m0 X v)) (hlink_sc v hv))
      (hlink v hv)
    exact zMul_le_mul_of_nonneg_left hv_z (zOfNat_nonneg _)
  have hL_eq : sumZ X.n (fun v => zOfNat c * (zOfNat (cof X v) *
        sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X v u * m1 X v w) * D u w)))) =
      sumZ X.n (fun v => zOfNat (cof X v) * (zOfNat c *
        sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X v u * m1 X v w) * D u w)))) :=
    sumZ_congr (fun v _ => by rw [← zMul_assoc, zMul_comm (zOfNat c), zMul_assoc])
  have hR_eq : sumZ X.n (fun v => zOfNat (cof X v) * (zOfNat (a * m0 X v) *
        sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (X.W v u w) * D u w)))) =
      zOfNat (a * Pi0 X) * sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X u w) * D u w)) := by
    have hcoeff : sumZ X.n (fun v => zOfNat (cof X v) * (zOfNat (a * m0 X v) *
          sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (X.W v u w) * D u w)))) =
        zOfNat (a * Pi0 X) * sumZ X.n (fun v => sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (X.W v u w) * D u w))) := by
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro v hv
      rw [← zMul_assoc, ← zOfNat_mul, n_mul_comm (cof X v) (a * m0 X v), n_mul_assoc a (m0 X v) (cof X v),
          n_mul_comm (m0 X v) (cof X v), cof_mul_m0 X hv]
    rw [hcoeff]
    apply congrArg (zOfNat (a * Pi0 X) * ·)
    rw [sumZ_swap]
    apply sumZ_congr; intro u hu
    rw [sumZ_swap]
    apply sumZ_congr; intro w hw
    rw [sumZ_mul_right, ← zOfNat_sumNat]
    have hm1 : sumNat X.n (fun v => X.W v u w) = m1 X u w := by
      unfold m1; exact sumNat_congr (fun v hv => by rw [X.W_sym_12 v u w hv hu hw, X.W_sym_23 u v w hu hv hw])
    rw [hm1]
  rw [hL_eq, ← hR_eq]
  exact hsum

/-- **HEADLINE THEOREM 2A(ii): MULTIPLICATIVE LOCAL-TO-GLOBAL CAT(0) POINCARE BOOSTING (ZERO AXIOMS).**
    If every vertex link satisfies `gamma_link = a / c` AND the 2-step random walk `P^2` satisfies
    the global CAT(0) Poincare bound `gamma_2 = a2 / c2`:
      `c2 * Pi0 * E_all(f) <= a2 * Mtot * qTwoStepEnergyCleared(f)`,
    then the global 1-skeleton `X^{(1)}` satisfies:
      `(c * c2) * E_all(f) <= (a * a2) * Mtot * qTwoEdgeEnergy(f)`,
    i.e. `gamma_CAT0(X^{(1)}) <= gamma_link * gamma_CAT0(P^2)`. -/
theorem nonlinear_cat0_local_to_global_poincare {V : Type} (X : Pure2Complex) (S : RatCat0Sq V)
    (f : Nat → V) (a c a2 c2 : Nat)
    (hlink : LinkCat0Poincare X S f a c)
    (h2step_glob : qLe (qSmulNat (c2 * Pi0 X) (qGlobalAllPairsEnergy X S f))
                       (qSmulNat (a2 * Mtot X) (qTwoStepEnergyCleared X S f))) :
    qLe (qSmulNat (c * c2) (qGlobalAllPairsEnergy X S f))
        (qSmulNat (a * a2 * Mtot X) (qTwoEdgeEnergy X S f)) := by
  have hcon := nonlinear_cat0_2step_contraction X S f a c hlink
  rcases qScaled_clear3 (qGlobalAllPairsEnergy X S f) (qTwoStepEnergyCleared X S f) (qTwoEdgeEnergy X S f)
    with ⟨K, hK, zAll, z2, zE, hAll, h2, hE⟩
  have hz_glob := qScaled_le_of_qLe (qScaled_smul (zOfNat (c2 * Pi0 X)) hAll)
                                    (qScaled_smul (zOfNat (a2 * Mtot X)) h2) h2step_glob
  have hz_con := qScaled_le_of_qLe (qScaled_smul (zOfNat c) h2)
                                   (qScaled_smul (zOfNat (a * Pi0 X)) hE) hcon
  -- Multiply hz_glob by c and hz_con by a2 * Mtot X
  have h1 := zMul_le_mul_of_nonneg_left hz_glob (zOfNat_nonneg c)
  have h2' := zMul_le_mul_of_nonneg_left hz_con (zOfNat_nonneg (a2 * Mtot X))
  have hmid : zOfNat c * (zOfNat (a2 * Mtot X) * z2) = zOfNat (a2 * Mtot X) * (zOfNat c * z2) := by
    rw [← zMul_assoc, zMul_comm (zOfNat c), zMul_assoc]
  rw [hmid] at h1
  have hchain := zLe_trans h1 h2'
  -- Cancel Pi0 X > 0!
  have hcancel : zLe (zOfNat (c * c2) * zAll) (zOfNat (a * a2 * Mtot X) * zE) := by
    apply zLe_of_mul_pos_left (zOfNat_pos (Pi0_pos X))
    have eL : zOfNat (Pi0 X) * (zOfNat (c * c2) * zAll) = zOfNat c * (zOfNat (c2 * Pi0 X) * zAll) := by
      rw [← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul,
          n_mul_comm (Pi0 X) (c * c2), n_mul_assoc c c2 (Pi0 X)]
    have eR : zOfNat (Pi0 X) * (zOfNat (a * a2 * Mtot X) * zE) =
        zOfNat (a2 * Mtot X) * (zOfNat (a * Pi0 X) * zE) := by
      rw [← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul,
          n_mul_comm (a2 * Mtot X) (a * Pi0 X), n_mul_assoc a (Pi0 X) (a2 * Mtot X),
          n_mul_comm (Pi0 X) (a2 * Mtot X), ← n_mul_assoc a (a2 * Mtot X) (Pi0 X),
          n_mul_comm (a * (a2 * Mtot X)) (Pi0 X), n_mul_assoc a a2 (Mtot X)]
    rw [eL, eR]
    exact hchain
  exact qLe_of_qScaled hK (qScaled_smul (zOfNat (c * c2)) hAll)
                          (qScaled_smul (zOfNat (a * a2 * Mtot X)) hE) hcancel

/-! ## 6. Sturm CAT(0) Link Barycenters & HEADLINE THEOREM 2B (Barycentric Trickling-Down Gap + Rigidity) -/

/-- Barycentric link variance at vertex `v`: `V_v(f, bv) = sum_u m1(v, u) d^2(bv, f(u))`. -/
def qLinkBaryVar {V : Type} (X : Pure2Complex) (S : RatCat0Sq V) (v : Nat) (f : Nat → V) (bv : V) : QRat :=
  qSum X.n (fun u => qSmulNat (m1 X v u) (S.d2 bv (f u)))

/-- Sturm CAT(0) barycenter characterization on link `X_v`:
    For every `z : V`,
      `m0(v) * d^2(z, bv) + sum_u m1(v, u) d^2(bv, f(u)) <= sum_u m1(v, u) d^2(z, f(u))`. -/
def IsLinkBarycenter {V : Type} (X : Pure2Complex) (S : RatCat0Sq V) (f : Nat → V) (v : Nat) (bv : V) : Prop :=
  ∀ z : V,
    qLe (qAdd (qSmulNat (m0 X v) (S.d2 z bv)) (qLinkBaryVar X S v f bv))
        (qSum X.n (fun u => qSmulNat (m1 X v u) (S.d2 z (f u))))

/-- Global barycentric displacement energy `D^2(f, b) = sum_v m0(v) d^2(f(v), b(v))`. -/
def qBaryDisplacement {V : Type} (X : Pure2Complex) (S : RatCat0Sq V) (f b : Nat → V) : QRat :=
  qSum X.n (fun v => qSmulNat (m0 X v) (S.d2 (f v) (b v)))

/-- Constructive witness: on `(QRat, (x - y)^2)`, the exact weighted link average satisfies `IsLinkBarycenter`. -/
theorem ratLine_linkBarycenter_exists (X : Pure2Complex) (f : Nat → QRat) (v : Nat) (hv : v < X.n) :
    IsLinkBarycenter X ratLine_isRatCat0Sq f v
      (qDivPos (qSum X.n (fun u => qSmulNat (m1 X v u) (f u))) (m0 X v) (m0_pos_of_lt X hv)) := by
  intro z
  let bv := qDivPos (qSum X.n (fun u => qSmulNat (m1 X v u) (f u))) (m0 X v) (m0_pos_of_lt X hv)
  -- Clear denominators of z and f(0..n-1)
  let arr : Nat → QRat := fun i => match i with | 0 => z | k + 1 => f k
  rcases qScaled_clear_arr (X.n + 1) arr with ⟨K, hK, zarr, hz⟩
  have hz0 : qScaled K z (zarr 0) := hz 0 (Nat.zero_lt_succ X.n)
  have hfu : ∀ u, u < X.n → qScaled K (f u) (zarr (u + 1)) := fun u hu => hz (u + 1) (Nat.succ_lt_succ hu)
  let m0v := m0 X v
  have hm0 : 0 < m0v := m0_pos_of_lt X hv
  have hKm : 0 < K * m0v := n_mul_pos hK hm0
  have hKm2 : 0 < (K * m0v) * (K * m0v) := n_mul_pos hKm hKm
  have hz_up : qScaled (K * m0v) z (zarr 0 * zOfNat m0v) := qScaled_scale_up m0v hz0
  have hfu_up : ∀ u, u < X.n → qScaled (K * m0v) (f u) (zarr (u + 1) * zOfNat m0v) :=
    fun u hu => qScaled_scale_up m0v (hfu u hu)
  let Ssum := sumZ X.n (fun u => zOfNat (m1 X v u) * zarr (u + 1))
  have hbv : qScaled (K * m0v) bv Ssum :=
    qScaled_divPos (qScaled_qSum K X.n _ _ (fun u hu => qScaled_smul _ (hfu u hu))) hm0
  have hL_sc : qScaled ((K * m0v) * (K * m0v))
      (qAdd (qSmulNat m0v (ratLineD2 z bv)) (qLinkBaryVar X ratLine_isRatCat0Sq v f bv))
      (zOfNat m0v * ((zarr 0 * zOfNat m0v - Ssum) * (zarr 0 * zOfNat m0v - Ssum)) +
       sumZ X.n (fun u => zOfNat (m1 X v u) * ((Ssum - zarr (u + 1) * zOfNat m0v) * (Ssum - zarr (u + 1) * zOfNat m0v)))) :=
    qScaled_add (qScaled_smul (zOfNat m0v) (qScaled_sq (qScaled_sub hz_up hbv)))
      (qScaled_qSum _ X.n _ _ (fun u hu => qScaled_smul _ (qScaled_sq (qScaled_sub hbv (hfu_up u hu)))))
  have hR_sc : qScaled ((K * m0v) * (K * m0v))
      (qSum X.n (fun u => qSmulNat (m1 X v u) (ratLineD2 z (f u))))
      (sumZ X.n (fun u => zOfNat (m1 X v u) * ((zarr 0 * zOfNat m0v - zarr (u + 1) * zOfNat m0v) *
                                              (zarr 0 * zOfNat m0v - zarr (u + 1) * zOfNat m0v)))) :=
    qScaled_qSum _ X.n _ _ (fun u hu => qScaled_smul _ (qScaled_sq (qScaled_sub hz_up (hfu_up u hu))))
  apply qLe_of_qScaled hKm2 hL_sc hR_sc
  -- Parallel-axis identity: sum_u m1(v,u) (A - B_u)^2 = m0(v) (A - S)^2 + sum_u m1(v,u) (S - B_u)^2
  -- because sum_u m1(v,u) (S - B_u) = m0(v) S - m0(v) S = 0!
  let A := zarr 0 * zOfNat m0v
  let B : Nat → Z := fun u => zarr (u + 1) * zOfNat m0v
  have hzero_cross : zEq (sumZ X.n (fun u => zOfNat (m1 X v u) * (Ssum - B u))) zZero := by
    have hs : sumZ X.n (fun u => zOfNat (m1 X v u) * (Ssum - B u)) =
        sumZ X.n (fun u => zOfNat (m1 X v u) * Ssum) - sumZ X.n (fun u => zOfNat (m1 X v u) * B u) := by
      rw [← sumZ_sub]; exact sumZ_congr (fun u _ => zMul_sub _ _ _)
    rw [hs, sumZ_mul_right, ← zOfNat_sumNat]
    have h2 : sumZ X.n (fun u => zOfNat (m1 X v u) * B u) = zOfNat m0v * Ssum := by
      unfold B Ssum
      rw [zMul_comm (zOfNat m0v), ← sumZ_mul_right]
      exact sumZ_congr (fun u _ => (zMul_assoc _ _ _).symm)
    rw [h2]
    exact zSub_self_eq_zero _
  have hpt : ∀ u, zEq ((A - B u) * (A - B u))
      ((A - Ssum) * (A - Ssum) + (Ssum - B u) * (Ssum - B u) + zTwo * ((A - Ssum) * (Ssum - B u))) := by
    intro u
    have hAB : zEq (A - B u) ((A - Ssum) + (Ssum - B u)) := by
      rw [zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg,
          zAdd_assoc A (-Ssum), ← zAdd_assoc (-Ssum) Ssum (-B u), zAdd_comm (-Ssum) Ssum]
      have hc := zEq_add_congr (zAdd_neg_self_eq_zero Ssum) (zEq_refl (-B u))
      rw [zZero_add] at hc
      exact zEq_symm (zEq_add_congr (zEq_refl A) hc)
    have hsq := zEq_mul_congr hAB hAB
    rw [zAdd_mul, zMul_add, zMul_add, zMul_comm (Ssum - B u) (A - Ssum)] at hsq
    have h2 : zTwo * ((A - Ssum) * (Ssum - B u)) = (A - Ssum) * (Ssum - B u) + (A - Ssum) * (Ssum - B u) := by
      change (zOne + zOne) * _ = _; rw [zAdd_mul, zOne_mul]
    rw [h2]
    let p := (A - Ssum) * (A - Ssum)
    let q := (Ssum - B u) * (Ssum - B u)
    let r := (A - Ssum) * (Ssum - B u)
    change zEq ((A - B u) * (A - B u)) (p + q + (r + r))
    have hrearr : (p + r) + (r + q) = p + q + (r + r) := by
      rw [zAdd_assoc p r (r + q), ← zAdd_assoc r r q, zAdd_comm (r + r) q, ← zAdd_assoc p q (r + r)]
    rw [hrearr] at hsq
    exact hsq
  have hR_exp : zEq (sumZ X.n (fun u => zOfNat (m1 X v u) * ((A - B u) * (A - B u))))
      (zOfNat m0v * ((A - Ssum) * (A - Ssum)) +
       sumZ X.n (fun u => zOfNat (m1 X v u) * ((Ssum - B u) * (Ssum - B u))) +
       zTwo * (A - Ssum) * sumZ X.n (fun u => zOfNat (m1 X v u) * (Ssum - B u))) := by
    have hs : zEq (sumZ X.n (fun u => zOfNat (m1 X v u) * ((A - B u) * (A - B u))))
        (sumZ X.n (fun u => zOfNat (m1 X v u) * ((A - Ssum) * (A - Ssum))) +
         sumZ X.n (fun u => zOfNat (m1 X v u) * ((Ssum - B u) * (Ssum - B u))) +
         sumZ X.n (fun u => zOfNat (m1 X v u) * (zTwo * ((A - Ssum) * (Ssum - B u))))) := by
      rw [← sumZ_add, ← sumZ_add]
      apply sumZ_zEq_congr; intro u _
      have hm := zEq_mul_left_congr (zOfNat (m1 X v u)) (hpt u)
      rw [zMul_add (zOfNat (m1 X v u)) ((A - Ssum) * (A - Ssum) + (Ssum - B u) * (Ssum - B u)),
          zMul_add (zOfNat (m1 X v u)) ((A - Ssum) * (A - Ssum))] at hm
      exact hm
    have t1 : sumZ X.n (fun u => zOfNat (m1 X v u) * ((A - Ssum) * (A - Ssum))) =
        zOfNat m0v * ((A - Ssum) * (A - Ssum)) := by
      rw [sumZ_mul_right, ← zOfNat_sumNat]; rfl
    have t3 : sumZ X.n (fun u => zOfNat (m1 X v u) * (zTwo * ((A - Ssum) * (Ssum - B u)))) =
        zTwo * (A - Ssum) * sumZ X.n (fun u => zOfNat (m1 X v u) * (Ssum - B u)) := by
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro u _
      rw [← zMul_assoc (zOfNat (m1 X v u)), zMul_comm (zOfNat (m1 X v u)) zTwo,
          zMul_assoc zTwo, ← zMul_assoc (zOfNat (m1 X v u)), zMul_comm (zOfNat (m1 X v u)) (A - Ssum),
          zMul_assoc (A - Ssum), ← zMul_assoc zTwo (A - Ssum)]
    rw [t1, t3] at hs
    exact hs
  have hkill := zEq_mul_left_congr (zTwo * (A - Ssum)) hzero_cross
  rw [zMul_zero] at hkill
  have hfin := zEq_trans hR_exp (zEq_add_congr (zEq_refl _) hkill)
  rw [zAdd_zero] at hfin
  exact zLe_of_zEq (zEq_symm hfin)

/-- **STURM PAIRWISE-VS-BARYCENTRIC VARIANCE INEQUALITY (ZERO AXIOMS):**
    In ANY CAT(0) space `(V, S)`, any Sturm link barycenter `bv` at `v` satisfies:
      `2 * m0(v) * V_v(f, bv) <= qLinkPairVar(v, f)`. -/
theorem sturm_barycentric_le_pairwise_var {V : Type} (X : Pure2Complex) (S : RatCat0Sq V)
    (f : Nat → V) (v : Nat) (bv : V) (hbv : IsLinkBarycenter X S f v bv) :
    qLe (qSmulNat (2 * m0 X v) (qLinkBaryVar X S v f bv))
        (qLinkPairVar X S v f) := by
  -- Clear all distances among {bv, f 0, ..., f (n-1)}
  let pts : Nat → V := fun i => match i with | 0 => bv | k + 1 => f k
  rcases qScaled_clear_dist_mat (X.n + 1) S pts with ⟨K, hK, D, hD, _, hDsym⟩
  have hbv_u : ∀ u, u < X.n → qScaled K (S.d2 bv (f u)) (D 0 (u + 1)) :=
    fun u hu => hD 0 (u + 1) (Nat.zero_lt_succ X.n) (Nat.succ_lt_succ hu)
  have hu_bv : ∀ u, u < X.n → qScaled K (S.d2 (f u) bv) (D (u + 1) 0) :=
    fun u hu => hD (u + 1) 0 (Nat.succ_lt_succ hu) (Nat.zero_lt_succ X.n)
  have hu_w : ∀ u w, u < X.n → w < X.n → qScaled K (S.d2 (f u) (f w)) (D (u + 1) (w + 1)) :=
    fun u w hu hw => hD (u + 1) (w + 1) (Nat.succ_lt_succ hu) (Nat.succ_lt_succ hw)
  have hBvar_sc : qScaled K (qLinkBaryVar X S v f bv)
      (sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1))) :=
    qScaled_qSum K X.n _ _ (fun u hu => qScaled_smul _ (hbv_u u hu))
  have hPvar_sc : qScaled K (qLinkPairVar X S v f)
      (sumZ X.n (fun w => sumZ X.n (fun u => zOfNat (m1 X v w * m1 X v u) * D (w + 1) (u + 1)))) :=
    qScaled_qSum K X.n _ _ (fun w hw =>
      qScaled_qSum K X.n _ _ (fun u hu => qScaled_smul _ (hu_w w u hw hu)))
  apply qLe_of_qScaled hK (qScaled_smul (zOfNat (2 * m0 X v)) hBvar_sc) hPvar_sc
  -- Plug z = f w into hbv for each w < X.n, multiply by m1(v, w), and sum over w!
  have hsum : zLe
      (sumZ X.n (fun w => zOfNat (m1 X v w) *
        (zOfNat (m0 X v) * D (w + 1) 0 + sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1)))))
      (sumZ X.n (fun w => zOfNat (m1 X v w) *
        sumZ X.n (fun u => zOfNat (m1 X v u) * D (w + 1) (u + 1)))) := by
    apply sumZ_le; intro w hw
    have hw_z := qScaled_le_of_qLe
      (qScaled_add (qScaled_smul (zOfNat (m0 X v)) (hu_bv w hw)) hBvar_sc)
      (qScaled_qSum K X.n _ _ (fun u hu => qScaled_smul _ (hu_w w u hw hu)))
      (hbv (f w))
    exact zMul_le_mul_of_nonneg_left hw_z (zOfNat_nonneg _)
  have hR_eq : sumZ X.n (fun w => zOfNat (m1 X v w) *
        sumZ X.n (fun u => zOfNat (m1 X v u) * D (w + 1) (u + 1))) =
      sumZ X.n (fun w => sumZ X.n (fun u => zOfNat (m1 X v w * m1 X v u) * D (w + 1) (u + 1))) := by
    apply sumZ_congr; intro w _
    rw [← sumZ_mul_left]
    apply sumZ_congr; intro u _
    rw [← zMul_assoc, ← zOfNat_mul]
  have hL_eq : zEq
      (sumZ X.n (fun w => zOfNat (m1 X v w) *
        (zOfNat (m0 X v) * D (w + 1) 0 + sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1)))))
      (zOfNat (2 * m0 X v) * sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1))) := by
    have hsplit : sumZ X.n (fun w => zOfNat (m1 X v w) *
          (zOfNat (m0 X v) * D (w + 1) 0 + sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1)))) =
        zOfNat (m0 X v) * sumZ X.n (fun w => zOfNat (m1 X v w) * D (w + 1) 0) +
        zOfNat (m0 X v) * sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1)) := by
      have h1 : sumZ X.n (fun w => zOfNat (m1 X v w) *
            (zOfNat (m0 X v) * D (w + 1) 0 + sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1)))) =
          sumZ X.n (fun w => zOfNat (m1 X v w) * (zOfNat (m0 X v) * D (w + 1) 0)) +
          sumZ X.n (fun w => zOfNat (m1 X v w) * sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1))) := by
        rw [← sumZ_add]; exact sumZ_congr (fun w _ => zMul_add _ _ _)
      rw [h1, sumZ_mul_right, ← zOfNat_sumNat]
      apply congrArg (· + zOfNat (m0 X v) * sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1)))
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro w _
      rw [← zMul_assoc, zMul_comm (zOfNat (m1 X v w)) (zOfNat (m0 X v)), zMul_assoc]
    rw [hsplit]
    have hsym_sum : zEq (sumZ X.n (fun w => zOfNat (m1 X v w) * D (w + 1) 0))
                        (sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1))) :=
      sumZ_zEq_congr (fun w hw => zEq_mul_left_congr _ (hDsym (w + 1) 0 (Nat.succ_lt_succ hw) (Nat.zero_lt_succ X.n)))
    have hcomb := zEq_add_congr (zEq_mul_left_congr (zOfNat (m0 X v)) hsym_sum)
      (zEq_refl (zOfNat (m0 X v) * sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1))))
    have h2m : zOfNat (2 * m0 X v) * sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1)) =
        zOfNat (m0 X v) * sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1)) +
        zOfNat (m0 X v) * sumZ X.n (fun u => zOfNat (m1 X v u) * D 0 (u + 1)) := by
      rw [zOfNat_mul]
      change (zOne + zOne) * zOfNat (m0 X v) * _ = _
      rw [zAdd_mul, zOne_mul, zAdd_mul]
    rw [h2m]
    exact hcomb
  rw [hR_eq] at hsum
  exact zLe_of_zEq_left (zEq_symm hL_eq) hsum

/-- **HEADLINE THEOREM 2B: NONLINEAR CAT(0) LOCAL-TO-GLOBAL BARYCENTRIC TRICKLING-DOWN GAP (ZERO AXIOMS).**
    Let `X` be a weighted pure 2-complex, `(V, S)` ANY CAT(0) space, `f : Nat -> V` ANY map,
    and `b : Nat -> V` ANY Sturm link-barycenter map (`∀ v < n, IsLinkBarycenter X S f v (b v)`).
    Suppose every vertex link `X_v` satisfies the local CAT(0) Poincare inequality with constant
    `gamma_link = a / c < 2` (`0 < c`).
    Then for EVERY rational parameter `theta = r / s` (`0 < r`, `0 < s`):
      `r * (2 * s * c - (r + s) * a) * qTwoEdgeEnergy(f) <= 2 * c * (r + s) * s * qBaryDisplacement(f, b)`,
    equivalently:
      `D^2(f, b) >= [theta * (2 - (1 + theta) * gamma_link) / (1 + theta)] * E_P(f)`. -/
theorem nonlinear_cat0_barycentric_trickling_down {V : Type} (X : Pure2Complex) (S : RatCat0Sq V)
    (f b : Nat → V) (a c r s : Nat) (_hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (hlink : LinkCat0Poincare X S f a c)
    (hbary : ∀ v, v < X.n → IsLinkBarycenter X S f v (b v)) :
    qLe (qSmul (zOfNat r * (zOfNat (2 * s * c) - zOfNat ((r + s) * a))) (qTwoEdgeEnergy X S f))
        (qSmulNat (2 * c * (r + s) * s) (qBaryDisplacement X S f b)) := by
  -- Clear all pairwise distances among {f 0..n-1, b 0..n-1} (2*n points)
  let pts : Nat → V := fun i => if i < X.n then f i else b (i - X.n)
  rcases qScaled_clear_dist_mat (X.n + X.n) S pts with ⟨K, hK, D, hD, _, _⟩
  have hlt_add : ∀ u, u < X.n → u < X.n + X.n := fun u hu => Nat.lt_of_lt_of_le hu (Nat.le_add_right X.n X.n)
  have hge_add : ∀ v, v < X.n → X.n + v < X.n + X.n := fun v hv => n_add_lt_add_left hv X.n
  have hpts_f : ∀ u, u < X.n → pts u = f u := fun u hu => z_ite_pos hu
  have hpts_b : ∀ v, v < X.n → pts (X.n + v) = b v := by
    intro v _
    unfold pts
    have hnot : ¬ (X.n + v < X.n) := Nat.not_lt_of_ge (Nat.le_add_right X.n v)
    rw [z_ite_neg hnot, n_add_comm X.n v, n_add_sub_cancel v X.n]
  have hdf : ∀ u w, u < X.n → w < X.n → qScaled K (S.d2 (f u) (f w)) (D u w) := by
    intro u w hu hw
    have h := hD u w (hlt_add u hu) (hlt_add w hw)
    rw [hpts_f u hu, hpts_f w hw] at h; exact h
  have hdfb : ∀ v, v < X.n → qScaled K (S.d2 (f v) (b v)) (D v (X.n + v)) := by
    intro v hv
    have h := hD v (X.n + v) (hlt_add v hv) (hge_add v hv)
    rw [hpts_f v hv, hpts_b v hv] at h; exact h
  have hdbf : ∀ v u, v < X.n → u < X.n → qScaled K (S.d2 (b v) (f u)) (D (X.n + v) u) := by
    intro v u hv hu
    have h := hD (X.n + v) u (hge_add v hv) (hlt_add u hu)
    rw [hpts_b v hv, hpts_f u hu] at h; exact h
  let Zedge := sumZ X.n (fun v => sumZ X.n (fun u => zOfNat (m1 X v u) * D v u))
  let Zdisp := sumZ X.n (fun v => zOfNat (m0 X v) * D v (X.n + v))
  let Zbvar := sumZ X.n (fun v => sumZ X.n (fun u => zOfNat (m1 X v u) * D (X.n + v) u))
  have hedge_sc : qScaled K (qTwoEdgeEnergy X S f) Zedge :=
    qScaled_qSum K X.n _ _ (fun v hv => qScaled_qSum K X.n _ _ (fun u hu => qScaled_smul _ (hdf v u hv hu)))
  have hdisp_sc : qScaled K (qBaryDisplacement X S f b) Zdisp :=
    qScaled_qSum K X.n _ _ (fun v hv => qScaled_smul _ (hdfb v hv))
  apply qLe_of_qScaled hK (qScaled_smul _ hedge_sc) (qScaled_smul _ hdisp_sc)
  -- Step 1: Weighted triangle inequality on (f v, b v, f u) with weights (r, s):
  --   r * s * D(v, u) <= (r + s) * (s * D(v, bv) + r * D(bv, u))
  -- Summing over v, u with weight m1(v, u):
  --   r * s * Zedge <= (r + s) * (s * Zdisp + r * Zbvar)
  have htri_sum : zLe (zOfNat (r * s) * Zedge)
                      (zOfNat (r + s) * (zOfNat s * Zdisp + zOfNat r * Zbvar)) := by
    have h1 : zLe
        (sumZ X.n (fun v => sumZ X.n (fun u => zOfNat (m1 X v u) * (zOfNat (r * s) * D v u))))
        (sumZ X.n (fun v => sumZ X.n (fun u => zOfNat (m1 X v u) *
          (zOfNat (r + s) * (zOfNat s * D v (X.n + v) + zOfNat r * D (X.n + v) u))))) := by
      apply sumZ_le; intro v hv
      apply sumZ_le; intro u hu
      have htri_q := ratCat0_weighted_tri S (f v) (b v) (f u) r s hr hs
      have htri_z := qScaled_le_of_qLe
        (qScaled_smul (zOfNat (r * s)) (hdf v u hv hu))
        (qScaled_smul (zOfNat (r + s)) (qScaled_add (qScaled_smul (zOfNat s) (hdfb v hv))
                                                    (qScaled_smul (zOfNat r) (hdbf v u hv hu))))
        htri_q
      exact zMul_le_mul_of_nonneg_left htri_z (zOfNat_nonneg _)
    have eL : sumZ X.n (fun v => sumZ X.n (fun u => zOfNat (m1 X v u) * (zOfNat (r * s) * D v u))) =
        zOfNat (r * s) * Zedge := by
      unfold Zedge
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro v _
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro u _
      rw [← zMul_assoc, zMul_comm (zOfNat (m1 X v u)) (zOfNat (r * s)), zMul_assoc]
    have eR : sumZ X.n (fun v => sumZ X.n (fun u => zOfNat (m1 X v u) *
          (zOfNat (r + s) * (zOfNat s * D v (X.n + v) + zOfNat r * D (X.n + v) u)))) =
        zOfNat (r + s) * (zOfNat s * Zdisp + zOfNat r * Zbvar) := by
      rw [zMul_add (zOfNat (r + s)), ← sumZ_mul_left, ← sumZ_mul_left, ← sumZ_mul_left, ← sumZ_mul_left, ← sumZ_add]
      apply sumZ_congr; intro v _
      have hdisp_v : zOfNat (r + s) * (zOfNat s * (zOfNat (m0 X v) * D v (X.n + v))) =
          sumZ X.n (fun u => zOfNat (m1 X v u) * (zOfNat (r + s) * (zOfNat s * D v (X.n + v)))) := by
        rw [sumZ_mul_right, ← zOfNat_sumNat]
        change zOfNat (r + s) * (zOfNat s * (zOfNat (m0 X v) * D v (X.n + v))) =
               zOfNat (m0 X v) * (zOfNat (r + s) * (zOfNat s * D v (X.n + v)))
        rw [← zMul_assoc (zOfNat s), zMul_comm (zOfNat s) (zOfNat (m0 X v)), zMul_assoc (zOfNat (m0 X v)),
            ← zMul_assoc (zOfNat (r + s)), zMul_comm (zOfNat (r + s)) (zOfNat (m0 X v)), zMul_assoc]
      have hbvar_v : zOfNat (r + s) * (zOfNat r * sumZ X.n (fun u => zOfNat (m1 X v u) * D (X.n + v) u)) =
          sumZ X.n (fun u => zOfNat (m1 X v u) * (zOfNat (r + s) * (zOfNat r * D (X.n + v) u))) := by
        rw [← sumZ_mul_left, ← sumZ_mul_left]
        apply sumZ_congr; intro u _
        rw [← zMul_assoc (zOfNat r), zMul_comm (zOfNat r) (zOfNat (m1 X v u)), zMul_assoc (zOfNat (m1 X v u)),
            ← zMul_assoc (zOfNat (r + s)), zMul_comm (zOfNat (r + s)) (zOfNat (m1 X v u)), zMul_assoc]
      rw [hdisp_v, hbvar_v, ← sumZ_add]
      apply sumZ_congr; intro u _
      rw [zMul_add (zOfNat (r + s)), zMul_add (zOfNat (m1 X v u))]
    rw [eL, eR] at h1
    exact h1
  -- Step 2: Combine Sturm variance bound + local link CAT(0) Poincare + Nonlinear Garland identity:
  --   2 * c * Zbvar <= a * Zedge!
  have hvar_bound : zLe (zOfNat (2 * c) * Zbvar) (zOfNat a * Zedge) := by
    have hper_v : ∀ v, v < X.n →
        zLe (zOfNat (2 * c) * sumZ X.n (fun u => zOfNat (m1 X v u) * D (X.n + v) u))
            (zOfNat a * sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (X.W v u w) * D u w))) := by
      intro v hv
      have hst := sturm_barycentric_le_pairwise_var X S f v (b v) (hbary v hv)
      have hlk := hlink v hv
      have hbv_sc : qScaled K (qLinkBaryVar X S v f (b v))
          (sumZ X.n (fun u => zOfNat (m1 X v u) * D (X.n + v) u)) :=
        qScaled_qSum K X.n _ _ (fun u hu => qScaled_smul _ (hdbf v u hv hu))
      have hpv_sc : qScaled K (qLinkPairVar X S v f)
          (sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X v u * m1 X v w) * D u w))) :=
        qScaled_qSum K X.n _ _ (fun u hu => qScaled_qSum K X.n _ _ (fun w hw => qScaled_smul _ (hdf u w hu hw)))
      have hle_sc : qScaled K (qTwoLinkEnergy X S v f)
          (sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (X.W v u w) * D u w))) :=
        qScaled_qSum K X.n _ _ (fun u hu => qScaled_qSum K X.n _ _ (fun w hw => qScaled_smul _ (hdf u w hu hw)))
      have hz1 := qScaled_le_of_qLe (qScaled_smul (zOfNat (2 * m0 X v)) hbv_sc) hpv_sc hst
      have hz2 := qScaled_le_of_qLe (qScaled_smul (zOfNat c) hpv_sc) (qScaled_smul (zOfNat (a * m0 X v)) hle_sc) hlk
      have hc1 := zMul_le_mul_of_nonneg_left hz1 (zOfNat_nonneg c)
      have hchain := zLe_trans hc1 hz2
      -- Cancel m0 X v > 0!
      apply zLe_of_mul_pos_left (zOfNat_pos (m0_pos_of_lt X hv))
      have eL' : m0 X v * (2 * c) = c * (2 * m0 X v) := by
        rw [n_mul_comm (m0 X v) (2 * c), n_mul_assoc 2 c (m0 X v), n_mul_comm c (m0 X v),
            ← n_mul_assoc 2 (m0 X v) c, n_mul_comm (2 * m0 X v) c]
      have eR' : m0 X v * a = a * m0 X v := n_mul_comm (m0 X v) a
      rw [← zMul_assoc (zOfNat (m0 X v)) (zOfNat (2 * c)), ← zOfNat_mul (m0 X v) (2 * c), eL',
          zOfNat_mul c (2 * m0 X v), zMul_assoc]
      rw [← zMul_assoc (zOfNat (m0 X v)) (zOfNat a), ← zOfNat_mul (m0 X v) a, eR']
      exact hchain
    have hsum := sumZ_le hper_v
    rw [sumZ_mul_left, sumZ_mul_left] at hsum
    have hgar : sumZ X.n (fun v => sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (X.W v u w) * D u w))) = Zedge := by
      unfold Zedge
      rw [sumZ_swap]
      apply sumZ_congr; intro u hu
      rw [sumZ_swap]
      apply sumZ_congr; intro w hw
      rw [sumZ_mul_right, ← zOfNat_sumNat]
      have hm1 : sumNat X.n (fun v => X.W v u w) = m1 X u w := by
        unfold m1; exact sumNat_congr (fun v hv => by rw [X.W_sym_12 v u w hv hu hw, X.W_sym_23 u v w hu hv hw])
      rw [hm1]
    rw [hgar] at hsum
    exact hsum
  -- Step 3: Multiply htri_sum by (2 * c) > 0 and substitute 2 * c * Zbvar <= a * Zedge!
  have hstep1 := zMul_le_mul_of_nonneg_left htri_sum (zOfNat_nonneg (2 * c))
  rw [zMul_add (zOfNat (r + s)), zMul_add (zOfNat (2 * c))] at hstep1
  have hterm_b : zLe (zOfNat (2 * c) * (zOfNat (r + s) * (zOfNat r * Zbvar)))
                     (zOfNat (r * ((r + s) * a)) * Zedge) := by
    have h2 := zMul_le_mul_of_nonneg_left hvar_bound (zOfNat_nonneg (r * (r + s)))
    have eL : zOfNat (r * (r + s)) * (zOfNat (2 * c) * Zbvar) =
        zOfNat (2 * c) * (zOfNat (r + s) * (zOfNat r * Zbvar)) := by
      rw [← zMul_assoc, ← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul, ← zOfNat_mul]
      apply congrArg (fun k => zOfNat k * Zbvar)
      rw [n_mul_comm (r * (r + s)) (2 * c), n_mul_comm r (r + s), ← n_mul_assoc (2 * c) (r + s) r]
    have eR : zOfNat (r * (r + s)) * (zOfNat a * Zedge) = zOfNat (r * ((r + s) * a)) * Zedge := by
      rw [← zMul_assoc, ← zOfNat_mul, n_mul_assoc r (r + s) a]
    rw [eL, eR] at h2
    exact h2
  have hcomb := zLe_trans hstep1 (zLe_add (zLe_refl _) hterm_b)
  -- Align LHS = zOfNat (r * (2 * s * c)) * Zedge and move zOfNat (r * ((r + s) * a)) * Zedge to LHS!
  have eL_fin : zOfNat (2 * c) * (zOfNat (r * s) * Zedge) = zOfNat (r * (2 * s * c)) * Zedge := by
    rw [← zMul_assoc, ← zOfNat_mul]
    apply congrArg (fun k => zOfNat k * Zedge)
    rw [n_mul_comm (2 * c) (r * s), n_mul_assoc r s (2 * c), n_mul_comm s (2 * c),
        n_mul_right_comm 2 c s]
  have eR_disp : zOfNat (2 * c) * (zOfNat (r + s) * (zOfNat s * Zdisp)) =
      zOfNat (2 * c * (r + s) * s) * Zdisp := by
    rw [← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, ← zOfNat_mul]
  rw [eL_fin, eR_disp] at hcomb
  -- Subtract zOfNat (r * ((r + s) * a)) * Zedge from both sides!
  apply zLe_of_add_le_add_right (c := zOfNat (r * ((r + s) * a)) * Zedge)
  have hLHS : zEq (zOfNat r * (zOfNat (2 * s * c) - zOfNat ((r + s) * a)) * Zedge +
                   zOfNat (r * ((r + s) * a)) * Zedge)
                  (zOfNat (r * (2 * s * c)) * Zedge) := by
    rw [zMul_sub, zSub_mul, ← zOfNat_mul r (2 * s * c), ← zOfNat_mul r ((r + s) * a),
        zSub_eq_add_neg, zAdd_assoc]
    have hc0 := zAdd_neg_self_eq_zero (zOfNat (r * ((r + s) * a)) * Zedge)
    rw [zAdd_comm] at hc0
    have h0 := zEq_add_congr (zEq_refl (zOfNat (r * (2 * s * c)) * Zedge)) hc0
    rw [zAdd_zero] at h0
    exact h0
  exact zLe_of_zEq_left hLHS hcomb

/-- **COROLLARY 2B (CANONICAL RATIONAL CHOICE `theta = (2c - a) / (2a)`):**
    Whenever `0 < a` and `a < 2 * c` (i.e. `gamma_link = a / c < 2`),
      `(2c - a)^2 * qTwoEdgeEnergy(f) <= 4 * c * (2c + a) * qBaryDisplacement(f, b)`,
    equivalently `D^2(f, b) >= [(2 - gamma_link)^2 / (2 * (2 + gamma_link))] * E_P(f)`. -/
theorem nonlinear_cat0_barycentric_canonical {V : Type} (X : Pure2Complex) (S : RatCat0Sq V)
    (f b : Nat → V) (a c : Nat) (ha : 0 < a) (hlt : a < 2 * c)
    (hlink : LinkCat0Poincare X S f a c)
    (hbary : ∀ v, v < X.n → IsLinkBarycenter X S f v (b v)) :
    qLe (qSmulNat ((2 * c - a) * (2 * c - a)) (qTwoEdgeEnergy X S f))
        (qSmulNat (4 * c * (2 * c + a)) (qBaryDisplacement X S f b)) := by
  have hc : 0 < c := by
    cases c with
    | zero => exact False.elim (Nat.not_lt_zero a hlt)
    | succ c' => exact Nat.zero_lt_succ c'
  rcases n_exists_add_of_le (hlt : a + 1 ≤ 2 * c) with ⟨d, hd⟩
  have hr_eq : 2 * c - a = d + 1 := by
    have hsum : (d + 1) + a = 2 * c := by
      rw [n_add_comm (d + 1) a, ← n_add_assoc a d 1, n_add_right_comm a d 1]
      exact hd
    rw [← hsum]; exact n_add_sub_cancel (d + 1) a
  let r := 2 * c - a
  let s := 2 * a
  have hr : 0 < r := by unfold r; rw [hr_eq]; exact Nat.zero_lt_succ d
  have hs : 0 < s := n_mul_pos (Nat.zero_lt_succ 1) ha
  have hmain := nonlinear_cat0_barycentric_trickling_down X S f b a c r s hc hr hs hlink hbary
  -- Compute: r + s = 2c + a, and 2*s*c - (r + s)*a = 4ac - (2c + a)a = a*(2c - a) = a*r!
  have hrs : r + s = 2 * c + a := by
    unfold r s
    have h2a : 2 * a = a + a := by rw [n_succ_mul 1 a, n_one_mul]
    rw [h2a, ← n_add_assoc, n_sub_add_cancel_of_le (Nat.le_of_lt hlt)]
  have hcoeff_L : zEq (zOfNat r * (zOfNat (2 * s * c) - zOfNat ((r + s) * a)))
                      (zOfNat a * zOfNat (r * r)) := by
    rw [hrs]
    have h2sc : 2 * s * c = (2 * c + a) * a + a * r := by
      unfold r s
      rw [n_add_mul (2 * c) a a, n_add_assoc, ← n_mul_add a a (2 * c - a),
          n_add_comm a (2 * c - a), n_sub_add_cancel_of_le (Nat.le_of_lt hlt)]
      -- LHS = 2 * (2 * a) * c, RHS = 2*c*a + a*(2*c)
      rw [n_mul_comm a (2 * c), n_succ_mul 1 a, n_one_mul, n_mul_add 2 a a,
          n_add_mul (2 * a) (2 * a) c, n_mul_right_comm 2 a c]
    rw [h2sc, zOfNat_add]
    have hsub : zEq (zOfNat ((2 * c + a) * a) + zOfNat (a * r) - zOfNat ((2 * c + a) * a))
                    (zOfNat (a * r)) := by
      rw [zSub_eq_add_neg, zAdd_comm (zOfNat ((2 * c + a) * a)) (zOfNat (a * r)), zAdd_assoc]
      have h0 := zEq_add_congr (zEq_refl (zOfNat (a * r))) (zAdd_neg_self_eq_zero (zOfNat ((2 * c + a) * a)))
      rw [zAdd_zero] at h0
      exact h0
    have hm := zEq_mul_left_congr (zOfNat r) hsub
    rw [← zOfNat_mul r (a * r), n_mul_comm r (a * r), n_mul_assoc a r r, zOfNat_mul a (r * r)] at hm
    exact hm
  have hcoeff_R : 2 * c * (r + s) * s = a * (4 * c * (2 * c + a)) := by
    rw [hrs]; unfold s
    rw [← n_mul_assoc (2 * c * (2 * c + a)) 2 a, n_mul_comm (2 * c * (2 * c + a) * 2) a]
    apply congrArg (a * ·)
    rw [n_mul_right_comm (2 * c) (2 * c + a) 2, n_mul_right_comm 2 c 2]
  rcases qScaled_clear3 (qTwoEdgeEnergy X S f) (qBaryDisplacement X S f b) qZero with ⟨K, hK, zE, zD, _, hE, hD, _⟩
  have hz := qScaled_le_of_qLe (qScaled_smul _ hE) (qScaled_smul _ hD) hmain
  rw [hcoeff_R, zOfNat_mul a (4 * c * (2 * c + a)), zMul_assoc (zOfNat a)] at hz
  have hz' := zLe_of_zEq_left (zEq_mul_right_congr (zEq_symm hcoeff_L) zE) hz
  rw [zMul_assoc (zOfNat a)] at hz'
  have hcancel := zLe_of_mul_pos_left (zOfNat_pos ha) hz'
  exact qLe_of_qScaled hK (qScaled_smul (zOfNat (r * r)) hE) (qScaled_smul (zOfNat (4 * c * (2 * c + a))) hD) hcancel

/-- **COROLLARY 2B' (NONLINEAR CAT(0) HARMONIC FIXED-POINT RIGIDITY — OPPENHEIM F-CAT(0) CRITERION):**
    If every vertex link has `gamma_link = a / c < 2` (`0 < c`) and `f : Nat -> V` is
    CAT(0)-harmonic (`∀ v < n, d^2(f(v), b(v)) = 0`), then `f` has ZERO edge energy:
      `∀ u w < n, 0 < m1(u, w) → d^2(f(u), f(w)) = 0`! -/
theorem nonlinear_cat0_harmonic_rigidity {V : Type} (X : Pure2Complex) (S : RatCat0Sq V)
    (f b : Nat → V) (a c : Nat) (hc : 0 < c) (hlt : a < 2 * c)
    (hlink : LinkCat0Poincare X S f a c)
    (hbary : ∀ v, v < X.n → IsLinkBarycenter X S f v (b v))
    (hharm : ∀ v, v < X.n → qEq (S.d2 (f v) (b v)) qZero) :
    ∀ u w, u < X.n → w < X.n → 0 < m1 X u w → qEq (S.d2 (f u) (f w)) qZero := by
  -- Use r = 2*c - a > 0, s = 2*(a + 1) > 0 (works even when a = 0!)
  rcases n_exists_add_of_le (hlt : a + 1 ≤ 2 * c) with ⟨d, hd⟩
  have hpos_diff : 0 < 2 * c - a := by
    have hsum : (d + 1) + a = 2 * c := by
      rw [n_add_comm (d + 1) a, ← n_add_assoc a d 1, n_add_right_comm a d 1]
      exact hd
    rw [← hsum, n_add_sub_cancel]; exact Nat.zero_lt_succ d
  let r := 2 * c - a
  let s := 2 * (a + 1)
  have hs : 0 < s := n_mul_pos (Nat.zero_lt_succ 1) (Nat.zero_lt_succ a)
  have hmain := nonlinear_cat0_barycentric_trickling_down X S f b a c r s hc hpos_diff hs hlink hbary
  -- Show coefficient r * (2*s*c - (r + s)*a) > 0!
  have hcoeff_pos : zLt zZero (zOfNat r * (zOfNat (2 * s * c) - zOfNat ((r + s) * a))) := by
    apply zMul_pos (zOfNat_pos hpos_diff)
    unfold zLt zZero
    change 0 + (0 + (r + s) * a) < 2 * s * c + 0
    rw [n_zero_add, n_zero_add]
    -- Show (r + s) * a < 2 * s * c:
    -- Identity: `r + s = 2*c + a + 2` and `2*s*c - (r + s)*a = (a + 2) * (2*c - a) > 0`.
    have hrs : r + s = 2 * c + a + 2 := by
      unfold r s
      rw [n_mul_add 2 a 1, n_mul_one 2, ← n_add_assoc, n_succ_mul 1 a, n_one_mul,
          ← n_add_assoc, n_sub_add_cancel_of_le (Nat.le_of_lt hlt)]
    have hid : (r + s) * a + (a + 2) * r = 2 * s * c := by
      rw [hrs]
      unfold r s
      rw [n_add_mul (2 * c + a) 2 a, n_add_mul (2 * c) a a, n_add_mul a 2 (2 * c - a)]
      -- LHS = ((2ca + aa) + 2a) + (a(2c-a) + 2(2c-a))
      -- Group aa + a(2c-a) = a(2c), and 2a + 2(2c-a) = 2(2c) = 4c!
      have h1 : (2 * c * a + a * a + 2 * a) + (a * (2 * c - a) + 2 * (2 * c - a)) =
          2 * c * a + ((a * a + a * (2 * c - a)) + (2 * a + 2 * (2 * c - a))) := by
        rw [n_add_assoc (2 * c * a) (a * a) (2 * a), n_add_assoc (2 * c * a),
            n_add_add_add_comm (a * a) (2 * a) (a * (2 * c - a)) (2 * (2 * c - a))]
      rw [h1, ← n_mul_add a a (2 * c - a), ← n_mul_add 2 a (2 * c - a),
          n_add_comm a (2 * c - a), n_sub_add_cancel_of_le (Nat.le_of_lt hlt)]
      -- Now LHS = 2ca + (a*(2c) + 2*(2c)), RHS = 2 * (2 * (a + 1)) * c
      rw [n_mul_add 2 a 1, n_mul_one 2, n_mul_add 2 (2 * a) 2, n_add_mul,
          n_mul_comm a (2 * c), ← n_add_assoc, n_mul_right_comm 2 (2 * a) c,
          n_succ_mul 1 a, n_one_mul, n_mul_add (2 * c) a a, n_mul_assoc 2 2 c]
    rw [← hid]
    have hpos_term : 0 < (a + 2) * r := n_mul_pos (Nat.zero_lt_succ (a + 1)) hpos_diff
    have hlt' := n_add_lt_add_left hpos_term ((r + s) * a)
    exact hlt'
  -- Show qBaryDisplacement = 0 from hharm!
  rcases qScaled_clear_dist_mat X.n S f with ⟨Kf, hKf, Df, hDf, hDf_nn, _⟩
  have hdisp0 : qEq (qBaryDisplacement X S f b) qZero := by
    let K_b := qDenProd X.n (fun v => S.d2 (f v) (b v))
    have hKb : 0 < K_b := qDenProd_pos X.n _
    have hzero_sc : ∀ v, v < X.n → qScaled K_b (qSmulNat (m0 X v) (S.d2 (f v) (b v))) zZero := by
      intro v hv
      have hsc_v : qScaled K_b (S.d2 (f v) (b v)) zZero := by
        unfold qScaled
        have heq := hharm v hv
        unfold qEq qZero qOfZ at heq
        change zEq ((S.d2 (f v) (b v)).num * zOne) (zZero * zOfNat (S.d2 (f v) (b v)).den) at heq
        rw [zMul_one, zZero_mul] at heq
        rw [zZero_mul]
        have hm := zEq_mul_right_congr heq (zOfNat K_b)
        rw [zZero_mul] at hm
        exact zEq_symm hm
      have hsm := qScaled_smul (zOfNat (m0 X v)) hsc_v
      rw [zMul_zero] at hsm
      exact hsm
    have hsum_sc := qScaled_qSum K_b X.n _ (fun _ => zZero) hzero_sc
    rw [sumZ_eq_zero (fun _ _ => rfl)] at hsum_sc
    exact qEq_of_qScaled hKb hsum_sc (qScaled_zero K_b) (zEq_refl zZero)
  -- Therefore qTwoEdgeEnergy X S f <= 0, hence each term is 0!
  have hedge_sc : qScaled Kf (qTwoEdgeEnergy X S f)
      (sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X u w) * Df u w))) :=
    qScaled_qSum Kf X.n _ _ (fun u hu => qScaled_qSum Kf X.n _ _ (fun w hw => qScaled_smul _ (hDf u w hu hw)))
  have hdisp_sc0 : qScaled Kf (qBaryDisplacement X S f b) zZero := by
    unfold qScaled
    unfold qEq qZero qOfZ at hdisp0
    change zEq ((qBaryDisplacement X S f b).num * zOne) (zZero * zOfNat (qBaryDisplacement X S f b).den) at hdisp0
    rw [zMul_one, zZero_mul] at hdisp0
    rw [zZero_mul]
    have hm := zEq_mul_right_congr hdisp0 (zOfNat Kf)
    rw [zZero_mul] at hm
    exact zEq_symm hm
  have hz_le := qScaled_le_of_qLe (qScaled_smul _ hedge_sc) (qScaled_smul _ hdisp_sc0) hmain
  rw [zMul_zero] at hz_le
  have hedge_le0 : zLe (sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X u w) * Df u w))) zZero := by
    apply zLe_of_mul_pos_left hcoeff_pos
    rw [zMul_zero]
    exact hz_le
  have hedge_nn : zLe zZero (sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X u w) * Df u w))) :=
    sumZ_nonneg (fun u hu => sumZ_nonneg (fun w hw => zMul_nonneg (zOfNat_nonneg _) (hDf_nn u w hu hw)))
  have hedge_eq0 : zEq (sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X u w) * Df u w))) zZero :=
    zEq_antisymm hedge_le0 hedge_nn
  have houter := sumZ_eq_zero_of_nonneg
    (fun u hu => sumZ_nonneg (fun w hw => zMul_nonneg (zOfNat_nonneg _) (hDf_nn u w hu hw))) hedge_eq0
  intro u w hu hw hm1
  have hterm0 := sumZ_eq_zero_of_nonneg
    (fun w' hw' => zMul_nonneg (zOfNat_nonneg _) (hDf_nn u w' hu hw')) (houter u hu) w hw
  have hD0 : zEq (Df u w) zZero := by
    apply zEq_of_mul_pos_left (zOfNat_pos hm1)
    rw [zMul_zero]
    exact hterm0
  exact qEq_of_qScaled hKf (hDf u w hu hw) (qScaled_zero Kf) hD0

/-! ## 7. HEADLINE THEOREM 2C: Exact Nonlinear Sturm Variance-Decay Inequality (ZERO AXIOMS) -/

/-- **HEADLINE THEOREM 2C: NONLINEAR CAT(0) STURM VARIANCE-DECAY INEQUALITY (ZERO AXIOMS).**
    For ANY weighted pure 2-complex `X`, ANY CAT(0) space `(V, S)`, ANY map `f : Nat -> V`,
    and ANY Sturm barycenter map `b = T_P f`:
      `qGlobalAllPairsEnergy(b) + 2 * Mtot * sum_v V_v(f, b v) <= qGlobalAllPairsEnergy(f)`,
    equivalently:
      `E_Pi(T_P f) + sum_v V_v(f) <= E_Pi(f)`. -/
theorem nonlinear_cat0_sturm_variance_decay {V : Type} (X : Pure2Complex) (S : RatCat0Sq V)
    (f b : Nat → V) (hbary : ∀ v, v < X.n → IsLinkBarycenter X S f v (b v)) :
    qLe (qAdd (qGlobalAllPairsEnergy X S b)
              (qSmulNat (2 * Mtot X) (qSum X.n (fun v => qLinkBaryVar X S v f (b v)))))
        (qGlobalAllPairsEnergy X S f) := by
  let pts : Nat → V := fun i => if i < X.n then f i else b (i - X.n)
  rcases qScaled_clear_dist_mat (X.n + X.n) S pts with ⟨K, hK, D, hD, _, hDsym⟩
  have hlt_add : ∀ u, u < X.n → u < X.n + X.n := fun u hu => Nat.lt_of_lt_of_le hu (Nat.le_add_right X.n X.n)
  have hge_add : ∀ v, v < X.n → X.n + v < X.n + X.n := fun v hv => n_add_lt_add_left hv X.n
  have hpts_f : ∀ u, u < X.n → pts u = f u := fun u hu => z_ite_pos hu
  have hpts_b : ∀ v, v < X.n → pts (X.n + v) = b v := by
    intro v _; unfold pts
    rw [z_ite_neg (Nat.not_lt_of_ge (Nat.le_add_right X.n v)), n_add_comm X.n v, n_add_sub_cancel v X.n]
  have hdf : ∀ u w, u < X.n → w < X.n → qScaled K (S.d2 (f u) (f w)) (D u w) := by
    intro u w hu hw; have h := hD u w (hlt_add u hu) (hlt_add w hw); rw [hpts_f u hu, hpts_f w hw] at h; exact h
  have hdb : ∀ u w, u < X.n → w < X.n → qScaled K (S.d2 (b u) (b w)) (D (X.n + u) (X.n + w)) := by
    intro u w hu hw; have h := hD (X.n + u) (X.n + w) (hge_add u hu) (hge_add w hw)
    rw [hpts_b u hu, hpts_b w hw] at h; exact h
  have hdbf : ∀ v u, v < X.n → u < X.n → qScaled K (S.d2 (b v) (f u)) (D (X.n + v) u) := by
    intro v u hv hu; have h := hD (X.n + v) u (hge_add v hv) (hlt_add u hu)
    rw [hpts_b v hv, hpts_f u hu] at h; exact h
  have hdf_b : ∀ u v, u < X.n → v < X.n → qScaled K (S.d2 (f u) (b v)) (D u (X.n + v)) := by
    intro u v hu hv; have h := hD u (X.n + v) (hlt_add u hu) (hge_add v hv)
    rw [hpts_f u hu, hpts_b v hv] at h; exact h
  let Zall_b := sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m0 X u * m0 X w) * D (X.n + u) (X.n + w)))
  let Zall_f := sumZ X.n (fun x => sumZ X.n (fun y => zOfNat (m0 X x * m0 X y) * D x y))
  let ZV : Nat → Z := fun v => sumZ X.n (fun x => zOfNat (m1 X v x) * D (X.n + v) x)
  have hsc_b : qScaled K (qGlobalAllPairsEnergy X S b) Zall_b :=
    qScaled_qSum K X.n _ _ (fun u hu => qScaled_qSum K X.n _ _ (fun w hw => qScaled_smul _ (hdb u w hu hw)))
  have hsc_f : qScaled K (qGlobalAllPairsEnergy X S f) Zall_f :=
    qScaled_qSum K X.n _ _ (fun x hx => qScaled_qSum K X.n _ _ (fun y hy => qScaled_smul _ (hdf x y hx hy)))
  have hsc_V : qScaled K (qSum X.n (fun v => qLinkBaryVar X S v f (b v))) (sumZ X.n ZV) :=
    qScaled_qSum K X.n _ _ (fun v hv => qScaled_qSum K X.n _ _ (fun x hx => qScaled_smul _ (hdbf v x hv hx)))
  apply qLe_of_qScaled hK (qScaled_add hsc_b (qScaled_smul (zOfNat (2 * Mtot X)) hsc_V)) hsc_f
  -- For every pair (u, w):
  --   m0(u) m0(w) D(bu, bw) + m0(w) V_u + m0(u) V_w <= sum_{x,y} m1(u,x) m1(w,y) D(x, y)!
  have hpair : ∀ u, u < X.n → ∀ w, w < X.n →
      zLe (zOfNat (m0 X u * m0 X w) * D (X.n + u) (X.n + w) + zOfNat (m0 X w) * ZV u + zOfNat (m0 X u) * ZV w)
          (sumZ X.n (fun x => sumZ X.n (fun y => zOfNat (m1 X u x * m1 X w y) * D x y))) := by
    intro u hu w hw
    -- Step A: Sturm at u with z = b w, multiplied by m0(w):
    have hA_raw := qScaled_le_of_qLe
      (qScaled_add (qScaled_smul (zOfNat (m0 X u)) (hdb w u hw hu))
                   (qScaled_qSum K X.n _ _ (fun x hx => qScaled_smul _ (hdbf u x hu hx))))
      (qScaled_qSum K X.n _ _ (fun x hx => qScaled_smul _ (hdbf w x hw hx)))
      (hbary u hu (b w))
    have hA_sym := zEq_mul_left_congr (zOfNat (m0 X u)) (hDsym (X.n + u) (X.n + w) (hge_add u hu) (hge_add w hw))
    have hA1 := zLe_of_zEq_left (zEq_add_congr hA_sym (zEq_refl _)) hA_raw
    have hA2 := zMul_le_mul_of_nonneg_left hA1 (zOfNat_nonneg (m0 X w))
    -- Step B: For each x, Sturm at w with z = f x, multiplied by m1(u, x), summed over x:
    have hB : zLe
        (sumZ X.n (fun x => zOfNat (m1 X u x) * (zOfNat (m0 X w) * D x (X.n + w) + ZV w)))
        (sumZ X.n (fun x => zOfNat (m1 X u x) * sumZ X.n (fun y => zOfNat (m1 X w y) * D x y))) := by
      apply sumZ_le; intro x hx
      have hBx := qScaled_le_of_qLe
        (qScaled_add (qScaled_smul (zOfNat (m0 X w)) (hdf_b x w hx hw))
                     (qScaled_qSum K X.n _ _ (fun y hy => qScaled_smul _ (hdbf w y hw hy))))
        (qScaled_qSum K X.n _ _ (fun y hy => qScaled_smul _ (hdf x y hx hy)))
        (hbary w hw (f x))
      exact zMul_le_mul_of_nonneg_left hBx (zOfNat_nonneg _)
    -- Align LHS of hB with RHS of hA2 + m0(u) * ZV w!
    have hB_L : zEq
        (sumZ X.n (fun x => zOfNat (m1 X u x) * (zOfNat (m0 X w) * D x (X.n + w) + ZV w)))
        (zOfNat (m0 X w) * sumZ X.n (fun x => zOfNat (m1 X u x) * D (X.n + w) x) + zOfNat (m0 X u) * ZV w) := by
      have hsplit : sumZ X.n (fun x => zOfNat (m1 X u x) * (zOfNat (m0 X w) * D x (X.n + w) + ZV w)) =
          zOfNat (m0 X w) * sumZ X.n (fun x => zOfNat (m1 X u x) * D x (X.n + w)) + zOfNat (m0 X u) * ZV w := by
        have h1 : sumZ X.n (fun x => zOfNat (m1 X u x) * (zOfNat (m0 X w) * D x (X.n + w) + ZV w)) =
            sumZ X.n (fun x => zOfNat (m1 X u x) * (zOfNat (m0 X w) * D x (X.n + w))) +
            sumZ X.n (fun x => zOfNat (m1 X u x) * ZV w) := by
          rw [← sumZ_add]; exact sumZ_congr (fun x _ => zMul_add _ _ _)
        rw [h1, sumZ_mul_right, ← zOfNat_sumNat]
        apply congrArg (· + zOfNat (m0 X u) * ZV w)
        rw [← sumZ_mul_left]
        apply sumZ_congr; intro x _
        rw [← zMul_assoc, zMul_comm (zOfNat (m1 X u x)) (zOfNat (m0 X w)), zMul_assoc]
      rw [hsplit]
      apply zEq_add_congr _ (zEq_refl _)
      apply zEq_mul_left_congr
      exact sumZ_zEq_congr (fun x hx => zEq_mul_left_congr _ (hDsym x (X.n + w) (hlt_add x hx) (hge_add w hw)))
    have hB_R : sumZ X.n (fun x => zOfNat (m1 X u x) * sumZ X.n (fun y => zOfNat (m1 X w y) * D x y)) =
        sumZ X.n (fun x => sumZ X.n (fun y => zOfNat (m1 X u x * m1 X w y) * D x y)) := by
      apply sumZ_congr; intro x _; rw [← sumZ_mul_left]
      apply sumZ_congr; intro y _; rw [← zMul_assoc, ← zOfNat_mul]
    rw [hB_R] at hB
    have hB' := zLe_of_zEq_left (zEq_symm hB_L) hB
    have hA3 := zLe_add hA2 (zLe_refl (zOfNat (m0 X u) * ZV w))
    rw [zMul_add (zOfNat (m0 X w)), ← zMul_assoc, ← zOfNat_mul, n_mul_comm (m0 X w) (m0 X u)] at hA3
    exact zLe_trans hA3 hB'
  -- Sum hpair over all u, w < X.n!
  have hsum := sumZ_le (fun u hu => sumZ_le (fun w hw => hpair u hu w hw))
  have hL_eq : sumZ X.n (fun u => sumZ X.n (fun w =>
        zOfNat (m0 X u * m0 X w) * D (X.n + u) (X.n + w) + zOfNat (m0 X w) * ZV u + zOfNat (m0 X u) * ZV w)) =
      Zall_b + zOfNat (2 * Mtot X) * sumZ X.n ZV := by
    have h1 : sumZ X.n (fun u => sumZ X.n (fun w =>
          zOfNat (m0 X u * m0 X w) * D (X.n + u) (X.n + w) + zOfNat (m0 X w) * ZV u + zOfNat (m0 X u) * ZV w)) =
        Zall_b + sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m0 X w) * ZV u)) +
                 sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m0 X u) * ZV w)) := by
      unfold Zall_b
      rw [← sumZ_add, ← sumZ_add]
      apply sumZ_congr; intro u _
      rw [← sumZ_add, ← sumZ_add]
    have h2 : sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m0 X w) * ZV u)) = zOfNat (Mtot X) * sumZ X.n ZV := by
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro u _
      rw [sumZ_mul_right, ← zOfNat_sumNat]; rfl
    have h3 : sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m0 X u) * ZV w)) = zOfNat (Mtot X) * sumZ X.n ZV := by
      rw [sumZ_swap, ← sumZ_mul_left]
      apply sumZ_congr; intro w _
      rw [sumZ_mul_right, ← zOfNat_sumNat]; rfl
    rw [h1, h2, h3, zAdd_assoc]
    apply congrArg (Zall_b + ·)
    rw [zOfNat_mul]
    change zOfNat (Mtot X) * sumZ X.n ZV + zOfNat (Mtot X) * sumZ X.n ZV = (zOne + zOne) * zOfNat (Mtot X) * sumZ X.n ZV
    rw [zAdd_mul, zOne_mul, zAdd_mul]
  have hR_eq : sumZ X.n (fun u => sumZ X.n (fun w =>
        sumZ X.n (fun x => sumZ X.n (fun y => zOfNat (m1 X u x * m1 X w y) * D x y)))) = Zall_f := by
    -- Swap u, w inside x, y!
    have hs1 : sumZ X.n (fun u => sumZ X.n (fun w =>
          sumZ X.n (fun x => sumZ X.n (fun y => zOfNat (m1 X u x * m1 X w y) * D x y)))) =
        sumZ X.n (fun x => sumZ X.n (fun y =>
          sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X u x * m1 X w y) * D x y)))) := by
      rw [sumZ_swap]
      have hmid : sumZ X.n (fun w => sumZ X.n (fun u =>
            sumZ X.n (fun x => sumZ X.n (fun y => zOfNat (m1 X u x * m1 X w y) * D x y)))) =
          sumZ X.n (fun w => sumZ X.n (fun x =>
            sumZ X.n (fun u => sumZ X.n (fun y => zOfNat (m1 X u x * m1 X w y) * D x y)))) :=
        sumZ_congr (fun w _ => sumZ_swap X.n X.n _)
      rw [hmid, sumZ_swap]
      apply sumZ_congr; intro x _
      have hmid2 : sumZ X.n (fun w => sumZ X.n (fun u => sumZ X.n (fun y => zOfNat (m1 X u x * m1 X w y) * D x y))) =
          sumZ X.n (fun w => sumZ X.n (fun y => sumZ X.n (fun u => zOfNat (m1 X u x * m1 X w y) * D x y))) :=
        sumZ_congr (fun w _ => sumZ_swap X.n X.n _)
      rw [hmid2, sumZ_swap]
      exact sumZ_congr (fun y _ => sumZ_swap X.n X.n _)
    rw [hs1]
    unfold Zall_f
    apply sumZ_congr; intro x hx
    apply sumZ_congr; intro y hy
    have hinner : sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X u x * m1 X w y) * D x y)) =
        zOfNat (m0 X x * m0 X y) * D x y := by
      have hf : sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (m1 X u x * m1 X w y) * D x y)) =
          sumZ X.n (fun u => zOfNat (m1 X u x) * (sumZ X.n (fun w => zOfNat (m1 X w y)) * D x y)) := by
        apply sumZ_congr; intro u _
        rw [← sumZ_mul_right, ← sumZ_mul_left]
        apply sumZ_congr; intro w _
        rw [zOfNat_mul, zMul_assoc]
      rw [hf, sumZ_mul_right, ← zOfNat_sumNat, ← zOfNat_sumNat, ← zMul_assoc, ← zOfNat_mul]
      have hx' : sumNat X.n (fun u => m1 X u x) = m0 X x := sumNat_congr (fun u hu => m1_sym X hu hx)
      have hy' : sumNat X.n (fun w => m1 X w y) = m0 X y := sumNat_congr (fun w hw => m1_sym X hw hy)
      rw [hx', hy']
    exact hinner
  rw [hL_eq, hR_eq] at hsum
  exact hsum

end HdxLocalToGlobalCat0.NonlinearCat0HDX
