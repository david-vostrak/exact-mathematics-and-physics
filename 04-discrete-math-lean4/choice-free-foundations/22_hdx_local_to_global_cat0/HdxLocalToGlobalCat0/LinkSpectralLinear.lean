/-
SPDX-License-Identifier: Apache-2.0

Zero-axiom constructive Lean 4 formalization of Oppenheim's
Trickling-Down Theorem (2018) for weighted pure 2-dimensional simplicial complexes:

  If every vertex link X_v satisfies the local spectral gap
      E_{X_v}(f) >= (1 - lambda) Var_{X_v}(f)   with lambda = p/q < 1/2
  and the 1-skeleton of X is connected, then for every f orthogonal to constants:
      <f, P f>_0 <= (lambda / (1 - lambda)) ||f||_0^2.

Proof architecture (pure finite-dimensional quadratic forms over Z and Q,
zero spectral theorem, zero real analysis, zero Mathlib, zero axioms):
  1. Exact Garland Dirichlet identity: sum_v E_{X_v}(f) = E_X(f).
  2. Exact Garland-Oppenheim link-variance identity:
       sum_v Var_{X_v}(f) = 2 E_X(f) - ||(I - P) f||_0^2.
  3. Global operator gap: (q - p) ||(I - P) h||_0^2 >= (q - 2p) E_X(h).
  4. Constructive PSD Cauchy-Schwarz for the Dirichlet bilinear form B(f, h).
  5. Constructive integer Schur-complement surjectivity of injective square matrices
     over Z (producing d > 0 and h with (I - P) h = d * f for every f perp 1).
  6. Combining (3), (4), (5) yields (q - p) <f, P f>_0 <= p ||f||_0^2, lifted to QRat.
-/

import HdxLocalToGlobalCat0.Core

namespace HdxLocalToGlobalCat0.LinkSpectralLinear

open HdxLocalToGlobalCat0.Core

/-! ## 1. Finite Nat Sums & Products (Zero Axioms) -/

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_zero (f : Nat → Nat) : sumNat 0 f = 0 := rfl
theorem sumNat_succ (n : Nat) (f : Nat → Nat) : sumNat (n + 1) f = sumNat n f + f n := rfl

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_succ, sumNat_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumNat_eq_zero {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = 0) :
    sumNat n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_succ, sumNat_succ, sumNat_succ, ih, n_add_assoc, n_add_assoc]
    apply congrArg (sumNat n f + ·)
    rw [← n_add_assoc, n_add_comm (sumNat n g) (f n), n_add_assoc]

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    symm
    exact sumNat_eq_zero (fun _ _ => rfl)
  | succ m ih =>
    rw [sumNat_succ, ih, ← sumNat_add]
    rfl

theorem zOfNat_sumNat (n : Nat) (f : Nat → Nat) :
    zOfNat (sumNat n f) = sumZ n (fun i => zOfNat (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_succ, sumZ_succ, zOfNat_add, ih]

def prodNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodNat n f * f n

theorem prodNat_pos (n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → 0 < f i) :
    0 < prodNat n f := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    exact n_mul_pos (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

def prodNatSkip (n k : Nat) (f : Nat → Nat) : Nat :=
  prodNat n (fun i => if i = k then 1 else f i)

theorem prodNatSkip_pos (n k : Nat) (f : Nat → Nat) (h : ∀ i, i < n → 0 < f i) :
    0 < prodNatSkip n k f := by
  apply prodNat_pos
  intro i hi
  match decEq i k with
  | isTrue heq => rw [z_ite_pos heq]; exact Nat.zero_lt_one
  | isFalse hne => rw [z_ite_neg hne]; exact h i hi

theorem prodNatSkip_mul (n k : Nat) (hk : k < n) (f : Nat → Nat) :
    prodNatSkip n k f * f k = prodNat n f := by
  unfold prodNatSkip
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    change (prodNat n (fun i => if i = k then 1 else f i) * (if n = k then 1 else f n)) * f k =
           prodNat n f * f n
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt =>
      have hne : n ≠ k := Nat.ne_of_gt hlt
      rw [z_ite_neg hne, n_mul_right_comm, ih hlt]
    | inr heq =>
      subst heq
      rw [z_ite_pos rfl, n_mul_one]
      have hprod : prodNat k (fun i => if i = k then 1 else f i) = prodNat k f := by
        have hcongr : ∀ m, (∀ i, i < m → (if i = k then 1 else f i) = f i) →
            prodNat m (fun i => if i = k then 1 else f i) = prodNat m f := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            change prodNat m _ * (if m = k then 1 else f m) = prodNat m f * f m
            rw [ihm (fun i hi => hm i (Nat.lt_succ_of_lt hi)), hm m (Nat.lt_succ_self m)]
        exact hcongr k (fun i hi => z_ite_neg (Nat.ne_of_lt hi))
      rw [hprod]

/-! ## 2. Weighted Pure 2-Dimensional Simplicial Complex -/

/-- A weighted pure 2-dimensional simplicial complex on vertices `{0, ..., n-1}`.
    `W u v w` is the nonnegative integer weight of the triangle `{u, v, w}`. -/
structure Pure2Complex where
  n : Nat
  W : Nat → Nat → Nat → Nat
  W_sym_12 : ∀ u v w, u < n → v < n → w < n → W u v w = W v u w
  W_sym_23 : ∀ u v w, u < n → v < n → w < n → W u v w = W u w v
  W_irrefl : ∀ u w, u < n → w < n → W u u w = 0
  m0_pos : ∀ u, u < n → 0 < sumNat n (fun v => sumNat n (fun w => W u v w))

/-- Edge weight `m1(u, v) = sum_w W(u, v, w)`. -/
def m1 (X : Pure2Complex) (u v : Nat) : Nat :=
  sumNat X.n (fun w => X.W u v w)

/-- Vertex weight `m0(u) = sum_v m1(u, v)`. -/
def m0 (X : Pure2Complex) (u : Nat) : Nat :=
  sumNat X.n (fun v => m1 X u v)

theorem m1_sym (X : Pure2Complex) {u v : Nat} (hu : u < X.n) (hv : v < X.n) :
    m1 X u v = m1 X v u :=
  sumNat_congr (fun w hw => X.W_sym_12 u v w hu hv hw)

theorem m1_irrefl (X : Pure2Complex) {u : Nat} (hu : u < X.n) :
    m1 X u u = 0 :=
  sumNat_eq_zero (fun w hw => X.W_irrefl u w hu hw)

theorem W_sym_13 (X : Pure2Complex) {u v w : Nat} (hu : u < X.n) (hv : v < X.n) (hw : w < X.n) :
    X.W u v w = X.W w v u := by
  rw [X.W_sym_12 u v w hu hv hw, X.W_sym_23 v u w hv hu hw, X.W_sym_12 v w u hv hw hu]

theorem m0_pos_of_lt (X : Pure2Complex) {u : Nat} (hu : u < X.n) : 0 < m0 X u :=
  X.m0_pos u hu

/-- Total vertex weight `M_tot = sum_u m0(u)`. -/
def Mtot (X : Pure2Complex) : Nat :=
  sumNat X.n (fun u => m0 X u)

/-- Product of all vertex weights `Pi0 = prod_u m0(u) > 0`. -/
def Pi0 (X : Pure2Complex) : Nat :=
  prodNat X.n (fun u => m0 X u)

/-- Cofactor weight `cof(v) = prod_{u != v} m0(u)`, satisfying `cof(v) * m0(v) = Pi0`. -/
def cof (X : Pure2Complex) (v : Nat) : Nat :=
  prodNatSkip X.n v (fun u => m0 X u)

theorem Pi0_pos (X : Pure2Complex) : 0 < Pi0 X :=
  prodNat_pos X.n (fun u => m0 X u) (fun _ hu => m0_pos_of_lt X hu)

theorem cof_pos (X : Pure2Complex) (v : Nat) : 0 < cof X v :=
  prodNatSkip_pos X.n v (fun u => m0 X u) (fun _ hu => m0_pos_of_lt X hu)

theorem cof_mul_m0 (X : Pure2Complex) {v : Nat} (hv : v < X.n) :
    cof X v * m0 X v = Pi0 X :=
  prodNatSkip_mul X.n v hv (fun u => m0 X u)

/-! ## 3. Exact Integer Quadratic Forms & Garland-Oppenheim Identities -/

/-- Weighted L2 norm squared `||f||_0^2 = sum_u m0(u) f(u)^2`. -/
def normSq (X : Pure2Complex) (f : Nat → Z) : Z :=
  sumZ X.n (fun u => zOfNat (m0 X u) * (f u * f u))

/-- Walk sum `(m0(u) * (P f)(u)) = sum_v m1(u, v) f(v)`. -/
def walkSum (X : Pure2Complex) (f : Nat → Z) (u : Nat) : Z :=
  sumZ X.n (fun v => zOfNat (m1 X u v) * f v)

/-- Walk bilinear form `<f, P g>_0 = sum_{u,v} m1(u, v) f(u) g(v)`. -/
def walkBilin (X : Pure2Complex) (f g : Nat → Z) : Z :=
  sumZ X.n (fun u => f u * walkSum X g u)

/-- Walk quadratic form `<f, P f>_0`. -/
def walkForm (X : Pure2Complex) (f : Nat → Z) : Z :=
  walkBilin X f f

/-- Unnormalized Laplacian action `(L f)(u) = m0(u) f(u) - sum_v m1(u, v) f(v)`. -/
def lapAction (X : Pure2Complex) (f : Nat → Z) (u : Nat) : Z :=
  zOfNat (m0 X u) * f u - walkSum X f u

/-- Dirichlet bilinear form `B(f, g) = <f, (I - P) g>_0 = sum_u f(u) (L g)(u)`. -/
def dirBilin (X : Pure2Complex) (f g : Nat → Z) : Z :=
  sumZ X.n (fun u => f u * lapAction X g u)

/-- Global Dirichlet form `E_X(f) = <f, (I - P) f>_0 = ||f||_0^2 - <f, P f>_0`. -/
def dirForm (X : Pure2Complex) (f : Nat → Z) : Z :=
  dirBilin X f f

/-- Twice the global edge Dirichlet energy `sum_{u,v} m1(u,v) (f(u) - f(v))^2`. -/
def twoEdgeDir (X : Pure2Complex) (f : Nat → Z) : Z :=
  sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * ((f u - f v) * (f u - f v))))

/-- Twice the local link Dirichlet energy at vertex `v`: `sum_{u,w} W(v,u,w) (f(u) - f(w))^2`. -/
def twoLinkDir (X : Pure2Complex) (v : Nat) (f : Nat → Z) : Z :=
  sumZ X.n (fun u => sumZ X.n (fun w => zOfNat (X.W v u w) * ((f u - f w) * (f u - f w))))

/-- Cleared local link variance `m0(v) * Var_{X_v}(f) = m0(v) * sum_u m1(v,u) f(u)^2 - (walkSum f v)^2`. -/
def linkVarCleared (X : Pure2Complex) (v : Nat) (f : Nat → Z) : Z :=
  zOfNat (m0 X v) * sumZ X.n (fun u => zOfNat (m1 X v u) * (f u * f u)) -
    walkSum X f v * walkSum X f v

/-- Cleared squared norm of `(I - P) f`: `Pi0 * ||(I - P) f||_0^2 = sum_v cof(v) (L f v)^2`. -/
def clearedLapNormSq (X : Pure2Complex) (f : Nat → Z) : Z :=
  sumZ X.n (fun v => zOfNat (cof X v) * (lapAction X f v * lapAction X f v))

theorem dirBilin_eq_inner_sub_walk (X : Pure2Complex) (f g : Nat → Z) :
    dirBilin X f g =
      sumZ X.n (fun u => zOfNat (m0 X u) * (f u * g u)) - walkBilin X f g := by
  unfold dirBilin walkBilin lapAction
  rw [← sumZ_sub]
  apply sumZ_congr; intro u _
  rw [zMul_sub, zMul_comm (f u) (zOfNat (m0 X u) * g u), zMul_assoc, zMul_comm (g u) (f u)]

theorem dirForm_eq_normSq_sub_walkForm (X : Pure2Complex) (f : Nat → Z) :
    dirForm X f = normSq X f - walkForm X f :=
  dirBilin_eq_inner_sub_walk X f f

theorem walkBilin_sym (X : Pure2Complex) (f g : Nat → Z) :
    walkBilin X f g = walkBilin X g f := by
  unfold walkBilin walkSum
  have h1 : sumZ X.n (fun u => f u * sumZ X.n (fun v => zOfNat (m1 X u v) * g v)) =
      sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f u * g v))) := by
    apply sumZ_congr; intro u _
    rw [← sumZ_mul_left]
    apply sumZ_congr; intro v _
    rw [zMul_comm (f u), zMul_assoc, zMul_comm (g v) (f u)]
  have h2 : sumZ X.n (fun v => g v * sumZ X.n (fun u => zOfNat (m1 X v u) * f u)) =
      sumZ X.n (fun v => sumZ X.n (fun u => zOfNat (m1 X v u) * (g v * f u))) := by
    apply sumZ_congr; intro v _
    rw [← sumZ_mul_left]
    apply sumZ_congr; intro u _
    rw [zMul_comm (g v), zMul_assoc, zMul_comm (f u) (g v)]
  rw [h1, h2, sumZ_swap]
  apply sumZ_congr; intro v hv
  apply sumZ_congr; intro u hu
  rw [m1_sym X hu hv, zMul_comm (f u) (g v)]

theorem dirBilin_sym (X : Pure2Complex) (f g : Nat → Z) :
    dirBilin X f g = dirBilin X g f := by
  rw [dirBilin_eq_inner_sub_walk, dirBilin_eq_inner_sub_walk, walkBilin_sym]
  have h : sumZ X.n (fun u => zOfNat (m0 X u) * (f u * g u)) =
      sumZ X.n (fun u => zOfNat (m0 X u) * (g u * f u)) :=
    sumZ_congr (fun u _ => by rw [zMul_comm (f u) (g u)])
  rw [h]

theorem dirBilin_add_left (X : Pure2Complex) (f1 f2 g : Nat → Z) :
    dirBilin X (fun u => f1 u + f2 u) g = dirBilin X f1 g + dirBilin X f2 g := by
  unfold dirBilin
  rw [← sumZ_add]
  exact sumZ_congr (fun u _ => zAdd_mul (f1 u) (f2 u) (lapAction X g u))

theorem dirBilin_smul_left (X : Pure2Complex) (c : Z) (f g : Nat → Z) :
    dirBilin X (fun u => c * f u) g = c * dirBilin X f g := by
  unfold dirBilin
  rw [← sumZ_mul_left]
  exact sumZ_congr (fun u _ => zMul_assoc c (f u) (lapAction X g u))

theorem dirBilin_add_right (X : Pure2Complex) (f g1 g2 : Nat → Z) :
    dirBilin X f (fun u => g1 u + g2 u) = dirBilin X f g1 + dirBilin X f g2 := by
  rw [dirBilin_sym, dirBilin_add_left, dirBilin_sym X g1 f, dirBilin_sym X g2 f]

theorem dirBilin_smul_right (X : Pure2Complex) (c : Z) (f g : Nat → Z) :
    dirBilin X f (fun u => c * g u) = c * dirBilin X f g := by
  rw [dirBilin_sym, dirBilin_smul_left, dirBilin_sym X g f]

theorem dirBilin_zEq_congr_left (X : Pure2Complex) {f1 f2 : Nat → Z} (g : Nat → Z)
    (h : ∀ u, u < X.n → zEq (f1 u) (f2 u)) :
    zEq (dirBilin X f1 g) (dirBilin X f2 g) :=
  sumZ_zEq_congr (fun u hu => zEq_mul_right_congr (h u hu) _)

theorem twoEdgeDir_eq_two_dirForm (X : Pure2Complex) (f : Nat → Z) :
    zEq (twoEdgeDir X f) (zTwo * dirForm X f) := by
  unfold twoEdgeDir
  have hexpand : ∀ a b : Z, zEq ((a - b) * (a - b)) (a * a + b * b - zTwo * (a * b)) := by
    intro a b
    rw [zSub_mul, zMul_sub, zMul_sub, zMul_comm b a]
    have h2 : zTwo * (a * b) = a * b + a * b := by
      change (zOne + zOne) * (a * b) = a * b + a * b
      rw [zAdd_mul, zOne_mul]
    rw [h2]
    unfold zEq
    -- (a*a - ab) - (ab - b*b) vs (a*a + b*b) - (ab + ab)
    rw [zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg,
        zNeg_add, zNeg_neg, zNeg_add]
    rw [zAdd_assoc (a * a) (-(a * b)), zAdd_comm (-(a * b)) (-(a * b) + b * b),
        zAdd_assoc (-(a * b)) (b * b) (-(a * b)), zAdd_comm (b * b) (-(a * b)),
        ← zAdd_assoc (-(a * b)) (-(a * b)) (b * b),
        zAdd_comm (-(a * b) + -(a * b)) (b * b), ← zAdd_assoc (a * a) (b * b)]
  have hsum1 : zEq (sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * ((f u - f v) * (f u - f v)))))
      (sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f u * f u))) +
       sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f v * f v))) -
       zTwo * sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f u * f v)))) := by
    rw [← sumZ_mul_left, ← sumZ_add, ← sumZ_sub]
    apply sumZ_zEq_congr; intro u _
    rw [← sumZ_mul_left, ← sumZ_add, ← sumZ_sub]
    apply sumZ_zEq_congr; intro v _
    have hmul := zEq_mul_left_congr (zOfNat (m1 X u v)) (hexpand (f u) (f v))
    rw [zMul_sub (zOfNat (m1 X u v)) (f u * f u + f v * f v),
        zMul_add (zOfNat (m1 X u v)) (f u * f u) (f v * f v),
        ← zMul_assoc (zOfNat (m1 X u v)) zTwo, zMul_comm (zOfNat (m1 X u v)) zTwo, zMul_assoc] at hmul
    exact hmul
  have ht1 : sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f u * f u))) = normSq X f := by
    unfold normSq
    apply sumZ_congr; intro u _
    rw [sumZ_mul_right, ← zOfNat_sumNat]
    rfl
  have ht2 : sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f v * f v))) = normSq X f := by
    rw [sumZ_swap]
    unfold normSq
    apply sumZ_congr; intro v hv
    rw [sumZ_mul_right]
    have hsym : sumZ X.n (fun u => zOfNat (m1 X u v)) = zOfNat (m0 X v) := by
      rw [← zOfNat_sumNat]
      exact congrArg zOfNat (sumNat_congr (fun u hu => m1_sym X hu hv))
    rw [hsym]
  have ht3 : sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f u * f v))) = walkForm X f := by
    unfold walkForm walkBilin walkSum
    apply sumZ_congr; intro u _
    rw [← sumZ_mul_left]
    apply sumZ_congr; intro v _
    rw [← zMul_assoc, zMul_comm (zOfNat (m1 X u v)) (f u), zMul_assoc]
  rw [ht1, ht2, ht3] at hsum1
  have h2dir : normSq X f + normSq X f - zTwo * walkForm X f = zTwo * dirForm X f := by
    rw [dirForm_eq_normSq_sub_walkForm, zMul_sub]
    have h2n : zTwo * normSq X f = normSq X f + normSq X f := by
      change (zOne + zOne) * normSq X f = normSq X f + normSq X f
      rw [zAdd_mul, zOne_mul]
    rw [h2n]
  rw [h2dir] at hsum1
  exact hsum1

theorem dirForm_nonneg (X : Pure2Complex) (f : Nat → Z) : zLe zZero (dirForm X f) := by
  apply zLe_of_mul_pos_left (k := zTwo) (zOfNat_pos (Nat.zero_lt_succ 1))
  rw [zMul_zero]
  have hnn : zLe zZero (twoEdgeDir X f) := by
    unfold twoEdgeDir
    apply sumZ_nonneg; intro u _
    apply sumZ_nonneg; intro v _
    exact zMul_nonneg (zOfNat_nonneg _) (zSq_nonneg _)
  exact zLe_of_zEq_right hnn (twoEdgeDir_eq_two_dirForm X f)

/-- Exact Garland Dirichlet Identity: `sum_v twoLinkDir X v f = twoEdgeDir X f`. -/
theorem garland_dirichlet_identity (X : Pure2Complex) (f : Nat → Z) :
    sumZ X.n (fun v => twoLinkDir X v f) = twoEdgeDir X f := by
  unfold twoLinkDir twoEdgeDir
  rw [sumZ_swap]
  apply sumZ_congr; intro u hu
  rw [sumZ_swap]
  apply sumZ_congr; intro w hw
  rw [sumZ_mul_right]
  have hm1 : sumZ X.n (fun v => zOfNat (X.W v u w)) = zOfNat (m1 X u w) := by
    rw [← zOfNat_sumNat]
    apply congrArg zOfNat
    unfold m1
    apply sumNat_congr; intro v hv
    rw [X.W_sym_12 v u w hv hu hw, X.W_sym_23 u v w hu hv hw]
  rw [hm1]

/-- Exact Garland-Oppenheim Cleared Variance Identity:
    `sum_v cof(v) * linkVarCleared(v, f) = 2 * Pi0 * dirForm(f) - clearedLapNormSq(f)`. -/
theorem garland_variance_identity (X : Pure2Complex) (f : Nat → Z) :
    zEq (sumZ X.n (fun v => zOfNat (cof X v) * linkVarCleared X v f))
        (zTwo * (zOfNat (Pi0 X) * dirForm X f) - clearedLapNormSq X f) := by
  have hL : sumZ X.n (fun v => zOfNat (cof X v) * linkVarCleared X v f) =
      zOfNat (Pi0 X) * normSq X f -
      sumZ X.n (fun v => zOfNat (cof X v) * (walkSum X f v * walkSum X f v)) := by
    unfold linkVarCleared
    have hsplit : sumZ X.n (fun v => zOfNat (cof X v) *
        (zOfNat (m0 X v) * sumZ X.n (fun u => zOfNat (m1 X v u) * (f u * f u)) -
         walkSum X f v * walkSum X f v)) =
        sumZ X.n (fun v => zOfNat (Pi0 X) * sumZ X.n (fun u => zOfNat (m1 X v u) * (f u * f u))) -
        sumZ X.n (fun v => zOfNat (cof X v) * (walkSum X f v * walkSum X f v)) := by
      rw [← sumZ_sub]
      apply sumZ_congr; intro v hv
      rw [zMul_sub, ← zMul_assoc, ← zOfNat_mul, cof_mul_m0 X hv]
    rw [hsplit]
    have hfirst : sumZ X.n (fun v => zOfNat (Pi0 X) * sumZ X.n (fun u => zOfNat (m1 X v u) * (f u * f u))) =
        zOfNat (Pi0 X) * normSq X f := by
      rw [sumZ_mul_left, sumZ_swap]
      apply congrArg (zOfNat (Pi0 X) * ·)
      unfold normSq
      apply sumZ_congr; intro u hu
      rw [sumZ_mul_right, ← zOfNat_sumNat]
      have hsym : sumNat X.n (fun v => m1 X v u) = m0 X u :=
        sumNat_congr (fun v hv => m1_sym X hv hu)
      rw [hsym]
    rw [hfirst]
  have hR_lap : zEq (clearedLapNormSq X f)
      (zOfNat (Pi0 X) * normSq X f - zTwo * (zOfNat (Pi0 X) * walkForm X f) +
       sumZ X.n (fun v => zOfNat (cof X v) * (walkSum X f v * walkSum X f v))) := by
    unfold clearedLapNormSq lapAction
    have hexp : ∀ a b : Z, zEq ((a - b) * (a - b)) (a * a - zTwo * (a * b) + b * b) := by
      intro a b
      rw [zSub_mul, zMul_sub, zMul_sub, zMul_comm b a]
      have h2 : zTwo * (a * b) = a * b + a * b := by
        change (zOne + zOne) * (a * b) = a * b + a * b
        rw [zAdd_mul, zOne_mul]
      rw [h2, zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg,
          zNeg_add, zNeg_neg, zNeg_add]
      rw [zAdd_assoc (a * a) (-(a * b)), ← zAdd_assoc (-(a * b)) (-(a * b)) (b * b),
          ← zAdd_assoc (a * a) (-(a * b) + -(a * b)) (b * b)]
      exact zEq_refl _
    have hsum : zEq (sumZ X.n (fun v => zOfNat (cof X v) *
          ((zOfNat (m0 X v) * f v - walkSum X f v) * (zOfNat (m0 X v) * f v - walkSum X f v))))
        (sumZ X.n (fun v => zOfNat (cof X v) * ((zOfNat (m0 X v) * f v) * (zOfNat (m0 X v) * f v))) -
         zTwo * sumZ X.n (fun v => zOfNat (cof X v) * ((zOfNat (m0 X v) * f v) * walkSum X f v)) +
         sumZ X.n (fun v => zOfNat (cof X v) * (walkSum X f v * walkSum X f v))) := by
      rw [← sumZ_mul_left, ← sumZ_sub, ← sumZ_add]
      apply sumZ_zEq_congr; intro v _
      have hm := zEq_mul_left_congr (zOfNat (cof X v)) (hexp (zOfNat (m0 X v) * f v) (walkSum X f v))
      rw [zMul_add (zOfNat (cof X v)),
          zMul_sub (zOfNat (cof X v)) ((zOfNat (m0 X v) * f v) * (zOfNat (m0 X v) * f v)),
          ← zMul_assoc (zOfNat (cof X v)) zTwo, zMul_comm (zOfNat (cof X v)) zTwo,
          zMul_assoc zTwo (zOfNat (cof X v))] at hm
      exact hm
    have t1 : sumZ X.n (fun v => zOfNat (cof X v) * ((zOfNat (m0 X v) * f v) * (zOfNat (m0 X v) * f v))) =
        zOfNat (Pi0 X) * normSq X f := by
      unfold normSq
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro v hv
      rw [zMul4_swap (zOfNat (m0 X v)) (f v) (zOfNat (m0 X v)) (f v),
          ← zMul_assoc (zOfNat (cof X v)), ← zMul_assoc (zOfNat (cof X v)),
          ← zOfNat_mul (cof X v) (m0 X v), cof_mul_m0 X hv, zMul_assoc]
    have t2 : sumZ X.n (fun v => zOfNat (cof X v) * ((zOfNat (m0 X v) * f v) * walkSum X f v)) =
        zOfNat (Pi0 X) * walkForm X f := by
      unfold walkForm walkBilin
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro v hv
      rw [← zMul_assoc, ← zMul_assoc, ← zOfNat_mul, cof_mul_m0 X hv, zMul_assoc]
    rw [t1, t2] at hsum
    exact hsum
  -- Combine hL and hR_lap:
  -- LHS = Pi0 * normSq - W2
  -- RHS = 2 * Pi0 * (normSq - walkForm) - (Pi0 * normSq - 2 * Pi0 * walkForm + W2) = Pi0 * normSq - W2
  rw [hL, dirForm_eq_normSq_sub_walkForm, zMul_sub]
  have hRHS := zEq_sub_congr (zEq_refl (zTwo * (zOfNat (Pi0 X) * normSq X f - zOfNat (Pi0 X) * walkForm X f))) hR_lap
  apply zEq_trans _ (zEq_symm hRHS)
  let A := zOfNat (Pi0 X) * normSq X f
  let B := zOfNat (Pi0 X) * walkForm X f
  let C := sumZ X.n (fun v => zOfNat (cof X v) * (walkSum X f v * walkSum X f v))
  change zEq (A - C) (zTwo * (A - B) - (A - zTwo * B + C))
  rw [zMul_sub]
  have h2A : zTwo * A = A + A := by
    change (zOne + zOne) * A = A + A; rw [zAdd_mul, zOne_mul]
  rw [h2A]
  -- Check (A - C) = ((A + A - 2B) - (A - 2B + C))
  rw [zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg,
      zNeg_add, zNeg_add, zNeg_neg]
  -- Goal: zEq (A + -C) (A + A + -(zTwo * B) + (-A + zTwo * B + -C))
  have hcancel : zEq (A + A + -(zTwo * B) + (-A + zTwo * B + -C)) (A + -C) := by
    -- Rearrange to (A + -C) + (A + -A) + (zTwo * B + -(zTwo * B))
    have hrearr : A + A + -(zTwo * B) + (-A + zTwo * B + -C) =
        (A + -C) + (A + -A) + (zTwo * B + -(zTwo * B)) := by
      rw [zAdd_assoc A A, zAdd_assoc A (A + -(zTwo * B)),
          zAdd_assoc (-A) (zTwo * B) (-C), zAdd_comm (zTwo * B) (-C),
          ← zAdd_assoc (-A) (-C) (zTwo * B),
          ← zAdd_assoc (A + -(zTwo * B)) (-A + -C) (zTwo * B),
          zAdd_assoc A (-(zTwo * B)) (-A + -C),
          zAdd_comm (-(zTwo * B)) (-A + -C),
          ← zAdd_assoc A (-A + -C) (-(zTwo * B)),
          ← zAdd_assoc A (-A) (-C),
          zAdd_assoc (A + -A + -C) (-(zTwo * B)) (zTwo * B),
          zAdd_comm (-(zTwo * B)) (zTwo * B),
          ← zAdd_assoc A (A + -A + -C) (zTwo * B + -(zTwo * B))]
      apply congrArg (· + (zTwo * B + -(zTwo * B)))
      rw [zAdd_comm (A + -A) (-C), ← zAdd_assoc]
    rw [hrearr]
    have h0 := zEq_add_congr (zEq_add_congr (zEq_refl (A + -C)) (zAdd_neg_self_eq_zero A))
                             (zAdd_neg_self_eq_zero (zTwo * B))
    rw [zAdd_zero, zAdd_zero] at h0
    exact h0
  exact zEq_symm hcancel

/-! ## 4. Oppenheim Global Operator Gap (Step 1 of Trickling-Down) -/

/-- Local link spectral gap predicate at vertex `v` for `lambda = p / q`:
    `q * m0(v) * twoLinkDir(v, f) >= 2 * (q - p) * linkVarCleared(v, f)`. -/
def LinkSpectralGap (X : Pure2Complex) (p q : Nat) : Prop :=
  ∀ (v : Nat), v < X.n → ∀ (f : Nat → Z),
    zLe (zTwo * (zOfNat q - zOfNat p) * linkVarCleared X v f)
        (zOfNat q * zOfNat (m0 X v) * twoLinkDir X v f)

/-- Exact Oppenheim global operator inequality:
    `(q - p) * Pi0 * ||(I - P) h||_0^2 >= (q - 2p) * Pi0 * E_X(h)`. -/
theorem oppenheim_operator_gap (X : Pure2Complex) (p q : Nat)
    (hlink : LinkSpectralGap X p q) (h : Nat → Z) :
    zLe ((zOfNat q - zTwo * zOfNat p) * (zOfNat (Pi0 X) * dirForm X h))
        ((zOfNat q - zOfNat p) * clearedLapNormSq X h) := by
  have hsum : zLe
      (sumZ X.n (fun v => zOfNat (cof X v) * (zTwo * (zOfNat q - zOfNat p) * linkVarCleared X v h)))
      (sumZ X.n (fun v => zOfNat (cof X v) * (zOfNat q * zOfNat (m0 X v) * twoLinkDir X v h))) := by
    apply sumZ_le; intro v hv
    exact zMul_le_mul_of_nonneg_left (hlink v hv h) (zOfNat_nonneg _)
  have hL_eq : sumZ X.n (fun v => zOfNat (cof X v) * (zTwo * (zOfNat q - zOfNat p) * linkVarCleared X v h)) =
      zTwo * (zOfNat q - zOfNat p) * sumZ X.n (fun v => zOfNat (cof X v) * linkVarCleared X v h) := by
    rw [← sumZ_mul_left]
    apply sumZ_congr; intro v _
    rw [← zMul_assoc, zMul_comm (zOfNat (cof X v)) (zTwo * (zOfNat q - zOfNat p)), zMul_assoc]
  have hR_eq : sumZ X.n (fun v => zOfNat (cof X v) * (zOfNat q * zOfNat (m0 X v) * twoLinkDir X v h)) =
      zOfNat q * zOfNat (Pi0 X) * twoEdgeDir X h := by
    rw [← garland_dirichlet_identity, ← sumZ_mul_left]
    apply sumZ_congr; intro v hv
    rw [← zMul_assoc, ← zMul_assoc, zMul_comm (zOfNat (cof X v)) (zOfNat q), zMul_assoc (zOfNat q),
        ← zOfNat_mul, cof_mul_m0 X hv]
  rw [hL_eq, hR_eq] at hsum
  have hL_var := zEq_mul_left_congr (zTwo * (zOfNat q - zOfNat p)) (garland_variance_identity X h)
  have hR_dir := zEq_mul_left_congr (zOfNat q * zOfNat (Pi0 X)) (twoEdgeDir_eq_two_dirForm X h)
  have hcomb : zLe
      (zTwo * (zOfNat q - zOfNat p) * (zTwo * (zOfNat (Pi0 X) * dirForm X h) - clearedLapNormSq X h))
      (zOfNat q * zOfNat (Pi0 X) * (zTwo * dirForm X h)) :=
    zLe_of_zEq_left (zEq_symm hL_var) (zLe_of_zEq_right hsum hR_dir)
  -- Factor out zTwo > 0:
  apply zLe_of_mul_pos_left (k := zTwo) (zOfNat_pos (Nat.zero_lt_succ 1))
  -- Need: zTwo * ((q - 2p) * (Pi0 * dir)) <= zTwo * ((q - p) * lapNorm)
  have hstep : zLe
      (zTwo * ((zOfNat q - zOfNat p) * (zTwo * (zOfNat (Pi0 X) * dirForm X h)) -
               (zOfNat q - zOfNat p) * clearedLapNormSq X h))
      (zTwo * (zOfNat q * (zOfNat (Pi0 X) * dirForm X h))) := by
    have eL : zTwo * (zOfNat q - zOfNat p) * (zTwo * (zOfNat (Pi0 X) * dirForm X h) - clearedLapNormSq X h) =
        zTwo * ((zOfNat q - zOfNat p) * (zTwo * (zOfNat (Pi0 X) * dirForm X h)) -
                (zOfNat q - zOfNat p) * clearedLapNormSq X h) := by
      rw [zMul_assoc, zMul_sub]
    have eR : zOfNat q * zOfNat (Pi0 X) * (zTwo * dirForm X h) =
        zTwo * (zOfNat q * (zOfNat (Pi0 X) * dirForm X h)) := by
      rw [zMul_comm zTwo (dirForm X h), ← zMul_assoc, zMul_comm _ zTwo, zMul_assoc]
    rw [eL, eR] at hcomb
    exact hcomb
  have hcancel2 := zLe_of_mul_pos_left (k := zTwo) (zOfNat_pos (Nat.zero_lt_succ 1)) hstep
  -- hcancel2 : (q - p) * (2 * E) - (q - p) * L <= q * E
  -- Therefore: (q - p) * (2 * E) - q * E <= (q - p) * L, and LHS = (q - 2p) * E!
  have hadd := zLe_sub_iff_add hcancel2
  -- hadd : (q - p) * (2 * E) <= q * E + (q - p) * L
  have halg : zEq ((zOfNat q - zTwo * zOfNat p) * (zOfNat (Pi0 X) * dirForm X h) +
                   zOfNat q * (zOfNat (Pi0 X) * dirForm X h))
                  ((zOfNat q - zOfNat p) * (zTwo * (zOfNat (Pi0 X) * dirForm X h))) := by
    let E := zOfNat (Pi0 X) * dirForm X h
    change zEq ((zOfNat q - zTwo * zOfNat p) * E + zOfNat q * E) ((zOfNat q - zOfNat p) * (zTwo * E))
    rw [← zAdd_mul (zOfNat q - zTwo * zOfNat p) (zOfNat q) E, ← zMul_assoc (zOfNat q - zOfNat p) zTwo E,
        zMul_comm (zOfNat q - zOfNat p) zTwo]
    apply zEq_mul_right_congr _ E
    rw [zMul_sub]
    have h2q : zTwo * zOfNat q = zOfNat q + zOfNat q := by
      change (zOne + zOne) * zOfNat q = zOfNat q + zOfNat q; rw [zAdd_mul, zOne_mul]
    rw [h2q, zSub_eq_add_neg, zSub_eq_add_neg, zAdd_assoc, zAdd_comm (-(zTwo * zOfNat p)) (zOfNat q), ← zAdd_assoc]
    exact zEq_refl _
  have hmain : zLe ((zOfNat q - zTwo * zOfNat p) * (zOfNat (Pi0 X) * dirForm X h) +
                    zOfNat q * (zOfNat (Pi0 X) * dirForm X h))
                   ((zOfNat q - zOfNat p) * clearedLapNormSq X h +
                    zOfNat q * (zOfNat (Pi0 X) * dirForm X h)) := by
    rw [zAdd_comm ((zOfNat q - zOfNat p) * clearedLapNormSq X h)]
    exact zLe_of_zEq_left halg hadd
  have hres := zLe_of_add_le_add_right hmain
  exact zMul_le_mul_of_nonneg_left hres (zOfNat_nonneg 2)

/-! ## 5. Constructive PSD Cauchy-Schwarz for the Dirichlet Bilinear Form -/

theorem dirBilin_zero_of_dirForm_zero (X : Pure2Complex) (f h : Nat → Z)
    (hh : zEq (dirForm X h) zZero) : zEq (dirBilin X f h) zZero := by
  have h2edge : zEq (twoEdgeDir X h) zZero := by
    have h1 := twoEdgeDir_eq_two_dirForm X h
    have h2 := zEq_mul_left_congr zTwo hh
    rw [zMul_zero] at h2
    exact zEq_trans h1 h2
  have hedge_zero : ∀ u, u < X.n → ∀ v, v < X.n →
      zEq (zOfNat (m1 X u v) * ((h u - h v) * (h u - h v))) zZero := by
    have houter := sumZ_eq_zero_of_nonneg
      (fun u _ => sumZ_nonneg (fun v _ => zMul_nonneg (zOfNat_nonneg _) (zSq_nonneg _)))
      h2edge
    intro u hu
    exact sumZ_eq_zero_of_nonneg (fun v _ => zMul_nonneg (zOfNat_nonneg _) (zSq_nonneg _)) (houter u hu)
  -- Express 2 * dirBilin X f h = sum_{u,v} m1(u,v) (f u - f v) (h u - h v)
  have h2bilin : zEq (sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * ((f u - f v) * (h u - h v)))))
      (zTwo * dirBilin X f h) := by
    have hterm : ∀ u v, zEq ((f u - f v) * (h u - h v))
        (f u * h u + f v * h v - f u * h v - f v * h u) := by
      intro u v
      rw [zSub_mul, zMul_sub, zMul_sub]
      rw [zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg,
          zNeg_add, zNeg_neg]
      rw [zAdd_assoc (f u * h u) (-(f u * h v)), zAdd_comm (-(f u * h v)) (-(f v * h u) + f v * h v),
          zAdd_assoc (-(f v * h u)) (f v * h v) (-(f u * h v)),
          zAdd_comm (-(f v * h u)) (f v * h v + -(f u * h v)),
          ← zAdd_assoc (f u * h u) (f v * h v + -(f u * h v)) (-(f v * h u)),
          ← zAdd_assoc (f u * h u) (f v * h v) (-(f u * h v))]
      exact zEq_refl _
    have hsum : zEq (sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * ((f u - f v) * (h u - h v)))))
        (sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f u * h u))) +
         sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f v * h v))) -
         sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f u * h v))) -
         sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f v * h u)))) := by
      rw [← sumZ_add, ← sumZ_sub, ← sumZ_sub]
      apply sumZ_zEq_congr; intro u _
      rw [← sumZ_add, ← sumZ_sub, ← sumZ_sub]
      apply sumZ_zEq_congr; intro v _
      have hm := zEq_mul_left_congr (zOfNat (m1 X u v)) (hterm u v)
      rw [zMul_sub (zOfNat (m1 X u v)) (f u * h u + f v * h v - f u * h v),
          zMul_sub (zOfNat (m1 X u v)) (f u * h u + f v * h v),
          zMul_add (zOfNat (m1 X u v)) (f u * h u)] at hm
      exact hm
    have t1 : sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f u * h u))) =
        sumZ X.n (fun u => zOfNat (m0 X u) * (f u * h u)) := by
      apply sumZ_congr; intro u _; rw [sumZ_mul_right, ← zOfNat_sumNat]; rfl
    have t2 : sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f v * h v))) =
        sumZ X.n (fun u => zOfNat (m0 X u) * (f u * h u)) := by
      rw [sumZ_swap]
      apply sumZ_congr; intro v hv
      rw [sumZ_mul_right, ← zOfNat_sumNat]
      exact congrArg (fun k => zOfNat k * (f v * h v)) (sumNat_congr (fun u hu => m1_sym X hu hv))
    have t3 : sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f u * h v))) =
        walkBilin X f h := by
      unfold walkBilin walkSum
      apply sumZ_congr; intro u _
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro v _
      rw [← zMul_assoc, zMul_comm (zOfNat (m1 X u v)) (f u), zMul_assoc]
    have t4 : sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * (f v * h u))) =
        walkBilin X f h := by
      rw [sumZ_swap]
      have hs : sumZ X.n (fun v => sumZ X.n (fun u => zOfNat (m1 X u v) * (f v * h u))) =
          walkBilin X h f := by
        unfold walkBilin walkSum
        rw [sumZ_swap]
        apply sumZ_congr; intro u _
        rw [← sumZ_mul_left]
        apply sumZ_congr; intro v _
        rw [zMul_comm (f v) (h u), ← zMul_assoc, zMul_comm (zOfNat (m1 X u v)) (h u), zMul_assoc]
      rw [hs, walkBilin_sym]
    rw [t1, t2, t3, t4] at hsum
    have hfin : zEq (sumZ X.n (fun u => zOfNat (m0 X u) * (f u * h u)) +
                     sumZ X.n (fun u => zOfNat (m0 X u) * (f u * h u)) -
                     walkBilin X f h - walkBilin X f h)
                    (zTwo * dirBilin X f h) := by
      rw [dirBilin_eq_inner_sub_walk, zMul_sub]
      let S := sumZ X.n (fun u => zOfNat (m0 X u) * (f u * h u))
      let W := walkBilin X f h
      change zEq (S + S - W - W) (zTwo * S - zTwo * W)
      have h2S : zTwo * S = S + S := by change (zOne + zOne) * S = S + S; rw [zAdd_mul, zOne_mul]
      have h2W : zTwo * W = W + W := by change (zOne + zOne) * W = W + W; rw [zAdd_mul, zOne_mul]
      rw [h2S, h2W, zSub_eq_add_neg, zSub_eq_add_neg, zSub_eq_add_neg, zNeg_add, zAdd_assoc]
      exact zEq_refl _
    exact zEq_trans hsum hfin
  -- Each summand m1(u,v) * (f u - f v) * (h u - h v) is 0!
  have hall0 : zEq (sumZ X.n (fun u => sumZ X.n (fun v => zOfNat (m1 X u v) * ((f u - f v) * (h u - h v))))) zZero := by
    apply sumZ_zEq_zero; intro u hu
    apply sumZ_zEq_zero; intro v hv
    cases Nat.eq_zero_or_pos (m1 X u v) with
    | inl hm0 =>
      rw [hm0]; change zEq (zZero * _) zZero; rw [zZero_mul]; exact zEq_refl zZero
    | inr hmpos =>
      have hsq0 : zEq ((h u - h v) * (h u - h v)) zZero := by
        apply zEq_of_mul_pos_left (zOfNat_pos hmpos)
        rw [zMul_zero]
        exact hedge_zero u hu v hv
      have hdiff0 : zEq (h u - h v) zZero := zEq_zero_of_sq_zero hsq0
      have hm1 := zEq_mul_left_congr (zOfNat (m1 X u v) * (f u - f v)) hdiff0
      rw [zMul_zero, zMul_assoc] at hm1
      exact hm1
  have h2z : zEq (zTwo * dirBilin X f h) zZero := zEq_trans (zEq_symm h2bilin) hall0
  apply zEq_of_mul_pos_left (k := zTwo) (zOfNat_pos (Nat.zero_lt_succ 1))
  rw [zMul_zero]
  exact h2z

/-- Constructive PSD Cauchy-Schwarz inequality:
    `B(f, h)^2 <= dirForm(f) * dirForm(h)`. -/
theorem psd_dirichlet_cauchy_schwarz (X : Pure2Complex) (f h : Nat → Z) :
    zLe (dirBilin X f h * dirBilin X f h) (dirForm X f * dirForm X h) := by
  let a := dirForm X f
  let b := dirBilin X f h
  let c := dirForm X h
  have hc_nn : zLe zZero c := dirForm_nonneg X h
  cases zLt_or_ge zZero c with
  | inr hc_le0 =>
    have hc0 : zEq c zZero := zEq_antisymm hc_le0 hc_nn
    have hb0 : zEq b zZero := dirBilin_zero_of_dirForm_zero X f h hc0
    have hL0 : zEq (b * b) zZero := by
      have h1 := zEq_mul_congr hb0 hb0; rw [zZero_mul] at h1; exact h1
    have hR0 : zEq (a * c) zZero := by
      have h1 := zEq_mul_left_congr a hc0; rw [zMul_zero] at h1; exact h1
    exact zLe_of_zEq (zEq_trans hL0 (zEq_symm hR0))
  | inl hc_pos =>
    -- Evaluate 0 <= dirForm X (c * f - b * h) = c * (a * c - b * b)
    let g : Nat → Z := fun u => c * f u + (-b) * h u
    have hnn : zLe zZero (dirForm X g) := dirForm_nonneg X g
    have hexpand : zEq (dirForm X g) (c * (a * c - b * b)) := by
      unfold dirForm
      change zEq (dirBilin X (fun u => c * f u + (-b) * h u) (fun u => c * f u + (-b) * h u))
                 (c * (a * c - b * b))
      rw [dirBilin_add_left, dirBilin_add_right, dirBilin_add_right,
          dirBilin_smul_left, dirBilin_smul_left, dirBilin_smul_left, dirBilin_smul_left,
          dirBilin_smul_right, dirBilin_smul_right, dirBilin_smul_right, dirBilin_smul_right,
          dirBilin_sym X h f]
      change zEq (c * (c * a) + c * ((-b) * b) + ((-b) * (c * b) + (-b) * ((-b) * c)))
                 (c * (a * c - b * b))
      rw [zNeg_mul b b, zMul_neg c (b * b), zNeg_mul b (c * b), zNeg_mul b c, zMul_neg (-b) (b * c),
          zNeg_mul b (b * c), zNeg_neg]
      have t1 : c * (c * a) = c * (a * c) := by rw [zMul_comm c a]
      have t2 : b * (c * b) = c * (b * b) := by rw [← zMul_assoc, zMul_comm b c, zMul_assoc]
      have t3 : b * (b * c) = c * (b * b) := by rw [zMul_comm b c, t2]
      rw [t1, t2, t3, zMul_sub]
      -- LHS = (c*(a*c) + -(c*(b*b))) + (-(c*(b*b)) + c*(b*b))
      have hcancel := zAdd_neg_self_eq_zero (c * (b * b))
      rw [zAdd_comm (c * (b * b)) (-(c * (b * b)))] at hcancel
      have h1 := zEq_add_congr (zEq_refl (c * (a * c) + -(c * (b * b)))) hcancel
      rw [zAdd_zero] at h1
      exact h1
    have hprod_nn : zLe zZero (c * (a * c - b * b)) := zLe_of_zEq_right hnn hexpand
    have hdiff_nn : zLe zZero (a * c - b * b) := by
      apply zLe_of_mul_pos_left hc_pos
      rw [zMul_zero]
      exact hprod_nn
    exact zLe_of_sub_nonneg hdiff_nn

/-! ## 6. Constructive Integer Schur-Complement Surjectivity (Zero Axioms!) -/

/-- Matrix-vector product `(M * x)_i = sum_{j < m} M i j * x j`. -/
def matVec (m : Nat) (M : Nat → Nat → Z) (x : Nat → Z) (i : Nat) : Z :=
  sumZ m (fun j => M i j * x j)

theorem matVec_zEq_zero_congr {m : Nat} {M : Nat → Nat → Z} {x y : Nat → Z}
    (h : ∀ j, j < m → zEq (x j) (y j)) (i : Nat) :
    zEq (matVec m M x i) (matVec m M y i) :=
  sumZ_zEq_congr (fun j hj => zEq_mul_left_congr (M i j) (h j hj))

theorem matVec_smul (m : Nat) (M : Nat → Nat → Z) (c : Z) (x : Nat → Z) (i : Nat) :
    matVec m M (fun j => c * x j) i = c * matVec m M x i := by
  unfold matVec
  rw [← sumZ_mul_left]
  apply sumZ_congr; intro j _
  rw [← zMul_assoc, zMul_comm (M i j) c, zMul_assoc]

/-- Pure zero-axiom constructive decidability of finding a nonzero entry in `v 0, ..., v (m-1)`. -/
theorem exists_nonzero_or_all_zero (m : Nat) (v : Nat → Z) :
    (∃ p, p < m ∧ ¬ zEq (v p) zZero) ∨ (∀ i, i < m → zEq (v i) zZero) := by
  induction m with
  | zero => exact Or.inr (fun i hi => False.elim (Nat.not_lt_zero i hi))
  | succ m ih =>
    cases ih with
    | inl hex =>
      rcases hex with ⟨p, hp, hnz⟩
      exact Or.inl ⟨p, Nat.lt_succ_of_lt hp, hnz⟩
    | inr hall =>
      match decEq (v m).p (v m).n with
      | isTrue heq =>
        refine Or.inr (fun i hi => ?_)
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt => exact hall i hlt
        | inr hi_eq =>
          rw [hi_eq]
          unfold zEq zZero
          change (v m).p + 0 = 0 + (v m).n
          rw [n_zero_add]
          exact heq
      | isFalse hne =>
        refine Or.inl ⟨m, Nat.lt_succ_self m, ?_⟩
        intro hz
        unfold zEq zZero at hz
        change (v m).p + 0 = 0 + (v m).n at hz
        rw [n_zero_add] at hz
        exact hne hz

/-- Swap indices `0` and `p` in `Nat → α`. -/
def swap0 {α : Type} (p : Nat) (f : Nat → α) (i : Nat) : α :=
  if i = 0 then f p else if i = p then f 0 else f i

theorem swap0_invol {α : Type} (p : Nat) (f : Nat → α) (i : Nat) :
    swap0 p (swap0 p f) i = f i := by
  unfold swap0
  match decEq i 0 with
  | isTrue h0 =>
    rw [z_ite_pos h0]
    match decEq p 0 with
    | isTrue hp0 => rw [z_ite_pos hp0, h0, hp0]
    | isFalse hp0 => rw [z_ite_neg hp0, z_ite_pos rfl, h0]
  | isFalse h0 =>
    rw [z_ite_neg h0]
    match decEq i p with
    | isTrue hip => rw [z_ite_pos hip, z_ite_pos rfl, hip]
    | isFalse hip => rw [z_ite_neg hip, z_ite_neg h0, z_ite_neg hip]

/-- Constructive integer Schur-complement surjectivity (ZERO AXIOMS):
    If an `m × m` matrix `M` over `Z` is injective (`M x = 0 -> x = 0`),
    then for every `b`, there exist `d > 0` and `x` such that `M x = d * b`. -/
theorem int_matrix_injective_surjective (m : Nat) :
    ∀ (M : Nat → Nat → Z),
      (∀ x : Nat → Z, (∀ i, i < m → zEq (matVec m M x i) zZero) → ∀ j, j < m → zEq (x j) zZero) →
      ∀ b : Nat → Z, ∃ (d : Nat), 0 < d ∧ ∃ (x : Nat → Z),
        ∀ i, i < m → zEq (matVec m M x i) (zOfNat d * b i) := by
  induction m with
  | zero =>
    intro _ _ _
    exact ⟨1, Nat.zero_lt_one, fun _ => zZero, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ m ih =>
    intro M hinj b
    -- Find a pivot row p < m + 1 with M p 0 ≠ 0
    have hcol0 : ∃ p, p < m + 1 ∧ ¬ zEq (M p 0) zZero := by
      cases exists_nonzero_or_all_zero (m + 1) (fun i => M i 0) with
      | inl hex => exact hex
      | inr hall0 =>
        -- Contradiction: e0 = (1, 0, ..., 0) is in ker(M)!
        let e0 : Nat → Z := fun j => if j = 0 then zOne else zZero
        have hMe0 : ∀ i, i < m + 1 → zEq (matVec (m + 1) M e0 i) zZero := by
          intro i hi
          unfold matVec
          rw [sumZ_shift_succ]
          have h0 : M i 0 * e0 0 = M i 0 := by
            change M i 0 * (if 0 = 0 then zOne else zZero) = M i 0
            rw [z_ite_pos rfl, zMul_one]
          have htail : sumZ m (fun j => M i (j + 1) * e0 (j + 1)) = zZero := by
            apply sumZ_eq_zero; intro j _
            change M i (j + 1) * (if j + 1 = 0 then zOne else zZero) = zZero
            rw [z_ite_neg (fun h => Nat.noConfusion h), zMul_zero]
          rw [h0, htail, zAdd_zero]
          exact hall0 i hi
        have he0z := hinj e0 hMe0 0 (Nat.zero_lt_succ m)
        change zEq (if 0 = 0 then zOne else zZero) zZero at he0z
        rw [z_ite_pos rfl] at he0z
        unfold zEq zOne zZero at he0z
        change 1 + 0 = 0 + 0 at he0z
        cases he0z
    rcases hcol0 with ⟨p, hp_lt, hp_nz⟩
    -- Swap row 0 and row p, and orient sign so pivot c = M' 0 0 > 0
    let sgn : Z := match Nat.decLt (M p 0).n (M p 0).p with | isTrue _ => zOne | isFalse _ => -zOne
    let M1 : Nat → Nat → Z := fun i j =>
      if i = 0 then sgn * swap0 p M 0 j else swap0 p M i j
    let b1 : Nat → Z := fun i =>
      if i = 0 then sgn * swap0 p b 0 else swap0 p b i
    have hM1_pivot_pos : zLt zZero (M1 0 0) := by
      change zLt zZero (if 0 = 0 then sgn * swap0 p M 0 0 else swap0 p M 0 0)
      rw [z_ite_pos rfl]
      have hs0 : swap0 p M 0 0 = M p 0 := by unfold swap0; rw [z_ite_pos rfl]
      rw [hs0]
      unfold sgn
      cases hdec : Nat.decLt (M p 0).n (M p 0).p with
      | isTrue hlt =>
        dsimp only; rw [zOne_mul]
        unfold zLt zZero; change 0 + (M p 0).n < (M p 0).p + 0; rw [n_zero_add]; exact hlt
      | isFalse hnlt =>
        dsimp only; rw [zNeg_mul, zOne_mul]
        have hge : (M p 0).p ≤ (M p 0).n := by
          cases n_lt_or_ge (M p 0).n (M p 0).p with
          | inl hlt => exact False.elim (hnlt hlt)
          | inr hle => exact hle
        cases Nat.eq_or_lt_of_le hge with
        | inl heq =>
          exact False.elim (hp_nz (by unfold zEq zZero; change (M p 0).p + 0 = 0 + (M p 0).n; rw [n_zero_add]; exact heq))
        | inr hlt =>
          unfold zLt zZero; change 0 + (M p 0).p < (M p 0).n + 0; rw [n_zero_add]; exact hlt
    -- Represent positive pivot c = M1 0 0 as zOfNat cNat with 0 < cNat!
    have hc_nat : ∃ cNat : Nat, 0 < cNat ∧ zEq (M1 0 0) (zOfNat cNat) := by
      unfold zLt zZero at hM1_pivot_pos
      change 0 + (M1 0 0).n < (M1 0 0).p + 0 at hM1_pivot_pos
      rw [n_zero_add] at hM1_pivot_pos
      rcases n_exists_add_of_le (hM1_pivot_pos : (M1 0 0).n + 1 ≤ (M1 0 0).p) with ⟨d, hd⟩
      refine ⟨d + 1, Nat.zero_lt_succ d, ?_⟩
      unfold zEq zOfNat
      change (M1 0 0).p + 0 = (d + 1) + (M1 0 0).n
      change (M1 0 0).n + 1 + d = (M1 0 0).p at hd
      rw [← hd, n_add_assoc (M1 0 0).n 1 d, n_add_comm 1 d, n_add_comm (M1 0 0).n (d + 1)]
      rfl
    rcases hc_nat with ⟨cNat, hcNat_pos, hc_eq⟩
    let c := M1 0 0
    -- Injectivity of M1
    have hM1_inj : ∀ x : Nat → Z, (∀ i, i < m + 1 → zEq (matVec (m + 1) M1 x i) zZero) →
        ∀ j, j < m + 1 → zEq (x j) zZero := by
      intro x hMx
      apply hinj x
      intro i hi
      match decEq i p with
      | isTrue hip =>
        rw [hip]
        have h0 := hMx 0 (Nat.zero_lt_succ m)
        unfold matVec M1 at h0
        have hrow0 : sumZ (m + 1) (fun j => (if 0 = 0 then sgn * swap0 p M 0 j else swap0 p M 0 j) * x j) =
            sgn * matVec (m + 1) M x p := by
          unfold matVec
          rw [← sumZ_mul_left]
          apply sumZ_congr; intro j _
          rw [z_ite_pos rfl, zMul_assoc]
          have hs : swap0 p M 0 j = M p j := by unfold swap0; rw [z_ite_pos rfl]
          rw [hs]
        rw [hrow0] at h0
        unfold sgn at h0
        cases hdec : Nat.decLt (M p 0).n (M p 0).p with
        | isTrue _ => rw [hdec] at h0; dsimp only at h0; rw [zOne_mul] at h0; exact h0
        | isFalse _ =>
          rw [hdec] at h0; dsimp only at h0; rw [zNeg_mul, zOne_mul] at h0
          have hn := zEq_neg_congr h0
          rw [zNeg_neg] at hn
          exact hn
      | isFalse hip =>
        match decEq i 0 with
        | isTrue hi0 =>
          rw [hi0]
          have hp0 : p ≠ 0 := fun h => hip (hi0.trans h.symm)
          have hrow := hMx p hp_lt
          unfold matVec M1 at hrow
          have hrowp : sumZ (m + 1) (fun j => (if p = 0 then sgn * swap0 p M 0 j else swap0 p M p j) * x j) =
              matVec (m + 1) M x 0 := by
            unfold matVec
            apply sumZ_congr; intro j _
            rw [z_ite_neg hp0]
            have hs : swap0 p M p j = M 0 j := by
              unfold swap0; rw [z_ite_neg hp0, z_ite_pos rfl]
            rw [hs]
          rw [hrowp] at hrow
          exact hrow
        | isFalse hi0 =>
          have hrow := hMx i hi
          unfold matVec M1 at hrow
          have hrowi : sumZ (m + 1) (fun j => (if i = 0 then sgn * swap0 p M 0 j else swap0 p M i j) * x j) =
              matVec (m + 1) M x i := by
            unfold matVec
            apply sumZ_congr; intro j _
            rw [z_ite_neg hi0]
            have hs : swap0 p M i j = M i j := by
              unfold swap0; rw [z_ite_neg hi0, z_ite_neg hip]
            rw [hs]
          rw [hrowi] at hrow
          exact hrow
    -- Define integer Schur complement S (m × m)
    let S : Nat → Nat → Z := fun i j =>
      c * M1 (i + 1) (j + 1) - M1 (i + 1) 0 * M1 0 (j + 1)
    -- Prove S is injective!
    have hS_inj : ∀ y : Nat → Z, (∀ i, i < m → zEq (matVec m S y i) zZero) →
        ∀ j, j < m → zEq (y j) zZero := by
      intro y hSy
      let x : Nat → Z := fun j =>
        match j with
        | 0 => -(sumZ m (fun k => M1 0 (k + 1) * y k))
        | k + 1 => c * y k
      have hMx : ∀ i, i < m + 1 → zEq (matVec (m + 1) M1 x i) zZero := by
        intro i hi
        unfold matVec
        rw [sumZ_shift_succ]
        cases i with
        | zero =>
          change zEq (c * -(sumZ m (fun k => M1 0 (k + 1) * y k)) +
                      sumZ m (fun k => M1 0 (k + 1) * (c * y k))) zZero
          have h2 : sumZ m (fun k => M1 0 (k + 1) * (c * y k)) =
              c * sumZ m (fun k => M1 0 (k + 1) * y k) := by
            rw [← sumZ_mul_left]
            apply sumZ_congr; intro k _
            rw [← zMul_assoc, zMul_comm (M1 0 (k + 1)) c, zMul_assoc]
          rw [zMul_neg, h2, zAdd_comm]
          exact zAdd_neg_self_eq_zero _
        | succ i =>
          have hi' : i < m := Nat.lt_of_succ_lt_succ hi
          change zEq (M1 (i + 1) 0 * -(sumZ m (fun k => M1 0 (k + 1) * y k)) +
                      sumZ m (fun k => M1 (i + 1) (k + 1) * (c * y k))) zZero
          have heq : M1 (i + 1) 0 * -(sumZ m (fun k => M1 0 (k + 1) * y k)) +
                     sumZ m (fun k => M1 (i + 1) (k + 1) * (c * y k)) =
                     matVec m S y i := by
            unfold matVec S
            rw [zMul_neg, zAdd_comm, ← zSub_eq_add_neg, ← sumZ_mul_left, ← sumZ_sub]
            apply sumZ_congr; intro k _
            rw [zSub_mul, ← zMul_assoc (M1 (i + 1) (k + 1)), zMul_comm (M1 (i + 1) (k + 1)) c,
                zMul_assoc c, zMul_assoc (M1 (i + 1) 0)]
          rw [heq]
          exact hSy i hi'
      intro j hj
      have hxj := hM1_inj x hMx (j + 1) (Nat.succ_lt_succ hj)
      change zEq (c * y j) zZero at hxj
      apply zEq_of_mul_pos_left hM1_pivot_pos
      rw [zMul_zero]
      exact hxj
    -- Apply inductive hypothesis to S and btilde
    let btilde : Nat → Z := fun i => c * b1 (i + 1) - M1 (i + 1) 0 * b1 0
    rcases ih S hS_inj btilde with ⟨d1, hd1_pos, y, hy⟩
    -- Construct solution: d = cNat * d1 > 0, x_0 = d1 * b1 0 - sum M1(0,k+1) y_k, x_{k+1} = c * y_k
    let x : Nat → Z := fun j =>
      match j with
      | 0 => zOfNat d1 * b1 0 - sumZ m (fun k => M1 0 (k + 1) * y k)
      | k + 1 => c * y k
    have hM1x : ∀ i, i < m + 1 → zEq (matVec (m + 1) M1 x i) (zOfNat (cNat * d1) * b1 i) := by
      intro i hi
      unfold matVec
      rw [sumZ_shift_succ]
      cases i with
      | zero =>
        change zEq (c * (zOfNat d1 * b1 0 - sumZ m (fun k => M1 0 (k + 1) * y k)) +
                    sumZ m (fun k => M1 0 (k + 1) * (c * y k))) (zOfNat (cNat * d1) * b1 0)
        have h2 : sumZ m (fun k => M1 0 (k + 1) * (c * y k)) =
            c * sumZ m (fun k => M1 0 (k + 1) * y k) := by
          rw [← sumZ_mul_left]
          apply sumZ_congr; intro k _
          rw [← zMul_assoc, zMul_comm (M1 0 (k + 1)) c, zMul_assoc]
        rw [zMul_sub, h2, zSub_eq_add_neg, zAdd_assoc]
        have hcanc := zAdd_neg_self_eq_zero (c * sumZ m (fun k => M1 0 (k + 1) * y k))
        rw [zAdd_comm] at hcanc
        have h1 := zEq_add_congr (zEq_refl (c * (zOfNat d1 * b1 0))) hcanc
        rw [zAdd_zero] at h1
        have hcd : zEq (c * (zOfNat d1 * b1 0)) (zOfNat (cNat * d1) * b1 0) := by
          rw [← zMul_assoc, zOfNat_mul]
          exact zEq_mul_right_congr (zEq_mul_right_congr hc_eq (zOfNat d1)) (b1 0)
        exact zEq_trans h1 hcd
      | succ i =>
        have hi' : i < m := Nat.lt_of_succ_lt_succ hi
        change zEq (M1 (i + 1) 0 * (zOfNat d1 * b1 0 - sumZ m (fun k => M1 0 (k + 1) * y k)) +
                    sumZ m (fun k => M1 (i + 1) (k + 1) * (c * y k))) (zOfNat (cNat * d1) * b1 (i + 1))
        have hsplit : M1 (i + 1) 0 * (zOfNat d1 * b1 0 - sumZ m (fun k => M1 0 (k + 1) * y k)) +
                      sumZ m (fun k => M1 (i + 1) (k + 1) * (c * y k)) =
                      zOfNat d1 * (M1 (i + 1) 0 * b1 0) + matVec m S y i := by
          unfold matVec S
          rw [zMul_sub, zSub_eq_add_neg, zAdd_assoc,
              ← zMul_assoc, zMul_comm (M1 (i + 1) 0) (zOfNat d1), zMul_assoc]
          apply congrArg (zOfNat d1 * (M1 (i + 1) 0 * b1 0) + ·)
          rw [zAdd_comm, ← zSub_eq_add_neg, ← sumZ_mul_left, ← sumZ_sub]
          apply sumZ_congr; intro k _
          rw [zSub_mul, ← zMul_assoc (M1 (i + 1) (k + 1)), zMul_comm (M1 (i + 1) (k + 1)) c,
              zMul_assoc c, zMul_assoc (M1 (i + 1) 0)]
        rw [hsplit]
        have hstep := zEq_add_congr (zEq_refl (zOfNat d1 * (M1 (i + 1) 0 * b1 0))) (hy i hi')
        have hbt : zOfNat d1 * (M1 (i + 1) 0 * b1 0) + zOfNat d1 * btilde i =
            zOfNat d1 * (c * b1 (i + 1)) +
            (zOfNat d1 * (M1 (i + 1) 0 * b1 0) + -(zOfNat d1 * (M1 (i + 1) 0 * b1 0))) := by
          unfold btilde
          rw [zMul_sub, zSub_eq_add_neg, zAdd_comm (zOfNat d1 * (c * b1 (i + 1))),
              ← zAdd_assoc, zAdd_comm (zOfNat d1 * (M1 (i + 1) 0 * b1 0)) (-(zOfNat d1 * (M1 (i + 1) 0 * b1 0))),
              zAdd_comm (-(zOfNat d1 * (M1 (i + 1) 0 * b1 0)) + zOfNat d1 * (M1 (i + 1) 0 * b1 0))]
        rw [hbt] at hstep
        have hcanc := zEq_add_congr (zEq_refl (zOfNat d1 * (c * b1 (i + 1))))
          (zAdd_neg_self_eq_zero (zOfNat d1 * (M1 (i + 1) 0 * b1 0)))
        rw [zAdd_zero] at hcanc
        have hcd : zEq (zOfNat d1 * (c * b1 (i + 1))) (zOfNat (cNat * d1) * b1 (i + 1)) := by
          rw [← zMul_assoc, zMul_comm (zOfNat d1) c, zOfNat_mul]
          exact zEq_mul_right_congr (zEq_mul_right_congr hc_eq (zOfNat d1)) (b1 (i + 1))
        exact zEq_trans hstep (zEq_trans hcanc hcd)
    -- Unswap rows back to M x = (cNat * d1) * b!
    refine ⟨cNat * d1, n_mul_pos hcNat_pos hd1_pos, x, ?_⟩
    intro i hi
    match decEq i p with
    | isTrue hip =>
      rw [hip]
      have h0 := hM1x 0 (Nat.zero_lt_succ m)
      have hL0 : matVec (m + 1) M1 x 0 = sgn * matVec (m + 1) M x p := by
        unfold matVec M1; rw [← sumZ_mul_left]
        apply sumZ_congr; intro j _
        rw [z_ite_pos rfl, zMul_assoc]
        have hs : swap0 p M 0 j = M p j := by unfold swap0; rw [z_ite_pos rfl]
        rw [hs]
      have hR0 : zOfNat (cNat * d1) * b1 0 = sgn * (zOfNat (cNat * d1) * b p) := by
        unfold b1; rw [z_ite_pos rfl]
        have hs : swap0 p b 0 = b p := by unfold swap0; rw [z_ite_pos rfl]
        rw [hs, ← zMul_assoc, zMul_comm (zOfNat (cNat * d1)) sgn, zMul_assoc]
      rw [hL0, hR0] at h0
      unfold sgn at h0
      cases hdec : Nat.decLt (M p 0).n (M p 0).p with
      | isTrue _ => rw [hdec] at h0; dsimp only at h0; rw [zOne_mul, zOne_mul] at h0; exact h0
      | isFalse _ =>
        rw [hdec] at h0; dsimp only at h0; rw [zNeg_mul, zOne_mul, zNeg_mul, zOne_mul] at h0
        have hn := zEq_neg_congr h0
        rw [zNeg_neg, zNeg_neg] at hn
        exact hn
    | isFalse hip =>
      match decEq i 0 with
      | isTrue hi0 =>
        rw [hi0]
        have hp0 : p ≠ 0 := fun h => hip (hi0.trans h.symm)
        have hr := hM1x p hp_lt
        have hLp : matVec (m + 1) M1 x p = matVec (m + 1) M x 0 := by
          unfold matVec M1; apply sumZ_congr; intro j _
          rw [z_ite_neg hp0]
          have hs : swap0 p M p j = M 0 j := by unfold swap0; rw [z_ite_neg hp0, z_ite_pos rfl]
          rw [hs]
        have hRp : b1 p = b 0 := by
          unfold b1; rw [z_ite_neg hp0]
          unfold swap0; rw [z_ite_neg hp0, z_ite_pos rfl]
        rw [hLp, hRp] at hr
        exact hr
      | isFalse hi0 =>
        have hr := hM1x i hi
        have hLi : matVec (m + 1) M1 x i = matVec (m + 1) M x i := by
          unfold matVec M1; apply sumZ_congr; intro j _
          rw [z_ite_neg hi0]
          have hs : swap0 p M i j = M i j := by unfold swap0; rw [z_ite_neg hi0, z_ite_neg hip]
          rw [hs]
        have hRi : b1 i = b i := by
          unfold b1; rw [z_ite_neg hi0]
          unfold swap0; rw [z_ite_neg hi0, z_ite_neg hip]
        rw [hLi, hRi] at hr
        exact hr

/-! ## 7. Connected 1-Skeleton & Constructive Poisson Solver `L h = d * diag(m0) * f` -/

/-- The 1-skeleton of `X` is connected: any zero-Dirichlet function is constant on `{0, ..., n-1}`. -/
def OneSkeletonConnected (X : Pure2Complex) : Prop :=
  ∀ x : Nat → Z, zEq (dirForm X x) zZero → ∀ u v, u < X.n → v < X.n → zEq (x u) (x v)

/-- `f` is orthogonal to constants in `L^2(V, m0)`: `sum_u m0(u) f(u) = 0`. -/
def MeanZero (X : Pure2Complex) (f : Nat → Z) : Prop :=
  zEq (sumZ X.n (fun u => zOfNat (m0 X u) * f u)) zZero

theorem lapAction_sum_zero (X : Pure2Complex) (h : Nat → Z) :
    zEq (sumZ X.n (fun u => lapAction X h u)) zZero := by
  unfold lapAction
  rw [sumZ_sub]
  have hwalk : sumZ X.n (fun u => walkSum X h u) = sumZ X.n (fun u => zOfNat (m0 X u) * h u) := by
    unfold walkSum
    rw [sumZ_swap]
    apply sumZ_congr; intro v hv
    rw [sumZ_mul_right, ← zOfNat_sumNat]
    exact congrArg (fun k => zOfNat k * h v) (sumNat_congr (fun u hu => m1_sym X hu hv))
  rw [hwalk]
  exact zSub_self_eq_zero _

/-- Constructive Poisson solver on a connected 1-skeleton:
    For every mean-zero `f`, there exist `d > 0` and `h : Nat -> Z` with
    `lapAction X h u = d * m0(u) * f(u)` for all `u < X.n`. -/
theorem connected_laplacian_surjective (X : Pure2Complex) (hconn : OneSkeletonConnected X)
    (f : Nat → Z) (hf : MeanZero X f) :
    ∃ (d : Nat), 0 < d ∧ ∃ (h : Nat → Z),
      ∀ u, u < X.n → zEq (lapAction X h u) (zOfNat d * (zOfNat (m0 X u) * f u)) := by
  cases hn : X.n with
  | zero =>
    refine ⟨1, Nat.zero_lt_one, fun _ => zZero, ?_⟩
    intro u hu; exact False.elim (Nat.not_lt_zero u hu)
  | succ m =>
    -- Principal (m × m) minor of L on vertices {1, ..., m}
    let Lmat : Nat → Nat → Z := fun i j =>
      (if i = j then zOfNat (m0 X (i + 1)) else zZero) - zOfNat (m1 X (i + 1) (j + 1))
    -- For any y : Nat -> Z, extend by h0 0 = 0, h0 (k+1) = y k
    have hLmat_eq : ∀ y : Nat → Z, ∀ i, i < m →
        zEq (matVec m Lmat y i)
            (lapAction X (fun u => match u with | 0 => zZero | k + 1 => y k) (i + 1)) := by
      intro y i hi
      unfold matVec Lmat lapAction walkSum
      rw [hn, sumZ_shift_succ]
      change zEq (sumZ m (fun j => ((if i = j then zOfNat (m0 X (i + 1)) else zZero) -
                                    zOfNat (m1 X (i + 1) (j + 1))) * y j))
                 (zOfNat (m0 X (i + 1)) * y i -
                  (zOfNat (m1 X (i + 1) 0) * zZero +
                   sumZ m (fun j => zOfNat (m1 X (i + 1) (j + 1)) * y j)))
      rw [zMul_zero, zZero_add]
      have hsplit : sumZ m (fun j => ((if i = j then zOfNat (m0 X (i + 1)) else zZero) -
                                      zOfNat (m1 X (i + 1) (j + 1))) * y j) =
          sumZ m (fun j => if j = i then zOfNat (m0 X (i + 1)) * y i else zZero) -
          sumZ m (fun j => zOfNat (m1 X (i + 1) (j + 1)) * y j) := by
        rw [← sumZ_sub]
        apply sumZ_congr; intro j _
        rw [zSub_mul]
        apply congrArg (· - zOfNat (m1 X (i + 1) (j + 1)) * y j)
        match decEq i j with
        | isTrue hij => subst hij; rw [z_ite_pos rfl, z_ite_pos rfl]
        | isFalse hij =>
          have hji : j ≠ i := fun h => hij h.symm
          rw [z_ite_neg hij, z_ite_neg hji, zZero_mul]
      rw [hsplit, sumZ_single m i hi]
      exact zEq_refl _
    -- Prove Lmat is injective!
    have hLmat_inj : ∀ y : Nat → Z, (∀ i, i < m → zEq (matVec m Lmat y i) zZero) →
        ∀ j, j < m → zEq (y j) zZero := by
      intro y hLy
      let h0 : Nat → Z := fun u => match u with | 0 => zZero | k + 1 => y k
      have hdir0 : zEq (dirForm X h0) zZero := by
        unfold dirForm dirBilin
        rw [hn, sumZ_shift_succ]
        change zEq (zZero * lapAction X h0 0 + sumZ m (fun i => y i * lapAction X h0 (i + 1))) zZero
        rw [zZero_mul, zZero_add]
        apply sumZ_zEq_zero; intro i hi
        have hli : zEq (lapAction X h0 (i + 1)) zZero :=
          zEq_trans (zEq_symm (hLmat_eq y i hi)) (hLy i hi)
        have hm := zEq_mul_left_congr (y i) hli
        rw [zMul_zero] at hm
        exact hm
      intro j hj
      have hconst := hconn h0 hdir0 (j + 1) 0 (hn ▸ Nat.succ_lt_succ hj) (hn ▸ Nat.zero_lt_succ m)
      exact hconst
    -- Solve Lmat y = d * b where b i = m0(i+1) * f(i+1)
    let b : Nat → Z := fun i => zOfNat (m0 X (i + 1)) * f (i + 1)
    rcases int_matrix_injective_surjective m Lmat hLmat_inj b with ⟨d, hd_pos, y, hy⟩
    let h : Nat → Z := fun u => match u with | 0 => zZero | k + 1 => y k
    refine ⟨d, hd_pos, h, ?_⟩
    have hge1 : ∀ i, i < m → zEq (lapAction X h (i + 1)) (zOfNat d * (zOfNat (m0 X (i + 1)) * f (i + 1))) := by
      intro i hi
      exact zEq_trans (zEq_symm (hLmat_eq y i hi)) (hy i hi)
    -- Deduce vertex 0 automatically from sum(lapAction h) = 0 and sum(m0 * f) = 0!
    have h0_eq : zEq (lapAction X h 0) (zOfNat d * (zOfNat (m0 X 0) * f 0)) := by
      have hsumL := lapAction_sum_zero X h
      rw [hn, sumZ_shift_succ] at hsumL
      have hsumF : zEq (zOfNat d * sumZ (m + 1) (fun u => zOfNat (m0 X u) * f u)) zZero := by
        unfold MeanZero at hf
        rw [hn] at hf
        have hm := zEq_mul_left_congr (zOfNat d) hf
        rw [zMul_zero] at hm
        exact hm
      rw [sumZ_shift_succ, zMul_add] at hsumF
      have htail_eq : zEq (sumZ m (fun i => lapAction X h (i + 1)))
                          (zOfNat d * sumZ m (fun i => zOfNat (m0 X (i + 1)) * f (i + 1))) := by
        rw [← sumZ_mul_left]
        exact sumZ_zEq_congr (fun i hi => hge1 i hi)
      -- lapAction h 0 + tailL = 0 and d*(m0 0 * f 0) + tailF = 0 and tailL = tailF
      have hcomb := zEq_trans hsumL (zEq_symm hsumF)
      have hsub := zEq_sub_congr hcomb htail_eq
      -- (A + T1) - T1 = (B + T2) - T2
      have hL_simp : zEq (lapAction X h 0 + sumZ m (fun i => lapAction X h (i + 1)) -
                          sumZ m (fun i => lapAction X h (i + 1))) (lapAction X h 0) := by
        rw [zSub_eq_add_neg, zAdd_assoc]
        have hc := zEq_add_congr (zEq_refl (lapAction X h 0))
          (zAdd_neg_self_eq_zero (sumZ m (fun i => lapAction X h (i + 1))))
        rw [zAdd_zero] at hc
        exact hc
      have hR_simp : zEq (zOfNat d * (zOfNat (m0 X 0) * f 0) +
                          zOfNat d * sumZ m (fun i => zOfNat (m0 X (i + 1)) * f (i + 1)) -
                          zOfNat d * sumZ m (fun i => zOfNat (m0 X (i + 1)) * f (i + 1)))
                         (zOfNat d * (zOfNat (m0 X 0) * f 0)) := by
        rw [zSub_eq_add_neg, zAdd_assoc]
        have hc := zEq_add_congr (zEq_refl (zOfNat d * (zOfNat (m0 X 0) * f 0)))
          (zAdd_neg_self_eq_zero (zOfNat d * sumZ m (fun i => zOfNat (m0 X (i + 1)) * f (i + 1))))
        rw [zAdd_zero] at hc
        exact hc
      exact zEq_trans (zEq_symm hL_simp) (zEq_trans hsub hR_simp)
    intro u hu
    cases u with
    | zero => exact h0_eq
    | succ i =>
      exact hge1 i (Nat.lt_of_succ_lt_succ hu)

/-! ## 8. HEADLINE THEOREM 1: OPPENHEIM'S TRICKLING-DOWN THEOREM (2018) -/

/-- **OPPENHEIM'S TRICKLING-DOWN THEOREM (2018) — INTEGER QUADRATIC-FORM VERSION (ZERO AXIOMS).**
    Let `X` be a weighted pure 2-dimensional simplicial complex with connected 1-skeleton.
    Suppose every vertex link `X_v` has local spectral bound `lambda = p / q < 1/2` (`2 * p < q`).
    Then for EVERY mean-zero function `f : Nat -> Z`:
      `(q - p) * <f, P f>_0 <= p * ||f||_0^2`,
    equivalently:
      `<f, P f>_0 / ||f||_0^2 <= lambda / (1 - lambda)`. -/
theorem oppenheim_trickling_down_2018_Z (X : Pure2Complex)
    (hconn : OneSkeletonConnected X)
    (p q : Nat) (hlam : 2 * p < q) (hlink : LinkSpectralGap X p q)
    (f : Nat → Z) (hf : MeanZero X f) :
    zLe ((zOfNat q - zOfNat p) * walkForm X f) (zOfNat p * normSq X f) := by
  have hq2p_pos : zLt zZero (zOfNat q - zTwo * zOfNat p) := by
    unfold zLt zZero zTwo zOfNat
    change 0 + (0 + (2 * p + 0 * 0)) < (q + (2 * 0 + 0 * p)) + 0
    rw [n_zero_add, n_zero_add, n_mul_zero, n_zero_mul]
    exact hlam
  have hqp_nn : zLe zZero (zOfNat q - zOfNat p) := by
    unfold zLe zZero zOfNat
    change 0 + (0 + p) ≤ (q + 0) + 0
    rw [n_zero_add, n_zero_add]
    have hp_le_2p : p ≤ 2 * p := by
      rw [n_succ_mul 1 p, n_one_mul]
      exact Nat.le_add_left p p
    exact n_le_trans hp_le_2p (Nat.le_of_lt hlam)
  have hnorm_nn : zLe zZero (normSq X f) := by
    unfold normSq
    apply sumZ_nonneg; intro u _
    exact zMul_nonneg (zOfNat_nonneg _) (zSq_nonneg _)
  -- Step 1: Solve Poisson equation L h = d * diag(m0) * f
  rcases connected_laplacian_surjective X hconn f hf with ⟨d, hd_pos, h, hh⟩
  -- Step 2: Compute clearedLapNormSq X h = d^2 * Pi0 * normSq X f
  have hlap_sq : zEq (clearedLapNormSq X h) (zOfNat (d * d) * (zOfNat (Pi0 X) * normSq X f)) := by
    unfold clearedLapNormSq normSq
    rw [← sumZ_mul_left, ← sumZ_mul_left]
    apply sumZ_zEq_congr; intro v hv
    have hsq := zEq_mul_congr (hh v hv) (hh v hv)
    have hm := zEq_mul_left_congr (zOfNat (cof X v)) hsq
    have hR : zOfNat (cof X v) * ((zOfNat d * (zOfNat (m0 X v) * f v)) * (zOfNat d * (zOfNat (m0 X v) * f v))) =
        zOfNat (d * d) * (zOfNat (Pi0 X) * (zOfNat (m0 X v) * (f v * f v))) := by
      rw [zMul4_swap (zOfNat d) (zOfNat (m0 X v) * f v) (zOfNat d) (zOfNat (m0 X v) * f v),
          ← zOfNat_mul d d,
          zMul4_swap (zOfNat (m0 X v)) (f v) (zOfNat (m0 X v)) (f v),
          ← zMul_assoc (zOfNat (cof X v)), zMul_comm (zOfNat (cof X v)) (zOfNat (d * d)),
          zMul_assoc (zOfNat (d * d)), ← zMul_assoc (zOfNat (cof X v)),
          ← zMul_assoc (zOfNat (cof X v)), ← zOfNat_mul, cof_mul_m0 X hv, zMul_assoc]
    rw [hR] at hm
    exact hm
  -- Step 3: Compute dirBilin X f h = d * normSq X f
  have hbilin : zEq (dirBilin X f h) (zOfNat d * normSq X f) := by
    unfold dirBilin normSq
    rw [← sumZ_mul_left]
    apply sumZ_zEq_congr; intro u hu
    have hm := zEq_mul_left_congr (f u) (hh u hu)
    have hR : f u * (zOfNat d * (zOfNat (m0 X u) * f u)) = zOfNat d * (zOfNat (m0 X u) * (f u * f u)) := by
      rw [← zMul_assoc, zMul_comm (f u) (zOfNat d), zMul_assoc,
          ← zMul_assoc (f u), zMul_comm (f u) (zOfNat (m0 X u)), zMul_assoc]
    rw [hR] at hm
    exact hm
  -- Step 4: Oppenheim operator gap on h, cancelling Pi0 > 0
  have hop := oppenheim_operator_gap X p q hlink h
  have hop2 : zLe ((zOfNat q - zTwo * zOfNat p) * (zOfNat (Pi0 X) * dirForm X h))
                  ((zOfNat q - zOfNat p) * (zOfNat (d * d) * (zOfNat (Pi0 X) * normSq X f))) :=
    zLe_of_zEq_right hop (zEq_mul_left_congr _ hlap_sq)
  have hop3 : zLe ((zOfNat q - zTwo * zOfNat p) * dirForm X h)
                  ((zOfNat q - zOfNat p) * (zOfNat (d * d) * normSq X f)) := by
    apply zLe_of_mul_pos_left (zOfNat_pos (Pi0_pos X))
    have eL : zOfNat (Pi0 X) * ((zOfNat q - zTwo * zOfNat p) * dirForm X h) =
        (zOfNat q - zTwo * zOfNat p) * (zOfNat (Pi0 X) * dirForm X h) := by
      rw [← zMul_assoc, zMul_comm (zOfNat (Pi0 X)), zMul_assoc]
    have eR : zOfNat (Pi0 X) * ((zOfNat q - zOfNat p) * (zOfNat (d * d) * normSq X f)) =
        (zOfNat q - zOfNat p) * (zOfNat (d * d) * (zOfNat (Pi0 X) * normSq X f)) := by
      rw [← zMul_assoc, zMul_comm (zOfNat (Pi0 X)), zMul_assoc,
          ← zMul_assoc (zOfNat (Pi0 X)), zMul_comm (zOfNat (Pi0 X)) (zOfNat (d * d)), zMul_assoc]
    rw [eL, eR]
    exact hop2
  -- Step 5: Combine with PSD Cauchy-Schwarz: d^2 * ||f||^4 <= dirForm(f) * dirForm(h)
  have hcs := psd_dirichlet_cauchy_schwarz X f h
  have hcs_L : zEq (dirBilin X f h * dirBilin X f h) (zOfNat (d * d) * (normSq X f * normSq X f)) := by
    have h1 := zEq_mul_congr hbilin hbilin
    rw [zMul4_swap (zOfNat d) (normSq X f) (zOfNat d) (normSq X f), ← zOfNat_mul d d] at h1
    exact h1
  have hcs2 : zLe (zOfNat (d * d) * (normSq X f * normSq X f)) (dirForm X f * dirForm X h) :=
    zLe_of_zEq_left (zEq_symm hcs_L) hcs
  -- Multiply by (q - 2p) > 0:
  have hcs3 := zMul_le_mul_of_nonneg_left hcs2 (zLe_of_lt hq2p_pos)
  have hstep : zLe ((zOfNat q - zTwo * zOfNat p) * (zOfNat (d * d) * (normSq X f * normSq X f)))
                   (dirForm X f * ((zOfNat q - zOfNat p) * (zOfNat (d * d) * normSq X f))) := by
    have hmid : (zOfNat q - zTwo * zOfNat p) * (dirForm X f * dirForm X h) =
        dirForm X f * ((zOfNat q - zTwo * zOfNat p) * dirForm X h) := by
      rw [← zMul_assoc, zMul_comm (zOfNat q - zTwo * zOfNat p), zMul_assoc]
    rw [hmid] at hcs3
    exact zLe_trans hcs3 (zMul_le_mul_of_nonneg_left hop3 (dirForm_nonneg X f))
  -- Step 6: Deduce (q - 2p) * normSq X f <= (q - p) * dirForm X f
  have hgap : zLe ((zOfNat q - zTwo * zOfNat p) * normSq X f) ((zOfNat q - zOfNat p) * dirForm X f) := by
    cases zLt_or_ge zZero (normSq X f) with
    | inr hle0 =>
      have h0 : zEq (normSq X f) zZero := zEq_antisymm hle0 hnorm_nn
      have hL0 : zEq ((zOfNat q - zTwo * zOfNat p) * normSq X f) zZero := by
        have hm := zEq_mul_left_congr (zOfNat q - zTwo * zOfNat p) h0; rw [zMul_zero] at hm; exact hm
      exact zLe_of_zEq_left hL0 (zMul_nonneg hqp_nn (dirForm_nonneg X f))
    | inl hpos =>
      have hd2_pos : zLt zZero (zOfNat (d * d)) := zOfNat_pos (n_mul_pos hd_pos hd_pos)
      apply zLe_of_mul_pos_right (zMul_pos hd2_pos hpos)
      have eL : (zOfNat q - zTwo * zOfNat p) * normSq X f * (zOfNat (d * d) * normSq X f) =
          (zOfNat q - zTwo * zOfNat p) * (zOfNat (d * d) * (normSq X f * normSq X f)) := by
        rw [zMul_assoc, ← zMul_assoc (normSq X f), zMul_comm (normSq X f) (zOfNat (d * d)), zMul_assoc]
      have eR : (zOfNat q - zOfNat p) * dirForm X f * (zOfNat (d * d) * normSq X f) =
          dirForm X f * ((zOfNat q - zOfNat p) * (zOfNat (d * d) * normSq X f)) := by
        rw [zMul_comm (zOfNat q - zOfNat p) (dirForm X f), zMul_assoc]
      rw [eL, eR]
      exact hstep
  -- Step 7: Rearrange (q - 2p) * ||f||^2 <= (q - p) * (||f||^2 - <f, P f>)
  --         into (q - p) * <f, P f> <= p * ||f||^2!
  rw [dirForm_eq_normSq_sub_walkForm, zMul_sub] at hgap
  -- hgap : (q - 2p) * N <= (q - p) * N - (q - p) * W
  -- Add (q - p) * W to both sides, then subtract (q - 2p) * N!
  have h1 := zLe_add hgap (zLe_refl ((zOfNat q - zOfNat p) * walkForm X f))
  have hR_simp : zEq ((zOfNat q - zOfNat p) * normSq X f - (zOfNat q - zOfNat p) * walkForm X f +
                      (zOfNat q - zOfNat p) * walkForm X f)
                     ((zOfNat q - zOfNat p) * normSq X f) := by
    rw [zSub_eq_add_neg, zAdd_assoc]
    have hc := zAdd_neg_self_eq_zero ((zOfNat q - zOfNat p) * walkForm X f)
    rw [zAdd_comm] at hc
    have h2 := zEq_add_congr (zEq_refl ((zOfNat q - zOfNat p) * normSq X f)) hc
    rw [zAdd_zero] at h2
    exact h2
  have h2 := zLe_of_zEq_right h1 hR_simp
  -- (q - 2p)*N + (q - p)*W <= (q - p)*N = (q - 2p)*N + p*N
  have hsplit : zEq ((zOfNat q - zOfNat p) * normSq X f)
                    ((zOfNat q - zTwo * zOfNat p) * normSq X f + zOfNat p * normSq X f) := by
    rw [← zAdd_mul]
    apply zEq_mul_right_congr _ (normSq X f)
    have h2p : zTwo * zOfNat p = zOfNat p + zOfNat p := by
      change (zOne + zOne) * zOfNat p = zOfNat p + zOfNat p; rw [zAdd_mul, zOne_mul]
    rw [h2p, zSub_eq_add_neg, zSub_eq_add_neg, zNeg_add, zAdd_assoc, zAdd_assoc]
    apply zEq_add_congr (zEq_refl (zOfNat q))
    have hc := zAdd_neg_self_eq_zero (zOfNat p)
    rw [zAdd_comm] at hc
    have h3 := zEq_add_congr (zEq_refl (-(zOfNat p))) hc
    rw [zAdd_zero] at h3
    exact zEq_symm h3
  have h3 := zLe_of_zEq_right h2 hsplit
  exact zLe_of_add_le_add_left h3

/-! ## 9. Rational `QRat` Lift of Oppenheim's Trickling-Down Theorem (2018) -/

/-- Weighted L2 norm squared over `QRat`: `||f||_0^2 = sum_u m0(u) f(u)^2`. -/
def qNormSq (X : Pure2Complex) (f : Nat → QRat) : QRat :=
  qSum X.n (fun u => qSmulNat (m0 X u) (qSq (f u)))

/-- Walk quadratic form over `QRat`: `<f, P f>_0 = sum_{u,v} m1(u,v) f(u) f(v)`. -/
def qWalkForm (X : Pure2Complex) (f : Nat → QRat) : QRat :=
  qSum X.n (fun u => qSum X.n (fun v => qSmulNat (m1 X u v) (qMul (f u) (f v))))

/-- Mean-zero condition over `QRat`: `sum_u m0(u) f(u) = 0`. -/
def qMeanZero (X : Pure2Complex) (f : Nat → QRat) : Prop :=
  qEq (qSum X.n (fun u => qSmulNat (m0 X u) (f u))) qZero

/-- **OPPENHEIM'S TRICKLING-DOWN THEOREM (2018) OVER `QRat` (100% ZERO AXIOMS).**
    For any weighted pure 2-dimensional simplicial complex `X` with connected 1-skeleton
    and local link spectral bound `lambda = p / q < 1/2`, every rational function
    `f : Nat -> QRat` orthogonal to constants satisfies:
      `(q - p) * <f, P f>_0 <= p * ||f||_0^2`, i.e., `lambda_2(X) <= lambda / (1 - lambda)`. -/
theorem oppenheim_trickling_down_2018 (X : Pure2Complex)
    (hconn : OneSkeletonConnected X)
    (p q : Nat) (hlam : 2 * p < q) (hlink : LinkSpectralGap X p q)
    (f : Nat → QRat) (hf : qMeanZero X f) :
    qLe (qSmul (zOfNat q - zOfNat p) (qWalkForm X f))
        (qSmul (zOfNat p) (qNormSq X f)) := by
  let K := qDenProd X.n f
  have hK : 0 < K := qDenProd_pos X.n f
  have hK2 : 0 < K * K := n_mul_pos hK hK
  -- Constructively clear denominators of f u for each u < X.n
  have hclear : ∀ u, u < X.n → ∃ z : Z, qScaled K (f u) z :=
    fun u hu => qScaled_of_dvd (f u) (qDenProd_dvd X.n f u hu)
  -- Since qScaled_of_dvd is constructive (no choice!), define g directly via Nat division!
  -- Even simpler: compute exact cofactor in Z without needing Nat.div_mul_cancel!
  let g : Nat → Z := fun u => (f u).num * zOfNat (prodNatSkip X.n u (fun i => (f i).den))
  have hg : ∀ u, u < X.n → qScaled K (f u) (g u) := by
    intro u hu
    unfold qScaled g K
    have hprod_eq : prodNat X.n (fun i => (f i).den) = qDenProd X.n f := by
      have aux : ∀ m, prodNat m (fun i => (f i).den) = qDenProd m f := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => change prodNat m _ * (f m).den = qDenProd m f * (f m).den; rw [ihm]
      exact aux X.n
    rw [zMul_assoc, ← zOfNat_mul, prodNatSkip_mul X.n u hu (fun i => (f i).den), hprod_eq]
    exact zEq_refl _
  -- Verify MeanZero X g from qMeanZero X f
  have hg_mz : MeanZero X g := by
    have hsum_sc : qScaled K (qSum X.n (fun u => qSmulNat (m0 X u) (f u)))
                             (sumZ X.n (fun u => zOfNat (m0 X u) * g u)) :=
      qScaled_qSum K X.n _ _ (fun u hu => qScaled_smul (zOfNat (m0 X u)) (hg u hu))
    exact qScaled_eq_of_qEq hsum_sc (qScaled_zero K) hf
  -- Apply integer Oppenheim theorem to g
  have hZ := oppenheim_trickling_down_2018_Z X hconn p q hlam hlink g hg_mz
  -- Scale walkForm and normSq at K * K
  have hW_sc : qScaled (K * K) (qWalkForm X f) (walkForm X g) := by
    unfold qWalkForm walkForm walkBilin walkSum
    have hinner : ∀ u, u < X.n →
        qScaled (K * K) (qSum X.n (fun v => qSmulNat (m1 X u v) (qMul (f u) (f v))))
                        (g u * sumZ X.n (fun v => zOfNat (m1 X u v) * g v)) := by
      intro u hu
      have hs := qScaled_qSum (K * K) X.n
        (fun v => qSmulNat (m1 X u v) (qMul (f u) (f v)))
        (fun v => zOfNat (m1 X u v) * (g u * g v))
        (fun v hv => qScaled_smul (zOfNat (m1 X u v)) (qScaled_mul (hg u hu) (hg v hv)))
      have heq : sumZ X.n (fun v => zOfNat (m1 X u v) * (g u * g v)) =
          g u * sumZ X.n (fun v => zOfNat (m1 X u v) * g v) := by
        rw [← sumZ_mul_left]
        apply sumZ_congr; intro v _
        rw [← zMul_assoc, zMul_comm (zOfNat (m1 X u v)) (g u), zMul_assoc]
      rw [heq] at hs
      exact hs
    exact qScaled_qSum (K * K) X.n _ _ hinner
  have hN_sc : qScaled (K * K) (qNormSq X f) (normSq X g) := by
    unfold qNormSq normSq
    exact qScaled_qSum (K * K) X.n _ _
      (fun u hu => qScaled_smul (zOfNat (m0 X u)) (qScaled_sq (hg u hu)))
  exact qLe_of_qScaled hK2 (qScaled_smul _ hW_sc) (qScaled_smul _ hN_sc) hZ

end HdxLocalToGlobalCat0.LinkSpectralLinear
