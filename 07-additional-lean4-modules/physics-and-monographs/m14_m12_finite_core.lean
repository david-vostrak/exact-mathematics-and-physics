import Init
-- SPDX-License-Identifier: Apache-2.0
-- Standalone Init-only Lean 4.34.1 finite-core formalization (Monographs M14 & M12):
--   (1) M14 Finite S_3 / O_h Form Transfer Identity:
--         6 * B(v, v) = B(v - U12 v) + B(v - U23 v) + B(v - U13 v) on ran(P_0),
--       plus nonnegativity transfer from transposition-odd spaces and concrete 6D Z[S_3] witness;
--   (2) M14 Exact 3x3 Congruence Identity:
--         tr((Z * R) * C * (Z * R)^T) = tr(Z * (R * C * R^T) * Z^T)
--       for ALL 3x3 integer matrices Z, R, C, PLUS exact refutation witness of R^{-T} C R^{-1}
--       on M = C = diag(4, 1, 1), R = diag(2, 1, 1);
--   (3) M12 Finite Truncated Neumann-Series Identity & Positive-Remainder Bound:
--         (I - T) S_k(v) + T^{k+1}(v) = v,
--         2 <z0, x_m>_L - B_H(x_m, x_m) = sum_{j=0}^{2m+1} <z0, T^j z0>_L,
--         sum_{j=0}^{2m+1} <z0, T^j z0>_L <= <z0, x*>_L (exact positive remainder B_H(x* - x_m)).
--
-- Verification profile:
--   - Pure Lean 4.34.1 `Init` only (no Mathlib, no Classical.choice, no Real, no sorry, no native_decide).

namespace M14M12FiniteCore

/-! ## Part 1: Monograph M14 — Finite `S_3` Form Transfer Identity -/

/-- Abstract `Int`-valued symmetric bilinear form equipped with three `S_3` transposition
    involutions `U12, U23, U13` preserving the form. -/
structure S3Form (V : Type) where
  add : V → V → V
  neg : V → V
  U12 : V → V
  U23 : V → V
  U13 : V → V
  B : V → V → Int
  B_symm : ∀ x y, B x y = B y x
  B_add_left : ∀ x y z, B (add x y) z = B x z + B y z
  B_neg_left : ∀ x y, B (neg x) y = -(B x y)
  B_inv_12 : ∀ x y, B (U12 x) (U12 y) = B x y
  B_inv_23 : ∀ x y, B (U23 x) (U23 y) = B x y
  B_inv_13 : ∀ x y, B (U13 x) (U13 y) = B x y

namespace S3Form

def sub {V : Type} (F : S3Form V) (x y : V) : V :=
  F.add x (F.neg y)

theorem B_add_right {V : Type} (F : S3Form V) (x y z : V) :
    F.B x (F.add y z) = F.B x y + F.B x z := by
  rw [F.B_symm x (F.add y z), F.B_add_left, F.B_symm y x, F.B_symm z x]

theorem B_neg_right {V : Type} (F : S3Form V) (x y : V) :
    F.B x (F.neg y) = -(F.B x y) := by
  rw [F.B_symm x (F.neg y), F.B_neg_left, F.B_symm y x]

theorem B_sub_quad {V : Type} (F : S3Form V) (x y : V) :
    F.B (F.sub x y) (F.sub x y) = F.B x x - 2 * F.B x y + F.B y y := by
  unfold sub
  rw [F.B_add_left, F.B_neg_left, F.B_add_right, F.B_add_right, F.B_neg_right, F.B_neg_right,
      F.B_symm y x]
  omega

theorem B_sub_transposition {V : Type} (F : S3Form V) (U : V → V)
    (hinv : ∀ x y, F.B (U x) (U y) = F.B x y) (v : V) :
    F.B (F.sub v (U v)) (F.sub v (U v)) = 2 * F.B v v - 2 * F.B v (U v) := by
  rw [B_sub_quad, hinv v v]
  omega

/-- Exact `S_3` transposition-sum identity for ANY `S_3`-invariant symmetric bilinear form. -/
theorem s3_transfer_sum_identity {V : Type} (F : S3Form V) (v : V) :
    F.B (F.sub v (F.U12 v)) (F.sub v (F.U12 v))
      + F.B (F.sub v (F.U23 v)) (F.sub v (F.U23 v))
      + F.B (F.sub v (F.U13 v)) (F.sub v (F.U13 v))
    = 6 * F.B v v - 2 * (F.B v (F.U12 v) + F.B v (F.U23 v) + F.B v (F.U13 v)) := by
  rw [B_sub_transposition F F.U12 F.B_inv_12 v,
      B_sub_transposition F F.U23 F.B_inv_23 v,
      B_sub_transposition F F.U13 F.B_inv_13 v]
  omega

/-- MAIN THEOREM 1A (Finite `S_3` Form Transfer): On `ran(P_0)` (where the transposition sum
    vanishes in the form, `B(v, U12 v) + B(v, U23 v) + B(v, U13 v) = 0`),
    `6 * B(v, v) = sum_{tau transp} B(v - U_tau v, v - U_tau v)`. -/
theorem s3_transfer_on_P0 {V : Type} (F : S3Form V) (v : V)
    (hP0 : F.B v (F.U12 v) + F.B v (F.U23 v) + F.B v (F.U13 v) = 0) :
    6 * F.B v v =
      F.B (F.sub v (F.U12 v)) (F.sub v (F.U12 v))
        + F.B (F.sub v (F.U23 v)) (F.sub v (F.U23 v))
        + F.B (F.sub v (F.U13 v)) (F.sub v (F.U13 v)) := by
  have h := s3_transfer_sum_identity F v
  omega

/-- MAIN THEOREM 1B (Nonnegativity Lift): Nonnegativity of `B` on the
    three transposition-odd vectors `(I - U_tau) v` implies `0 <= B(v, v)` on `ran(P_0)`. -/
theorem s3_transfer_nonneg_on_P0 {V : Type} (F : S3Form V) (v : V)
    (hP0 : F.B v (F.U12 v) + F.B v (F.U23 v) + F.B v (F.U13 v) = 0)
    (h12 : 0 ≤ F.B (F.sub v (F.U12 v)) (F.sub v (F.U12 v)))
    (h23 : 0 ≤ F.B (F.sub v (F.U23 v)) (F.sub v (F.U23 v)))
    (h13 : 0 ≤ F.B (F.sub v (F.U13 v)) (F.sub v (F.U13 v))) :
    0 ≤ F.B v v := by
  have h := s3_transfer_on_P0 F v hP0
  omega

end S3Form

/-- Concrete 6-dimensional regular representation `Z[S_3]` indexed by
    `(id, (12), (23), (13), (123), (132))`. -/
structure VecS3 where
  c_id  : Int
  c_12  : Int
  c_23  : Int
  c_13  : Int
  c_123 : Int
  c_132 : Int

namespace VecS3

def add (x y : VecS3) : VecS3 :=
  ⟨x.c_id + y.c_id, x.c_12 + y.c_12, x.c_23 + y.c_23,
   x.c_13 + y.c_13, x.c_123 + y.c_123, x.c_132 + y.c_132⟩

def neg (x : VecS3) : VecS3 :=
  ⟨-x.c_id, -x.c_12, -x.c_23, -x.c_13, -x.c_123, -x.c_132⟩

-- Left multiplication by transpositions in S_3:
-- (12)*id=(12), (12)*(12)=id, (12)*(23)=(123), (12)*(13)=(132), (12)*(123)=(23), (12)*(132)=(13)
def U12 (x : VecS3) : VecS3 :=
  ⟨x.c_12, x.c_id, x.c_123, x.c_132, x.c_23, x.c_13⟩

-- (23)*id=(23), (23)*(12)=(132), (23)*(23)=id, (23)*(13)=(123), (23)*(123)=(13), (23)*(132)=(12)
def U23 (x : VecS3) : VecS3 :=
  ⟨x.c_23, x.c_132, x.c_id, x.c_123, x.c_13, x.c_12⟩

-- (13)*id=(13), (13)*(12)=(123), (13)*(23)=(132), (13)*(13)=id, (13)*(123)=(12), (13)*(132)=(23)
def U13 (x : VecS3) : VecS3 :=
  ⟨x.c_13, x.c_123, x.c_132, x.c_id, x.c_12, x.c_23⟩

def dot (x y : VecS3) : Int :=
  x.c_id * y.c_id + x.c_12 * y.c_12 + x.c_23 * y.c_23
    + x.c_13 * y.c_13 + x.c_123 * y.c_123 + x.c_132 * y.c_132

/-- Concrete witness: On the standard `Z[S_3]` inner product, the `P_0` projection
    conditions `c_id + c_123 + c_132 = 0` and `c_12 + c_23 + c_13 = 0` imply
    `dot v (U12 v) + dot v (U23 v) + dot v (U13 v) = 0`. -/
theorem reg_rep_P0_vanishes (v : VecS3)
    (heven : v.c_id + v.c_123 + v.c_132 = 0)
    (hodd  : v.c_12 + v.c_23 + v.c_13 = 0) :
    dot v (U12 v) + dot v (U23 v) + dot v (U13 v) = 0 := by
  unfold dot U12 U23 U13
  have h1 :
      (v.c_id * v.c_12 + v.c_12 * v.c_id + v.c_23 * v.c_123
        + v.c_13 * v.c_132 + v.c_123 * v.c_23 + v.c_132 * v.c_13)
      + (v.c_id * v.c_23 + v.c_12 * v.c_132 + v.c_23 * v.c_id
        + v.c_13 * v.c_123 + v.c_123 * v.c_13 + v.c_132 * v.c_12)
      + (v.c_id * v.c_13 + v.c_12 * v.c_123 + v.c_23 * v.c_132
        + v.c_13 * v.c_id + v.c_123 * v.c_12 + v.c_132 * v.c_23)
      = 2 * ((v.c_id + v.c_123 + v.c_132) * (v.c_12 + v.c_23 + v.c_13)) := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : v.c_12 * v.c_id = v.c_id * v.c_12 := Int.mul_comm _ _
    have c2 : v.c_23 * v.c_id = v.c_id * v.c_23 := Int.mul_comm _ _
    have c3 : v.c_13 * v.c_id = v.c_id * v.c_13 := Int.mul_comm _ _
    have c4 : v.c_12 * v.c_123 = v.c_123 * v.c_12 := Int.mul_comm _ _
    have c5 : v.c_23 * v.c_123 = v.c_123 * v.c_23 := Int.mul_comm _ _
    have c6 : v.c_13 * v.c_123 = v.c_123 * v.c_13 := Int.mul_comm _ _
    have c7 : v.c_12 * v.c_132 = v.c_132 * v.c_12 := Int.mul_comm _ _
    have c8 : v.c_23 * v.c_132 = v.c_132 * v.c_23 := Int.mul_comm _ _
    have c9 : v.c_13 * v.c_132 = v.c_132 * v.c_13 := Int.mul_comm _ _
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9]
    omega
  rw [h1, heven, hodd]
  rfl

end VecS3

/-! ## Part 2: Monograph M14 — Exact 3x3 Congruence Identity & Refutation Witness -/

/-- Exact 3x3 integer matrix (flat 9-entry structure for zero-overhead algebraic proofs). -/
structure Mat3 where
  a00 : Int
  a01 : Int
  a02 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a20 : Int
  a21 : Int
  a22 : Int

namespace Mat3

def diag (d0 d1 d2 : Int) : Mat3 :=
  ⟨d0, 0, 0,  0, d1, 0,  0, 0, d2⟩

def eye : Mat3 := diag 1 1 1

def scale (s : Int) (A : Mat3) : Mat3 :=
  ⟨s * A.a00, s * A.a01, s * A.a02,
   s * A.a10, s * A.a11, s * A.a12,
   s * A.a20, s * A.a21, s * A.a22⟩

def transpose (A : Mat3) : Mat3 :=
  ⟨A.a00, A.a10, A.a20,
   A.a01, A.a11, A.a21,
   A.a02, A.a12, A.a22⟩

def mul (A B : Mat3) : Mat3 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20,
   A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21,
   A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22,
   A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20,
   A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21,
   A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22,
   A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20,
   A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21,
   A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22⟩

def trace (A : Mat3) : Int :=
  A.a00 + A.a11 + A.a22

private theorem sum3_assoc_entry (a0 a1 a2 b00 b01 b02 b10 b11 b12 b20 b21 b22 c0 c1 c2 : Int) :
    (a0 * b00 + a1 * b10 + a2 * b20) * c0
      + (a0 * b01 + a1 * b11 + a2 * b21) * c1
      + (a0 * b02 + a1 * b12 + a2 * b22) * c2
    = a0 * (b00 * c0 + b01 * c1 + b02 * c2)
      + a1 * (b10 * c0 + b11 * c1 + b12 * c2)
      + a2 * (b20 * c0 + b21 * c1 + b22 * c2) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  omega

theorem mul_assoc (A B C : Mat3) : mul (mul A B) C = mul A (mul B C) := by
  cases A; cases B; cases C
  simp only [mul]
  congr 1 <;> exact sum3_assoc_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem dot3_comm (a0 a1 a2 b0 b1 b2 : Int) :
    a0 * b0 + a1 * b1 + a2 * b2 = b0 * a0 + b1 * a1 + b2 * a2 := by
  rw [Int.mul_comm a0 b0, Int.mul_comm a1 b1, Int.mul_comm a2 b2]

theorem transpose_mul (A B : Mat3) : transpose (mul A B) = mul (transpose B) (transpose A) := by
  cases A; cases B
  simp only [transpose, mul]
  congr 1 <;> exact dot3_comm _ _ _ _ _ _

/-- MAIN THEOREM 2A (Exact 3x3 Congruence Identity): Under `X = Z * R`, the quadratic
    potential `tr(X * C * X^T)` transforms COVARIANTLY as `tr(Z * (R * C * R^T) * Z^T)`
    for ALL 3x3 integer matrices `Z, R, C` (general non-diagonal matrices!). -/
theorem mass_congruence_identity (Z R C : Mat3) :
    let X := mul Z R
    trace (mul (mul X C) (transpose X)) =
      trace (mul (mul Z (mul (mul R C) (transpose R))) (transpose Z)) := by
  intro X
  change trace (mul (mul (mul Z R) C) (transpose (mul Z R))) =
    trace (mul (mul Z (mul (mul R C) (transpose R))) (transpose Z))
  rw [transpose_mul Z R, mul_assoc Z R C, mul_assoc Z (mul R C) (mul (transpose R) (transpose Z)),
      ← mul_assoc (mul R C) (transpose R) (transpose Z),
      ← mul_assoc Z (mul (mul R C) (transpose R)) (transpose Z)]

/-- MAIN THEOREM 2B (Contravariant Congruence Refutation Witness):
    For `M = C = diag(4, 1, 1)`, `R = diag(2, 1, 1)` (`R^T R = M`), `Rinv2 = diag(1, 2, 2)`
    (exact cleared inverse `R * Rinv2 = 2 * I`), and `Z = I`:
      - True `R C R^T = diag(16, 1, 1)` has trace `18` (scaled by `4`: `72`),
      - The contravariant `4 * (R^{-T} C R^{-1}) = Rinv2^T C Rinv2 = diag(4, 4, 4)`
        has trace `12` (representing `12 / 4 = 3 != 18`, factor-16 error on entry `(0,0)`!). -/
theorem mass_L54_refutation_witness :
    let M     := diag 4 1 1
    let C     := diag 4 1 1
    let R     := diag 2 1 1
    let Rinv2 := diag 1 2 2
    let Z     := eye
    let X     := mul Z R
    mul (transpose R) R = M
      ∧ mul R Rinv2 = scale 2 eye
      ∧ trace (mul (mul X C) (transpose X)) = 18
      ∧ trace (mul (mul Z (mul (mul (transpose Rinv2) C) Rinv2)) (transpose Z)) = 12
      ∧ 4 * trace (mul (mul X C) (transpose X))
          ≠ trace (mul (mul Z (mul (mul (transpose Rinv2) C) Rinv2)) (transpose Z)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide

end Mat3

/-! ## Part 3: Monograph M12 — Finite Truncated Neumann-Series Identity & Bound -/

/-- Abstract finite symmetric split `H = L - C` with `T = L^{-1} C`, `L`-inner product `ipL`,
    and energy form `B_H(x, y) = ipL(x, y) - ipL(T x, y)` (cleared-denominator `Int` model). -/
structure NeumannSplit (V : Type) where
  add : V → V → V
  neg : V → V
  T : V → V
  ipL : V → V → Int
  T_add : ∀ x y, T (add x y) = add (T x) (T y)
  ipL_symm : ∀ x y, ipL x y = ipL y x
  ipL_add_left : ∀ x y z, ipL (add x y) z = ipL x z + ipL y z
  ipL_neg_left : ∀ x y, ipL (neg x) y = -(ipL x y)
  T_symm : ∀ x y, ipL (T x) y = ipL x (T y)
  BH_psd : ∀ w, 0 ≤ ipL w w - ipL (T w) w

namespace NeumannSplit

def sub {V : Type} (S : NeumannSplit V) (x y : V) : V :=
  S.add x (S.neg y)

def BH {V : Type} (S : NeumannSplit V) (x y : V) : Int :=
  S.ipL x y - S.ipL (S.T x) y

/-- Exact `k`-fold iteration `T^k v`. -/
def iter {V : Type} (S : NeumannSplit V) : Nat → V → V
  | 0, v => v
  | k + 1, v => S.T (iter S k v)

/-- Finite truncated Neumann partial sum `S_m(v) = sum_{j=0}^m T^j v`. -/
def partialSum {V : Type} (S : NeumannSplit V) : Nat → V → V
  | 0, v => v
  | m + 1, v => S.add (partialSum S m v) (iter S (m + 1) v)

/-- Exact finite sum of walk inner products `W_k(z0) = sum_{j=0}^k <z0, T^j z0>_L`. -/
def walkSum {V : Type} (S : NeumannSplit V) (z0 : V) : Nat → Int
  | 0 => S.ipL z0 z0
  | k + 1 => walkSum S z0 k + S.ipL z0 (iter S (k + 1) z0)

theorem ipL_add_right {V : Type} (S : NeumannSplit V) (x y z : V) :
    S.ipL x (S.add y z) = S.ipL x y + S.ipL x z := by
  rw [S.ipL_symm x (S.add y z), S.ipL_add_left, S.ipL_symm y x, S.ipL_symm z x]

theorem ipL_neg_right {V : Type} (S : NeumannSplit V) (x y : V) :
    S.ipL x (S.neg y) = -(S.ipL x y) := by
  rw [S.ipL_symm x (S.neg y), S.ipL_neg_left, S.ipL_symm y x]

theorem iter_add {V : Type} (S : NeumannSplit V) (a b : Nat) (v : V) :
    S.iter (a + b) v = S.iter a (S.iter b v) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    change S.T (S.iter (a + b) v) = S.T (S.iter a (S.iter b v))
    rw [ih]

theorem ipL_iter_symm {V : Type} (S : NeumannSplit V) (a : Nat) (x y : V) :
    S.ipL (S.iter a x) y = S.ipL x (S.iter a y) := by
  induction a generalizing x y with
  | zero => rfl
  | succ a ih =>
    change S.ipL (S.T (S.iter a x)) y = S.ipL x (S.T (S.iter a y))
    rw [S.T_symm, ih x (S.T y)]
    have hcomm : S.iter a (S.T y) = S.T (S.iter a y) := by
      change S.iter a (S.iter 1 y) = S.iter 1 (S.iter a y)
      rw [← S.iter_add a 1 y, ← S.iter_add 1 a y, Nat.add_comm a 1]
    rw [hcomm]

/-- MAIN THEOREM 3A (Finite Truncated Neumann Telescoping Identity):
    For every `m : Nat` and every vector `y`,
      `ipL(S_m(v), y) - ipL(T (S_m(v)), y) = ipL(v, y) - ipL(T^{m+1} v, y)`. -/
theorem neumann_telescoping_ipL {V : Type} (S : NeumannSplit V) (m : Nat) (v y : V) :
    S.BH (S.partialSum m v) y = S.ipL v y - S.ipL (S.iter (m + 1) v) y := by
  unfold BH
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    change S.ipL (S.add (S.partialSum m v) (S.iter (m + 1) v)) y
             - S.ipL (S.T (S.add (S.partialSum m v) (S.iter (m + 1) v))) y
           = S.ipL v y - S.ipL (S.iter (m + 2) v) y
    rw [S.T_add, S.ipL_add_left, S.ipL_add_left]
    change (S.ipL (S.partialSum m v) y + S.ipL (S.iter (m + 1) v) y)
             - (S.ipL (S.T (S.partialSum m v)) y + S.ipL (S.iter (m + 2) v) y)
           = S.ipL v y - S.ipL (S.iter (m + 2) v) y
    omega

/-- Exact walk-sum expansion of `ipL(z0, partialSum m z0)`. -/
theorem ipL_partialSum_eq_walkSum {V : Type} (S : NeumannSplit V) (z0 : V) (m : Nat) :
    S.ipL z0 (S.partialSum m z0) = S.walkSum z0 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change S.ipL z0 (S.add (S.partialSum m z0) (S.iter (m + 1) z0))
           = S.walkSum z0 m + S.ipL z0 (S.iter (m + 1) z0)
    rw [S.ipL_add_right, ih]

/-- Shifted walk-sum identity:
    `ipL(partialSum m z0, T^{m+1} z0) = walkSum z0 (2*m + 1) - walkSum z0 m`. -/
theorem ipL_partialSum_tail_eq_walkSum {V : Type} (S : NeumannSplit V) (z0 : V) (m k : Nat) :
    S.walkSum z0 k + S.ipL (S.partialSum m z0) (S.iter (k + 1) z0)
      = S.walkSum z0 (k + m + 1) := by
  induction m with
  | zero =>
    change S.walkSum z0 k + S.ipL z0 (S.iter (k + 1) z0) = S.walkSum z0 (k + 1)
    rfl
  | succ m ih =>
    have hstep : k + (m + 1) + 1 = (k + m + 1) + 1 := by omega
    rw [hstep]
    change S.walkSum z0 k
             + S.ipL (S.add (S.partialSum m z0) (S.iter (m + 1) z0)) (S.iter (k + 1) z0)
           = S.walkSum z0 (k + m + 1) + S.ipL z0 (S.iter (k + m + 2) z0)
    rw [S.ipL_add_left, S.ipL_iter_symm (m + 1), ← S.iter_add (m + 1) (k + 1)]
    have hidx : m + 1 + (k + 1) = k + m + 2 := by omega
    rw [hidx]
    omega

/-- MAIN THEOREM 3B (Exact Variational Truncation Identity):
    For `x_m = partialSum m z0`,
      `2 * ipL(z0, x_m) - BH(x_m, x_m) = sum_{j=0}^{2*m + 1} ipL(z0, T^j z0)`. -/
theorem path_variational_eq_walkSum {V : Type} (S : NeumannSplit V) (z0 : V) (m : Nat) :
    2 * S.ipL z0 (S.partialSum m z0) - S.BH (S.partialSum m z0) (S.partialSum m z0)
      = S.walkSum z0 (2 * m + 1) := by
  rw [neumann_telescoping_ipL S m z0 (S.partialSum m z0),
      S.ipL_symm (S.iter (m + 1) z0) (S.partialSum m z0),
      S.ipL_partialSum_eq_walkSum z0 m]
  have htail := S.ipL_partialSum_tail_eq_walkSum z0 m m
  have h2m : m + m + 1 = 2 * m + 1 := by omega
  rw [h2m] at htail
  omega

theorem BH_symm {V : Type} (S : NeumannSplit V) (x y : V) :
    S.BH x y = S.BH y x := by
  unfold BH
  rw [S.ipL_symm x y, S.T_symm x y, S.ipL_symm x (S.T y)]

theorem BH_sub_quad {V : Type} (S : NeumannSplit V) (x y : V) :
    S.BH (S.sub x y) (S.sub x y) = S.BH x x - 2 * S.BH x y + S.BH y y := by
  unfold BH sub
  rw [S.T_add, S.ipL_add_left, S.ipL_neg_left, S.ipL_add_right, S.ipL_add_right,
      S.ipL_neg_right, S.ipL_neg_right, S.ipL_symm y x]
  have hTneg : S.ipL (S.T (S.neg y)) x = -(S.ipL (S.T y) x) := by
    rw [S.T_symm, S.ipL_neg_left, S.T_symm]
  have hTneg2 : S.ipL (S.T (S.neg y)) y = -(S.ipL (S.T y) y) := by
    rw [S.T_symm, S.ipL_neg_left, S.T_symm]
  rw [S.ipL_add_left, S.ipL_add_right, S.ipL_add_right,
      S.ipL_neg_right, S.ipL_neg_right, hTneg, hTneg2,
      S.T_symm y x, S.ipL_symm y (S.T x)]
  omega

/-- MAIN THEOREM 3C (Exact Positive-Remainder Lower Bound):
    If `xStar` solves `(I - T) xStar = z0` (i.e. `BH(xStar, y) = ipL(z0, y)` for all `y`),
    then for EVERY truncation order `m : Nat`:
      `walkSum z0 (2*m + 1) <= ipL(z0, xStar)`
    with exact nonnegative remainder `BH(xStar - x_m, xStar - x_m) >= 0`. -/
theorem path_neumann_lower_bound {V : Type} (S : NeumannSplit V) (z0 xStar : V)
    (hsol : ∀ y, S.BH xStar y = S.ipL z0 y) (m : Nat) :
    S.walkSum z0 (2 * m + 1) ≤ S.ipL z0 xStar := by
  have hrem : 0 ≤ S.BH (S.sub xStar (S.partialSum m z0)) (S.sub xStar (S.partialSum m z0)) :=
    S.BH_psd _
  rw [BH_sub_quad, hsol xStar, hsol (S.partialSum m z0)] at hrem
  have hvar := path_variational_eq_walkSum S z0 m
  omega

/-- MAIN THEOREM 3D (Monotonicity under nonnegativity of walk terms):
    If `0 <= ipL(z0, T^j z0)` for all `j`, then `walkSum z0` is nondecreasing in `m`. -/
theorem walkSum_step_le {V : Type} (S : NeumannSplit V) (z0 : V) (m : Nat)
    (hnonneg : ∀ j, 0 ≤ S.ipL z0 (S.iter j z0)) :
    S.walkSum z0 (2 * m + 1) ≤ S.walkSum z0 (2 * (m + 1) + 1) := by
  have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
  rw [h1]
  change S.walkSum z0 (2 * m + 1)
         ≤ S.walkSum z0 (2 * m + 1)
           + S.ipL z0 (S.iter ((2 * m + 1) + 1) z0)
           + S.ipL z0 (S.iter ((2 * m + 1) + 2) z0)
  have ha := hnonneg ((2 * m + 1) + 1)
  have hb := hnonneg ((2 * m + 1) + 2)
  omega

end NeumannSplit

#print axioms S3Form.B_add_right
#print axioms S3Form.B_neg_right
#print axioms S3Form.B_sub_quad
#print axioms S3Form.B_sub_transposition
#print axioms S3Form.s3_transfer_sum_identity
#print axioms S3Form.s3_transfer_on_P0
#print axioms S3Form.s3_transfer_nonneg_on_P0
#print axioms VecS3.reg_rep_P0_vanishes
#print axioms Mat3.mul_assoc
#print axioms Mat3.transpose_mul
#print axioms Mat3.mass_congruence_identity
#print axioms Mat3.mass_L54_refutation_witness
#print axioms NeumannSplit.ipL_add_right
#print axioms NeumannSplit.ipL_neg_right
#print axioms NeumannSplit.iter_add
#print axioms NeumannSplit.ipL_iter_symm
#print axioms NeumannSplit.neumann_telescoping_ipL
#print axioms NeumannSplit.ipL_partialSum_eq_walkSum
#print axioms NeumannSplit.ipL_partialSum_tail_eq_walkSum
#print axioms NeumannSplit.path_variational_eq_walkSum
#print axioms NeumannSplit.BH_symm
#print axioms NeumannSplit.BH_sub_quad
#print axioms NeumannSplit.path_neumann_lower_bound
#print axioms NeumannSplit.walkSum_step_le

end M14M12FiniteCore
