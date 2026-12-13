import Init
-- SPDX-License-Identifier: Apache-2.0
-- Standalone Init-Only Lean 4.34.1 Certificate for Paper 06:
--   PART 1 — Paper 06.04 Lower Sign Guard & Unguarded-Square Refutation
--   PART 2 — Paper 06.04 Multi-Channel Positive Product Transfer & Signed Interior-Zero Refutation
--   PART 3 — Paper 06.08 Exact `-36` Brill Laplacian Formal 2nd-Order Jet Derivation & `-30` Erratum Witness
--
-- Verification profile:
--   - Pure Lean 4.34.1 `Init` only (no Mathlib, no Classical.choice, no Real, no sorry, no native_decide).

namespace Paper06TransferAndBrillCore

/-! ## Part 0: Choice-Free Integer Square & Constant-Fold Primitives -/

private theorem fold2 (c1 c2 c3 m : Int) {lhs : Int}
    (hc : c1 * c2 = c3) (hac : lhs = (c1 * c2) * m) :
    lhs = c3 * m := by
  rw [hac, hc]

/-- Choice-free square nonnegativity via `Int.le_total` (ZERO tactic `if` / ZERO `open Classical`). -/
theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul

/-- Choice-free strict positivity of squares of nonzero integers. -/
theorem sq_pos_of_ne_zero (a : Int) (ha : a ≠ 0) : 0 < a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_pos (by omega) (by omega)
  | inr h =>
    have hneg : 0 < -a := by omega
    have hmul : 0 < (-a) * (-a) := Int.mul_pos hneg hneg
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul


/-! ## Part 1: Paper 06.04 Lower Sign Guard & Unguarded-Square Refutation -/

/-- Cleared-denominator double-pole rational-cone numerator identity:
    `W * b * (b + v) + D * v = W * (b * b) + (W * b + D) * v`.
    Combining `W*b/(b+v) + D*v/(b+v)^2` over `(b+v)^2` yields numerator `W*b^2 + (W*b + D)*v`. -/
theorem double_pole_num_eq (W b D v : Int) :
    W * b * (b + v) + D * v = W * (b * b) + (W * b + D) * v := by
  simp only [Int.mul_add, Int.add_mul]
  have h1 : W * b * b = W * (b * b) := Int.mul_assoc W b b
  rw [h1]
  exact Int.add_assoc (W * (b * b)) (W * b * v) (D * v)

/-- Sufficient cone-positivity guard:
    Whenever `W >= 0` and `W * b + D >= 0`, the double-pole numerator is nonnegative for ALL `v >= 0`. -/
theorem double_pole_num_nonneg {W b D v : Int}
    (hW : 0 ≤ W) (hWbd : 0 ≤ W * b + D) (hv : 0 ≤ v) :
    0 ≤ W * b * (b + v) + D * v := by
  rw [double_pole_num_eq W b D v]
  have t1 : 0 ≤ W * (b * b) := Int.mul_nonneg hW (sq_nonneg b)
  have t2 : 0 ≤ (W * b + D) * v := Int.mul_nonneg hWbd hv
  omega

/-- Specialization to squared pole `b = a * a`:
    `W >= 0` and `W * (a * a) + D >= 0` guarantee nonnegativity for every `v >= 0`. -/
theorem double_pole_sq_nonneg {W a D v : Int}
    (hW : 0 ≤ W) (hWaD : 0 ≤ W * (a * a) + D) (hv : 0 ≤ v) :
    0 ≤ W * (a * a) * (a * a + v) + D * v :=
  double_pole_num_nonneg hW hWaD hv

/-- Exact cleared-denominator refutation of unguarded squaring:
    For unit mass at `x = 1` (`c_0 = c_1 = c_2 = 1`) and guess `a = 1/4` (`b = 1/16`),
    solving the moment equations gives `W = -224` and `D = 15`:
      (1) Moment `c_1 = 1` cleared by `16`: `(-224)*1 + 15*16 = 16`;
      (2) Moment `c_2 = 1` cleared by `256`: `(-224)*1 + 2*15*16 = 256`;
      (3) Lower sign guard FAILS: `W = -224 < 0`;
      (4) Unguarded square value `3/2 * (W^2/128 + 2*W*D*(3/32) + D^2*(5/4))` cleared by `256`
          equals `16608 = 32 * 519` (i.e. `519/8`), strictly exceeding the true value `3/4 = 6/8` (`519 > 6`)! -/
theorem unguarded_square_refutation_a_1_4 :
    ((-224 : Int) * 1 + 15 * 16 = 16)
      ∧ ((-224 : Int) * 1 + 2 * 15 * 16 = 256)
      ∧ ((-224 : Int) < 0)
      ∧ (3 * (((-224 : Int) * (-224)) * 1 + 2 * (-224) * 15 * 12 + (15 * 15) * 160) = 32 * 519)
      ∧ ((519 : Int) > 6) := by
  decide


/-! ## Part 2: Paper 06.04 Multi-Channel Positive Product Transfer & Signed Refutation -/

/-- Exact 2-channel telescoping identity over `Int`. -/
theorem prod2_sub (A1 A2 B1 B2 : Int) :
    A1 * A2 - B1 * B2 = (A1 - B1) * A2 + B1 * (A2 - B2) := by
  simp only [Int.sub_mul, Int.mul_sub]
  omega

/-- 2-channel monotone product inequality. -/
theorem prod2_mono_le {A1 A2 B1 B2 : Int}
    (hB1 : 0 ≤ B1) (h1 : B1 ≤ A1) (hA2 : 0 ≤ A2) (h2 : B2 ≤ A2) :
    B1 * B2 ≤ A1 * A2 := by
  have hsub := prod2_sub A1 A2 B1 B2
  have t1 : 0 ≤ (A1 - B1) * A2 := Int.mul_nonneg (by omega) hA2
  have t2 : 0 ≤ B1 * (A2 - B2) := Int.mul_nonneg hB1 (by omega)
  omega

/-- Two-sided 2-channel positive product enclosure: `B1*B2 <= A1*A2 <= C1*C2`. -/
theorem prod2_enclosure {A1 A2 B1 B2 C1 C2 : Int}
    (hB1 : 0 ≤ B1) (hB1A1 : B1 ≤ A1) (hA1C1 : A1 ≤ C1)
    (hB2 : 0 ≤ B2) (hB2A2 : B2 ≤ A2) (hA2C2 : A2 ≤ C2) :
    B1 * B2 ≤ A1 * A2 ∧ A1 * A2 ≤ C1 * C2 :=
  ⟨prod2_mono_le hB1 hB1A1 (by omega) hB2A2,
   prod2_mono_le (by omega) hA1C1 (by omega) hA2C2⟩

/-- Exact 3-channel telescoping identity over `Int`. -/
theorem prod3_sub (A1 A2 A3 B1 B2 B3 : Int) :
    A1 * A2 * A3 - B1 * B2 * B3
      = (A1 - B1) * (A2 * A3) + B1 * ((A2 - B2) * A3) + (B1 * B2) * (A3 - B3) := by
  simp only [Int.sub_mul, Int.mul_sub]
  have h1 : A1 * (A2 * A3) = A1 * A2 * A3 := (Int.mul_assoc A1 A2 A3).symm
  have h3 : B1 * (B2 * A3) = B1 * B2 * A3 := (Int.mul_assoc B1 B2 A3).symm
  rw [h1, h3]
  omega

/-- 3-channel monotone product inequality. -/
theorem prod3_mono_le {A1 A2 A3 B1 B2 B3 : Int}
    (hB1 : 0 ≤ B1) (h1 : B1 ≤ A1)
    (hB2 : 0 ≤ B2) (h2 : B2 ≤ A2)
    (hA3 : 0 ≤ A3) (h3 : B3 ≤ A3) :
    B1 * B2 * B3 ≤ A1 * A2 * A3 := by
  have hsub := prod3_sub A1 A2 A3 B1 B2 B3
  have hA2 : 0 ≤ A2 := by omega
  have t1 : 0 ≤ (A1 - B1) * (A2 * A3) := Int.mul_nonneg (by omega) (Int.mul_nonneg hA2 hA3)
  have t2 : 0 ≤ B1 * ((A2 - B2) * A3) := Int.mul_nonneg hB1 (Int.mul_nonneg (by omega) hA3)
  have t3 : 0 ≤ (B1 * B2) * (A3 - B3) := Int.mul_nonneg (Int.mul_nonneg hB1 hB2) (by omega)
  omega

/-- Two-sided 3-channel positive product enclosure: `B1*B2*B3 <= A1*A2*A3 <= C1*C2*C3`. -/
theorem prod3_enclosure {A1 A2 A3 B1 B2 B3 C1 C2 C3 : Int}
    (hB1 : 0 ≤ B1) (hB1A1 : B1 ≤ A1) (hA1C1 : A1 ≤ C1)
    (hB2 : 0 ≤ B2) (hB2A2 : B2 ≤ A2) (hA2C2 : A2 ≤ C2)
    (hB3 : 0 ≤ B3) (hB3A3 : B3 ≤ A3) (hA3C3 : A3 ≤ C3) :
    B1 * B2 * B3 ≤ A1 * A2 * A3 ∧ A1 * A2 * A3 ≤ C1 * C2 * C3 :=
  ⟨prod3_mono_le hB1 hB1A1 hB2 hB2A2 (by omega) hB3A3,
   prod3_mono_le (by omega) hA1C1 (by omega) hA2C2 (by omega) hA3C3⟩

/-- Finite nonnegative linear functional `L(f) = sum_i w_i * f_i` over `Int` lists. -/
def posLinSum : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | w :: ws, f :: fs => w * f + posLinSum ws fs

/-- Pointwise list product for 2 channels. -/
def zipMul2 : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x * y) :: zipMul2 xs ys

/-- Pointwise list product for 3 channels. -/
def zipMul3 : List Int → List Int → List Int → List Int
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | x :: xs, y :: ys, z :: zs => (x * y * z) :: zipMul3 xs ys zs

/-- Inductive predicate: every weight in `ws` is nonnegative. -/
inductive AllNonneg : List Int → Prop where
  | nil : AllNonneg []
  | cons {w : Int} {ws : List Int} : 0 ≤ w → AllNonneg ws → AllNonneg (w :: ws)

/-- Inductive predicate: pointwise inequality `f_i <= g_i` on equal-length lists. -/
inductive PointwiseLe : List Int → List Int → Prop where
  | nil : PointwiseLe [] []
  | cons {x y : Int} {xs ys : List Int} : x ≤ y → PointwiseLe xs ys → PointwiseLe (x :: xs) (y :: ys)

/-- Inductive predicate: pointwise two-sided nonnegative channel bracket `0 <= B_i <= A_i <= C_i`. -/
inductive ChannelBracket : List Int → List Int → List Int → Prop where
  | nil : ChannelBracket [] [] []
  | cons {b a c : Int} {bs as cs : List Int} :
      0 ≤ b → b ≤ a → a ≤ c → ChannelBracket bs as cs →
      ChannelBracket (b :: bs) (a :: as) (c :: cs)

/-- Monotonicity of any finite nonnegative linear functional `posLinSum`. -/
theorem posLinSum_mono {ws fs gs : List Int}
    (hw : AllNonneg ws) (hfg : PointwiseLe fs gs) :
    posLinSum ws fs ≤ posLinSum ws gs := by
  induction hw generalizing fs gs with
  | nil =>
    cases hfg <;> simp [posLinSum]
  | cons h0 hws ih =>
    cases hfg with
    | nil => simp [posLinSum]
    | cons hxy hrest =>
      simp only [posLinSum]
      have hterm := Int.mul_le_mul_of_nonneg_left hxy h0
      have htail := ih hrest
      omega

private theorem pointwise_prod2_bounds {B1 A1 C1 B2 A2 C2 : List Int}
    (h1 : ChannelBracket B1 A1 C1) (h2 : ChannelBracket B2 A2 C2) :
    PointwiseLe (zipMul2 B1 B2) (zipMul2 A1 A2)
      ∧ PointwiseLe (zipMul2 A1 A2) (zipMul2 C1 C2) := by
  induction h1 generalizing B2 A2 C2 with
  | nil =>
    cases h2 <;> exact ⟨PointwiseLe.nil, PointwiseLe.nil⟩
  | cons hb1 hba1 hac1 hrest1 ih =>
    cases h2 with
    | nil => exact ⟨PointwiseLe.nil, PointwiseLe.nil⟩
    | cons hb2 hba2 hac2 hrest2 =>
      have hstep := prod2_enclosure hb1 hba1 hac1 hb2 hba2 hac2
      have htail := ih hrest2
      exact ⟨PointwiseLe.cons hstep.1 htail.1, PointwiseLe.cons hstep.2 htail.2⟩

private theorem pointwise_prod3_bounds {B1 A1 C1 B2 A2 C2 B3 A3 C3 : List Int}
    (h1 : ChannelBracket B1 A1 C1) (h2 : ChannelBracket B2 A2 C2) (h3 : ChannelBracket B3 A3 C3) :
    PointwiseLe (zipMul3 B1 B2 B3) (zipMul3 A1 A2 A3)
      ∧ PointwiseLe (zipMul3 A1 A2 A3) (zipMul3 C1 C2 C3) := by
  induction h1 generalizing B2 A2 C2 B3 A3 C3 with
  | nil =>
    cases h2 <;> cases h3 <;> exact ⟨PointwiseLe.nil, PointwiseLe.nil⟩
  | cons hb1 hba1 hac1 hrest1 ih =>
    cases h2 with
    | nil => exact ⟨PointwiseLe.nil, PointwiseLe.nil⟩
    | cons hb2 hba2 hac2 hrest2 =>
      cases h3 with
      | nil => exact ⟨PointwiseLe.nil, PointwiseLe.nil⟩
      | cons hb3 hba3 hac3 hrest3 =>
        have hstep := prod3_enclosure hb1 hba1 hac1 hb2 hba2 hac2 hb3 hba3 hac3
        have htail := ih hrest2 hrest3
        exact ⟨PointwiseLe.cons hstep.1 htail.1, PointwiseLe.cons hstep.2 htail.2⟩

/-- MAIN THEOREM 2A (2-Channel Positive Product Transfer under Nonnegative Functional `L`):
    `L(B1 * B2) <= L(A1 * A2) <= L(C1 * C2)` for arbitrary distinct/repeated channels. -/
theorem posLinSum_prod2_transfer {ws B1 A1 C1 B2 A2 C2 : List Int}
    (hw : AllNonneg ws) (h1 : ChannelBracket B1 A1 C1) (h2 : ChannelBracket B2 A2 C2) :
    posLinSum ws (zipMul2 B1 B2) ≤ posLinSum ws (zipMul2 A1 A2)
      ∧ posLinSum ws (zipMul2 A1 A2) ≤ posLinSum ws (zipMul2 C1 C2) := by
  have hp := pointwise_prod2_bounds h1 h2
  exact ⟨posLinSum_mono hw hp.1, posLinSum_mono hw hp.2⟩

/-- MAIN THEOREM 2B (3-Channel Positive Product Transfer under Nonnegative Functional `L`):
    `L(B1 * B2 * B3) <= L(A1 * A2 * A3) <= L(C1 * C2 * C3)` (Axilrod-Teller / 3-body transfer). -/
theorem posLinSum_prod3_transfer {ws B1 A1 C1 B2 A2 C2 B3 A3 C3 : List Int}
    (hw : AllNonneg ws)
    (h1 : ChannelBracket B1 A1 C1) (h2 : ChannelBracket B2 A2 C2) (h3 : ChannelBracket B3 A3 C3) :
    posLinSum ws (zipMul3 B1 B2 B3) ≤ posLinSum ws (zipMul3 A1 A2 A3)
      ∧ posLinSum ws (zipMul3 A1 A2 A3) ≤ posLinSum ws (zipMul3 C1 C2 C3) := by
  have hp := pointwise_prod3_bounds h1 h2 h3
  exact ⟨posLinSum_mono hw hp.1, posLinSum_mono hw hp.2⟩

/-- Exact reversal under a negative angular/multipole scalar factor `c <= 0`:
    `B <= A <= C` implies `c * C <= c * A <= c * B`. -/
theorem neg_scalar_reversal {c B A C : Int} (hc : c ≤ 0) (hBA : B ≤ A) (hAC : A ≤ C) :
    c * C ≤ c * A ∧ c * A ≤ c * B := by
  have hnc : 0 ≤ -c := Int.neg_nonneg_of_nonpos hc
  have h1 : (-c) * A ≤ (-c) * C := Int.mul_le_mul_of_nonneg_left hAC hnc
  have h2 : (-c) * B ≤ (-c) * A := Int.mul_le_mul_of_nonneg_left hBA hnc
  rw [Int.neg_mul, Int.neg_mul] at h1 h2
  exact ⟨Int.le_of_neg_le_neg h1, Int.le_of_neg_le_neg h2⟩

/-- Exact cleared-denominator unlike-pair witness (`[247/36, 567/80]`)
    and 3-body witness (`1/48 - 4/15 + 27/80 = 11/120`, `3*36*11/120 = 99/10`):
      (1) Unlike-pair lower signs: `W = 44/81 > 0`, `W*(9/4) + 23/18 = 5/2 > 0`, `W*(81/16) + 2*(23/18)*(9/4) = 17/2`;
      (2) Unlike-pair lower value `(3/2)*((44/81)*(9/2) + (23/18)*(5/3)) = 247/36`;
      (3) Unlike-pair true/upper value `(3/4)*(9/4 + 36/5) = 567/80`, with `247/36 < 567/80` (`19760 < 20412`);
      (4) 3-body partial fraction `1/48 - 4/15 + 27/80 = 11/120` (cleared LCM 240: `5 - 64 + 81 = 22`)
          and `3 * 36 * (11/120) = 99/10` (`11880 = 11880`). -/
theorem transfer_unlike_pair_and_three_body_witness :
    ((44 : Int) > 0)
      ∧ ((44 : Int) * 9 * 2 + 23 * 4 * 9 = 5 * 81 * 4)
      ∧ ((44 : Int) + 4 * 23 = 17 * 8)
      ∧ (3 * (44 * 27 + 23 * 45) = 247 * 27)
      ∧ (3 * (9 * 5 + 36 * 4) = 567)
      ∧ ((247 : Int) * 80 < 567 * 36)
      ∧ ((5 : Int) - 64 + 81 = 11 * 2)
      ∧ ((3 : Int) * 36 * 11 * 10 = 99 * 120) := by
  decide

/-- Exact signed interior-zero refutation (`B = D/2, A = D, C = 3D/2`, cleared by 2: `B = d, A = 2d, C = 3d`):
    For EVERY nonzero `d : Int`, both endpoint squared deviations `(B - A)^2 = d^2 > 0`
    and `(C - A)^2 = d^2 > 0` are strictly positive while the true value `(A - A)^2 = 0` vanishes! -/
theorem signed_interior_zero_refutation (d : Int) (hd : d ≠ 0) :
    0 < (d - 2 * d) * (d - 2 * d)
      ∧ 0 < (3 * d - 2 * d) * (3 * d - 2 * d)
      ∧ (2 * d - 2 * d) * (2 * d - 2 * d) = 0 := by
  have hd2 : 0 < d * d := sq_pos_of_ne_zero d hd
  have h1 : (d - 2 * d) * (d - 2 * d) = d * d := by
    have heq : d - 2 * d = -d := by omega
    rw [heq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have h2 : (3 * d - 2 * d) * (3 * d - 2 * d) = d * d := by
    have heq : 3 * d - 2 * d = d := by omega
    rw [heq]
  have h3 : (2 * d - 2 * d) * (2 * d - 2 * d) = 0 := by
    have heq : 2 * d - 2 * d = 0 := by omega
    rw [heq]
    rfl
  exact ⟨by rw [h1]; exact hd2, by rw [h2]; exact hd2, h3⟩


/-! ## Part 3: Paper 06.08 Exact `-36` Brill Laplacian Formal 2nd-Order Jet & `-30` Erratum Witness -/

/-- Exact denominator base `s(r, z) = 1 + r^2 + z^2 >= 1`. -/
def brillS (r z : Int) : Int :=
  1 + r * r + z * z

/-- Exact first radial derivative numerator `q_rho = (2 r s - 6 r^3) / s^4`. -/
def brillQrNum (r z : Int) : Int :=
  2 * r * brillS r z - 6 * r * (r * r)

/-- Exact second radial derivative numerator `q_{rho,rho} = (2 s^2 - 30 r^2 s + 48 r^4) / s^5`. -/
def brillQrrNum (r z : Int) : Int :=
  2 * (brillS r z * brillS r z) - 30 * (r * r) * brillS r z + 48 * (r * r) * (r * r)

/-- Exact first axial derivative numerator `q_z = (-6 r^2 z) / s^4`. -/
def brillQzNum (r z : Int) : Int :=
  -6 * (r * r) * z

/-- Exact second axial derivative numerator `q_{z,z} = (-6 r^2 s + 48 r^2 z^2) / s^5`. -/
def brillQzzNum (r z : Int) : Int :=
  -6 * (r * r) * brillS r z + 48 * (r * r) * (z * z)

/-- Exact 2D Brill Laplacian numerator `Delta_{rho,z} q = (2 s^2 - 36 r^2 s + 48 r^2 (r^2 + z^2)) / s^5`. -/
def brillLapExactNum (r z : Int) : Int :=
  2 * (brillS r z * brillS r z) - 36 * (r * r) * brillS r z + 48 * (r * r) * (r * r + z * z)

/-- Legacy erroneous `-30` numerator from original release `verify_phys08` L133. -/
def brillLapLegacyNum (r z : Int) : Int :=
  2 * (brillS r z * brillS r z) - 30 * (r * r) * brillS r z + 48 * (r * r) * (r * r + z * z)

/-- Positivity of denominator base `brillS r z >= 1`. -/
theorem brillS_pos (r z : Int) : 0 < brillS r z := by
  unfold brillS
  have hr := sq_nonneg r
  have hz := sq_nonneg z
  omega

/-- Formal 2nd-order polynomial jet check (radial `h^0`, `h^1`, `h^2` coefficients of
    `(2 r^2 s^2 + 2 q_r s h + q_{rr} h^2) * (s + 2 r h + h^2)^3 == 2 s^5 (r + h)^2 mod h^3`):
    proves choice-free & real-free over `Int` that `brillQrNum` and `brillQrrNum` are the
    EXACT unique 1st and 2nd formal radial derivatives of `q(r, z) = r^2 / s^3`! -/
theorem brill_jet_rho_c0 (r z : Int) :
    let s := brillS r z
    (2 * (r * r) * (s * s)) * (s * s * s) = 2 * (s * s * s * s * s) * (r * r) := by
  intro s
  ac_rfl

theorem brill_jet_rho_c1 (r z : Int) :
    let s := brillS r z
    (2 * (r * r) * (s * s)) * (6 * r * (s * s))
      + (2 * brillQrNum r z * s) * (s * s * s)
    = 2 * (s * s * s * s * s) * (2 * r) := by
  intro s
  unfold brillQrNum
  change (2 * (r * r) * (s * s)) * (6 * r * (s * s))
         + (2 * (2 * r * s - 6 * r * (r * r)) * s) * (s * s * s)
       = 2 * (s * s * s * s * s) * (2 * r)
  simp only [Int.mul_sub, Int.sub_mul]
  have h1 : 2 * (r * r) * (s * s) * (6 * r * (s * s)) = 12 * (r * r * r * s * s * s * s) :=
    fold2 2 6 12 (r * r * r * s * s * s * s) (by decide) (by ac_rfl)
  have h2 : 2 * (2 * r * s) * s * (s * s * s) = 4 * (r * s * s * s * s * s) :=
    fold2 2 2 4 (r * s * s * s * s * s) (by decide) (by ac_rfl)
  have h3 : 2 * (6 * r * (r * r)) * s * (s * s * s) = 12 * (r * r * r * s * s * s * s) :=
    fold2 2 6 12 (r * r * r * s * s * s * s) (by decide) (by ac_rfl)
  have h4 : 2 * (s * s * s * s * s) * (2 * r) = 4 * (r * s * s * s * s * s) :=
    fold2 2 2 4 (r * s * s * s * s * s) (by decide) (by ac_rfl)
  rw [h1, h2, h3, h4]
  omega

theorem brill_jet_rho_c2 (r z : Int) :
    let s := brillS r z
    (2 * (r * r) * (s * s)) * (3 * (s * s) + 12 * (r * r) * s)
      + (2 * brillQrNum r z * s) * (6 * r * (s * s))
      + brillQrrNum r z * (s * s * s)
    = 2 * (s * s * s * s * s) := by
  intro s
  unfold brillQrNum brillQrrNum
  change (2 * (r * r) * (s * s)) * (3 * (s * s) + 12 * (r * r) * s)
         + (2 * (2 * r * s - 6 * r * (r * r)) * s) * (6 * r * (s * s))
         + (2 * (s * s) - 30 * (r * r) * s + 48 * (r * r) * (r * r)) * (s * s * s)
       = 2 * (s * s * s * s * s)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have h1 : 2 * (r * r) * (s * s) * (3 * (s * s)) = 6 * (r * r * s * s * s * s) :=
    fold2 2 3 6 (r * r * s * s * s * s) (by decide) (by ac_rfl)
  have h2 : 2 * (r * r) * (s * s) * (12 * (r * r) * s) = 24 * (r * r * r * r * s * s * s) :=
    fold2 2 12 24 (r * r * r * r * s * s * s) (by decide) (by ac_rfl)
  have h3 : 2 * (2 * r * s) * s * (6 * r * (s * s)) = 24 * (r * r * s * s * s * s) :=
    fold2 4 6 24 (r * r * s * s * s * s) (by decide) (by
      have t : 2 * (2 * r * s) * s * (6 * r * (s * s)) = (2 * 2) * (6 * (r * r * s * s * s * s)) := by ac_rfl
      have t2 : (2 : Int) * 2 = 4 := by decide
      rw [t, t2]; ac_rfl)
  have h4 : 2 * (6 * r * (r * r)) * s * (6 * r * (s * s)) = 72 * (r * r * r * r * s * s * s) :=
    fold2 12 6 72 (r * r * r * r * s * s * s) (by decide) (by
      have t : 2 * (6 * r * (r * r)) * s * (6 * r * (s * s)) = (2 * 6) * (6 * (r * r * r * r * s * s * s)) := by ac_rfl
      have t2 : (2 : Int) * 6 = 12 := by decide
      rw [t, t2]; ac_rfl)
  have h5 : 2 * (s * s) * (s * s * s) = 2 * (s * s * s * s * s) := by ac_rfl
  have h6 : 30 * (r * r) * s * (s * s * s) = 30 * (r * r * s * s * s * s) := by ac_rfl
  have h7 : 48 * (r * r) * (r * r) * (s * s * s) = 48 * (r * r * r * r * s * s * s) := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega

/-- Formal 2nd-order polynomial jet check (axial `h^0`, `h^1`, `h^2` coefficients of
    `(2 r^2 s^2 + 2 q_z s h + q_{zz} h^2) * (s + 2 z h + h^2)^3 == 2 s^5 r^2 mod h^3`):
    proves over `Int` that `brillQzNum` and `brillQzzNum` are the exact axial derivatives! -/
theorem brill_jet_z_c1 (r z : Int) :
    let s := brillS r z
    (2 * (r * r) * (s * s)) * (6 * z * (s * s))
      + (2 * brillQzNum r z * s) * (s * s * s)
    = 0 := by
  intro s
  unfold brillQzNum
  have h1 : 2 * (r * r) * (s * s) * (6 * z * (s * s)) = 12 * (r * r * z * s * s * s * s) :=
    fold2 2 6 12 (r * r * z * s * s * s * s) (by decide) (by ac_rfl)
  have h2 : 2 * (-6 * (r * r) * z) * s * (s * s * s) = -12 * (r * r * z * s * s * s * s) :=
    fold2 2 (-6) (-12) (r * r * z * s * s * s * s) (by decide) (by ac_rfl)
  rw [h1, h2]
  omega

theorem brill_jet_z_c2 (r z : Int) :
    let s := brillS r z
    (2 * (r * r) * (s * s)) * (3 * (s * s) + 12 * (z * z) * s)
      + (2 * brillQzNum r z * s) * (6 * z * (s * s))
      + brillQzzNum r z * (s * s * s)
    = 0 := by
  intro s
  unfold brillQzNum brillQzzNum
  change (2 * (r * r) * (s * s)) * (3 * (s * s) + 12 * (z * z) * s)
         + (2 * (-6 * (r * r) * z) * s) * (6 * z * (s * s))
         + (-6 * (r * r) * s + 48 * (r * r) * (z * z)) * (s * s * s)
       = 0
  simp only [Int.mul_add, Int.add_mul]
  have h1 : 2 * (r * r) * (s * s) * (3 * (s * s)) = 6 * (r * r * s * s * s * s) :=
    fold2 2 3 6 (r * r * s * s * s * s) (by decide) (by ac_rfl)
  have h2 : 2 * (r * r) * (s * s) * (12 * (z * z) * s) = 24 * (r * r * z * z * s * s * s) :=
    fold2 2 12 24 (r * r * z * z * s * s * s) (by decide) (by ac_rfl)
  have h3 : 2 * (-6 * (r * r) * z) * s * (6 * z * (s * s)) = -72 * (r * r * z * z * s * s * s) :=
    fold2 (-12) 6 (-72) (r * r * z * z * s * s * s) (by decide) (by
      have t : 2 * (-6 * (r * r) * z) * s * (6 * z * (s * s)) = (2 * (-6)) * (6 * (r * r * z * z * s * s * s)) := by ac_rfl
      have t2 : (2 : Int) * (-6) = -12 := by decide
      rw [t, t2]; ac_rfl)
  have h4 : -6 * (r * r) * s * (s * s * s) = -6 * (r * r * s * s * s * s) := by ac_rfl
  have h5 : 48 * (r * r) * (z * z) * (s * s * s) = 48 * (r * r * z * z * s * s * s) := by ac_rfl
  rw [h1, h2, h3, h4, h5]
  omega

/-- MAIN THEOREM 3A (Exact `-36` Brill Laplacian Sum Identity):
    `q_{rho,rho} + q_{z,z}` has exact numerator `2 s^2 - 36 r^2 s + 48 r^2 (r^2 + z^2)` for ALL `r, z : Int`. -/
theorem brill_lap_sum_eq (r z : Int) :
    brillQrrNum r z + brillQzzNum r z = brillLapExactNum r z := by
  unfold brillQrrNum brillQzzNum brillLapExactNum
  rw [Int.mul_add]
  have h1 : -6 * (r * r) * brillS r z = -(6 * ((r * r) * brillS r z)) := by
    have a : -6 * (r * r) * brillS r z = (-6) * ((r * r) * brillS r z) := by ac_rfl
    rw [a, Int.neg_mul]
  have h2 : 30 * (r * r) * brillS r z = 30 * ((r * r) * brillS r z) := by ac_rfl
  have h3 : 36 * (r * r) * brillS r z = 36 * ((r * r) * brillS r z) := by ac_rfl
  rw [h1, h2, h3]
  omega

/-- Exact rational evaluations at `(0, 0)` (`Delta q(0,0) = 2`) and `(1, 0)` (`Delta q(1,0) = -1/2`,
    vs legacy erroneous `-1/8`), cleared of denominators. -/
theorem brill_lap_exact_values_and_legacy_mismatch :
    (brillLapExactNum 0 0 = 2 * (brillS 0 0 * brillS 0 0 * brillS 0 0 * brillS 0 0 * brillS 0 0))
      ∧ (2 * brillLapExactNum 1 0 = -(brillS 1 0 * brillS 1 0 * brillS 1 0 * brillS 1 0 * brillS 1 0))
      ∧ (8 * brillLapLegacyNum 1 0 = -(brillS 1 0 * brillS 1 0 * brillS 1 0 * brillS 1 0 * brillS 1 0))
      ∧ (brillLapExactNum 1 0 ≠ brillLapLegacyNum 1 0) := by
  decide

/-- MAIN THEOREM 3B (Exact Spurious-Source Erratum Identity & Strict Off-Axis Positivity):
    The legacy `-30` code differs from the exact `-36` Laplacian by `+6 * r^2 * s / s^5`,
    which is STRICTLY POSITIVE for every `r != 0` and every `z : Int`, breaking zero-integral conservation! -/
theorem brill_legacy_erratum_gap (r z : Int) :
    brillLapLegacyNum r z - brillLapExactNum r z = 6 * (r * r) * brillS r z := by
  unfold brillLapLegacyNum brillLapExactNum
  have h1 : 30 * (r * r) * brillS r z = 30 * ((r * r) * brillS r z) := by ac_rfl
  have h2 : 36 * (r * r) * brillS r z = 36 * ((r * r) * brillS r z) := by ac_rfl
  have h3 : 6 * (r * r) * brillS r z = 6 * ((r * r) * brillS r z) := by ac_rfl
  rw [h1, h2, h3]
  omega

theorem brill_legacy_spurious_source_pos (r z : Int) (hr : r ≠ 0) :
    0 < brillLapLegacyNum r z - brillLapExactNum r z := by
  rw [brill_legacy_erratum_gap r z]
  have hr2 : 0 < r * r := sq_pos_of_ne_zero r hr
  have hs : 0 < brillS r z := brillS_pos r z
  have h6r2 : 0 < 6 * (r * r) := Int.mul_pos (by omega) hr2
  exact Int.mul_pos h6r2 hs

#print axioms sq_nonneg
#print axioms sq_pos_of_ne_zero
#print axioms double_pole_num_eq
#print axioms double_pole_num_nonneg
#print axioms double_pole_sq_nonneg
#print axioms unguarded_square_refutation_a_1_4
#print axioms prod2_sub
#print axioms prod2_mono_le
#print axioms prod2_enclosure
#print axioms prod3_sub
#print axioms prod3_mono_le
#print axioms prod3_enclosure
#print axioms posLinSum_mono
#print axioms posLinSum_prod2_transfer
#print axioms posLinSum_prod3_transfer
#print axioms neg_scalar_reversal
#print axioms transfer_unlike_pair_and_three_body_witness
#print axioms signed_interior_zero_refutation
#print axioms brillS_pos
#print axioms brill_jet_rho_c0
#print axioms brill_jet_rho_c1
#print axioms brill_jet_rho_c2
#print axioms brill_jet_z_c1
#print axioms brill_jet_z_c2
#print axioms brill_lap_sum_eq
#print axioms brill_lap_exact_values_and_legacy_mismatch
#print axioms brill_legacy_erratum_gap
#print axioms brill_legacy_spurious_source_pos

end Paper06TransferAndBrillCore
