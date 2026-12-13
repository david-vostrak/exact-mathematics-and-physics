/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

Mod-2 Characteristic-Polynomial Parity Upper Bounds on Real Equiangular Lines
(alpha = 1/7 across all 7 dimensions d <= 43: d in {20, 22, 24, 26, 33, 39, 40},
plus d = 44, N = 422), including both content(F) = 2 and content(F) = 1 cases,
rank-deficient exclusion (rel(d - 1) < N), and exact zero-variance constant-term
integrality (2(-z)^d in Z => z in Z).

Choice-free Lean 4 core Init only: zero Mathlib, zero Classical.choice, zero sorry.
-/
import EquiangularParity.IntPoly
import EquiangularParity.SeidelDet
import EquiangularParity.OrderedFieldAMGM

namespace EquiangularParity
open LOF

section ParityEngine

variable {K : Type} [F : LinOrderedField K]

/-! ## 1. Shifted Root-List Transformations & Moment Identities -/

theorem listProdK_map_mul (c : K) (xs : List K) (f : K → K) :
    listProdK (xs.map (fun x => c * f x)) = powK c xs.length * listProdK (xs.map f) := by
  induction xs with
  | nil => simp [listProdK, powK_zero, one_mul]
  | cons x rest ih =>
    simp only [List.map_cons, listProdK, List.length_cons, powK_succ, ih]
    let A := powK c rest.length
    let P := listProdK (rest.map f)
    show (c * f x) * (A * P) = (A * c) * (f x * P)
    rw [mul_assoc, ← mul_assoc (f x) A P, mul_comm (f x) A, mul_assoc A,
        ← mul_assoc c A, mul_comm c A, mul_assoc]

/-- Shifting `Q(2y - 1) = 2^(d - 1) * R(y)` maps roots `λ_i` to `z_i = (λ_i + 1) / 2`
    with `SplitsAs R 2 zs` and exact transformed moments `2 Z_1`, `4 Z_2`. -/
theorem splitsAs_of_compTwoSubOne {Q R : IntPoly} {d : Nat} {eigs : List K}
    (hd : 1 ≤ d) (hlen : eigs.length = d)
    (hQsplit : SplitsAs Q 1 eigs)
    (hQR : IntPoly.compTwoSubOne Q = IntPoly.scale ((2 : Int) ^ (d - 1)) R) :
    let zs : List K := eigs.map (fun l => (l + 1) * invK (ofIntK 2))
    zs.length = d ∧
    SplitsAs R 2 zs ∧
    ofIntK 2 * listSumK zs = listSumK eigs + ofNatK d ∧
    ofIntK 4 * listSumSqK zs = listSumSqK eigs + ofIntK 2 * listSumK eigs + ofNatK d := by
  let half : K := invK (ofIntK 2)
  have h2half : ofIntK (K := K) 2 * half = 1 := mul_inv_cancel (ofIntK 2) two_ne_zero
  let zs : List K := eigs.map (fun l => (l + 1) * half)
  have hzlen : zs.length = d := by simp [zs, hlen]
  have hRsplit : SplitsAs R 2 zs := by
    intro y
    have h1 : evalK (IntPoly.compTwoSubOne Q) y = evalK (IntPoly.scale ((2 : Int) ^ (d - 1)) R) y :=
      congrArg (fun p => evalK p y) hQR
    rw [IntPoly.compTwoSubOne, evalK_compose, evalK_sub, evalK_scale, evalK_X, evalK_one,
        evalK_scale, hQsplit, ofIntK_one, one_mul] at h1
    -- Rewrite (2y - 1) - l = 2 * (y - (l + 1)/2)
    have hmap : eigs.map (fun l => (ofIntK 2 * y - 1) - l) =
        zs.map (fun z => ofIntK 2 * (y - z)) := by
      simp only [zs, List.map_map]
      apply List.map_congr_left
      intro l _
      show (ofIntK 2 * y - 1) - l = ofIntK 2 * (y - (l + 1) * half)
      rw [mul_sub, ← mul_assoc, mul_comm (ofIntK 2) (l + 1), mul_assoc (l + 1),
          h2half, mul_one]
      simp only [sub_eq_add_neg, neg_add, add_assoc]
      congr 1; exact add_comm (-1) (-l)
    rw [hmap, listProdK_map_mul, hzlen] at h1
    have hpow : powK (ofIntK (K := K) 2) d = ofIntK ((2 : Int) ^ (d - 1)) * ofIntK 2 := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv => lhs; rw [hd1]
      rw [powK_succ, ofIntK_pow]
    rw [hpow, mul_assoc] at h1
    have h2pow_ne : ofIntK (K := K) ((2 : Int) ^ (d - 1)) ≠ 0 := by
      rw [ofIntK_pow]
      exact fun h0 => (powK_pos (two_pos (K := K)) (d - 1)).2 h0.symm
    exact mul_left_cancel h2pow_ne h1.symm
  have hZ1 : ofIntK 2 * listSumK zs = listSumK eigs + ofNatK d := by
    have hrew : ofIntK 2 * listSumK zs = listSumK (eigs.map (fun l => l + 1)) := by
      simp only [zs, ← listSumK_mul_left]
      congr 1
      apply List.map_congr_left
      intro l _
      show ofIntK 2 * ((l + 1) * half) = l + 1
      rw [← mul_assoc, mul_comm (ofIntK 2) (l + 1), mul_assoc, h2half, mul_one]
    rw [hrew, listSumK_add, listSumK_id, listSumK_const, hlen, mul_one]
  have hZ2 : ofIntK 4 * listSumSqK zs = listSumSqK eigs + ofIntK 2 * listSumK eigs + ofNatK d := by
    have h4eq : ofIntK (K := K) 4 = ofIntK 2 * ofIntK 2 := by
      rw [← ofIntK_mul]; rfl
    have hrew : ofIntK 4 * listSumSqK zs =
        listSumK (eigs.map (fun l => (l * l + ofIntK 2 * l) + 1)) := by
      simp only [listSumSqK, zs, List.map_map, ← listSumK_mul_left]
      congr 1
      apply List.map_congr_left
      intro l _
      show ofIntK 4 * (((l + 1) * half) * ((l + 1) * half)) = (l * l + ofIntK 2 * l) + 1
      have hsq : ofIntK 4 * (((l + 1) * half) * ((l + 1) * half)) = (l + 1) * (l + 1) := by
        rw [h4eq]
        calc (ofIntK 2 * ofIntK 2) * (((l + 1) * half) * ((l + 1) * half))
            = (ofIntK 2 * ((l + 1) * half)) * (ofIntK 2 * ((l + 1) * half)) := by
                let A := ofIntK (K := K) 2
                let B := (l + 1) * half
                show (A * A) * (B * B) = (A * B) * (A * B)
                rw [mul_assoc, ← mul_assoc A B B, mul_comm A B, mul_assoc B, ← mul_assoc, mul_comm B A]
          _ = (l + 1) * (l + 1) := by
                have hlin : ofIntK 2 * ((l + 1) * half) = l + 1 := by
                  rw [← mul_assoc, mul_comm (ofIntK 2) (l + 1), mul_assoc, h2half, mul_one]
                rw [hlin]
      rw [hsq, right_distrib, left_distrib, left_distrib, mul_one, one_mul, one_mul]
      have h2eq : ofIntK (K := K) 2 = 1 + 1 := by show ofNatK 2 = 1 + 1; simp [ofNatK, zero_add]
      rw [h2eq, right_distrib, one_mul]
      simp only [add_assoc]
    rw [hrew, listSumK_add, listSumK_add, listSumK_mul_left, listSumK_id, listSumK_const,
        hlen, mul_one, listSumSqK]
  exact ⟨hzlen, hRsplit, hZ1, hZ2⟩

/-- Integer shift `F(w) = R(w + k)` maps roots `z_i` to `w_i = z_i - k` with exact moments. -/
theorem splitsAs_of_compShift {R : IntPoly} {d : Nat} {zs : List K} (k : Int)
    (hlen : zs.length = d) (hRsplit : SplitsAs R 2 zs) :
    let ws : List K := zs.map (fun z => z - ofIntK k)
    ws.length = d ∧
    SplitsAs (IntPoly.compShift k R) 2 ws ∧
    listSumK ws = listSumK zs - ofNatK d * ofIntK k ∧
    listSumSqK ws = listSumSqK zs - ofIntK 2 * ofIntK k * listSumK zs +
      ofNatK d * (ofIntK k * ofIntK k) := by
  let ws : List K := zs.map (fun z => z - ofIntK k)
  have hwlen : ws.length = d := by simp [ws, hlen]
  have hFsplit : SplitsAs (IntPoly.compShift k R) 2 ws := by
    intro w
    rw [IntPoly.compShift, evalK_compose, evalK_add, evalK_X, evalK_const, hRsplit]
    congr 1
    simp only [ws, List.map_map]
    congr 1
    apply List.map_congr_left
    intro z _
    show (w + ofIntK k) - z = w - (z - ofIntK k)
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    congr 1; exact add_comm (ofIntK k) (-z)
  have hW1 : listSumK ws = listSumK zs - ofNatK d * ofIntK k := by
    simp only [ws, listSumK_sub, listSumK_id, listSumK_const, hlen]
  have hW2 : listSumSqK ws = listSumSqK zs - ofIntK 2 * ofIntK k * listSumK zs +
      ofNatK d * (ofIntK k * ofIntK k) := by
    have hfun : ws.map (fun w => w * w) =
        zs.map (fun z => (z * z - ofIntK 2 * ofIntK k * z) + ofIntK k * ofIntK k) := by
      simp only [ws, List.map_map]
      apply List.map_congr_left
      intro z _
      show (z - ofIntK k) * (z - ofIntK k) =
           (z * z - ofIntK 2 * ofIntK k * z) + ofIntK k * ofIntK k
      have h2eq : ofIntK (K := K) 2 = 1 + 1 := by show ofNatK 2 = 1 + 1; simp [ofNatK, zero_add]
      rw [sub_mul, mul_sub, mul_sub, h2eq, right_distrib, one_mul, right_distrib, mul_comm (ofIntK k) z]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    rw [listSumSqK, hfun, listSumK_add, listSumK_sub, listSumK_mul_left, listSumK_id,
        listSumK_const, hlen, listSumSqK]
  exact ⟨hwlen, hFsplit, hW1, hW2⟩

/-! ## 2. Core Mod-2 Parity AM-GM Lower Bounds (Monic, Content-2, and General Leading-2) -/

/-- Expand `∑ (2r - 1)^2 = 4 * (∑ r^2 - ∑ r) + m`. -/
theorem sum_sq_two_sub_one (rs : List K) :
    listSumK (rs.map (fun r => (ofIntK 2 * r - 1) * (ofIntK 2 * r - 1))) =
    ofIntK 4 * (listSumSqK rs - listSumK rs) + ofNatK rs.length := by
  have hfun : rs.map (fun r => (ofIntK 2 * r - 1) * (ofIntK 2 * r - 1)) =
      rs.map (fun r => ofIntK 4 * (r * r - r) + 1) := by
    apply List.map_congr_left
    intro r _
    have h2 : ofIntK (K := K) 2 = 1 + 1 := by show ofNatK 2 = 1 + 1; simp [ofNatK, zero_add]
    have h4 : ofIntK (K := K) 4 = ofIntK 2 * ofIntK 2 := by rw [← ofIntK_mul]; rfl
    have h4' : ofIntK (K := K) 4 = ofIntK 2 + ofIntK 2 := by
      rw [← ofIntK_add]; rfl
    rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul, mul_sub]
    have hrr : (ofIntK (K := K) 2 * r) * (ofIntK 2 * r) = ofIntK 4 * (r * r) := by
      rw [h4]
      let A := ofIntK (K := K) 2
      show (A * r) * (A * r) = (A * A) * (r * r)
      rw [mul_assoc, ← mul_assoc r A r, mul_comm r A, mul_assoc, ← mul_assoc]
    rw [hrr, h4', right_distrib, right_distrib]
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
  rw [hfun, listSumK_add, listSumK_mul_left, listSumK_sub, listSumK_id, listSumK_const,
      mul_one, listSumSqK]

/-- MONIC MOD-2 PARITY BOUND:
    For ANY monic `G ∈ Z[w]` of degree `m` splitting over `K` as `rs`,
    `0 ≤ ∑ (r_i^2 - r_i)`. -/
theorem monic_sum_sq_sub_ge_zero {G : IntPoly} {m : Nat} {rs : List K}
    (hG : IntPoly.IsMonicAt G m) (hlen : rs.length = m) (hsplit : SplitsAs G 1 rs) :
    0 ≤ listSumSqK rs - listSumK rs := by
  cases m with
  | zero =>
    have hnil : rs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp [listSumSqK, listSumK, sub_self, le_refl]
  | succ m' =>
    have hodd_sq : 1 ≤ IntPoly.evalHalfScaled G (m' + 1) * IntPoly.evalHalfScaled G (m' + 1) :=
      IntPoly.monic_evalHalfScaled_sq_ge_one hG
    have hprod_eq :
        ofIntK (K := K) (IntPoly.evalHalfScaled G (m' + 1) * IntPoly.evalHalfScaled G (m' + 1)) =
        listProdK (rs.map (fun r => (ofIntK 2 * r - 1) * (ofIntK 2 * r - 1))) := by
      rw [ofIntK_mul, evalK_half_scaled hG.2, hsplit, ofIntK_one, one_mul, ← hlen]
      exact listProdK_sq_two_sub_one rs
    have hprod_ge : (1 : K) ≤ listProdK (rs.map (fun r => (ofIntK 2 * r - 1) * (ofIntK 2 * r - 1))) := by
      rw [← hprod_eq, ← ofIntK_one]
      exact ofIntK_le_ofIntK hodd_sq
    have ham := am_gm_prod_ge_one (rs.map (fun r => (ofIntK 2 * r - 1) * (ofIntK 2 * r - 1)))
      (by simp [hlen])
      (fun x hx => by
        rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
        exact sq_nonneg (ofIntK 2 * r - 1))
      hprod_ge
    rw [List.length_map, sum_sq_two_sub_one] at ham
    have h4nn : 0 ≤ ofIntK 4 * (listSumSqK rs - listSumK rs) := by
      have h1 := add_le_add_right ham (-ofNatK rs.length)
      rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h1
      exact h1
    have h4mul : ofIntK (K := K) 4 * 0 ≤ ofIntK 4 * (listSumSqK rs - listSumK rs) := by
      rw [mul_zero]; exact h4nn
    exact le_of_mul_le_mul_left four_pos h4mul

/-- CONTENT-2 SHARP MOD-2 PARITY BOUND:
    If `F ∈ Z[w]` has degree `d`, leading coefficient `2`, and `content(F) = 2` (`2 ∣ F`),
    then `F` has NO non-monic primitive factor (all factors are monic) and
    `0 ≤ ∑ (w_i^2 - w_i)` strictly (stronger than `-1/4`)! -/
theorem content2_sum_sq_sub_ge_zero {F : IntPoly} {d : Nat} {ws : List K}
    (hF : IntPoly.HasLeadCoeffAt F d 2) (hcontent2 : IntPoly.PolyDivBy 2 F)
    (hlen : ws.length = d) (hsplit : SplitsAs F 2 ws) :
    0 ≤ listSumSqK ws - listSumK ws := by
  rcases IntPoly.polyDivBy_iff_exists_scale.mp hcontent2 with ⟨M, rfl⟩
  have hM : IntPoly.IsMonicAt M d := by
    constructor
    · have h1 := hF.1; rw [IntPoly.coeff_scale] at h1; omega
    · intro i hi; have h2 := hF.2 i hi; rw [IntPoly.coeff_scale] at h2; omega
  have hMsplit : SplitsAs M 1 ws := by
    intro x
    have hx := hsplit x
    rw [evalK_scale] at hx
    rw [ofIntK_one, one_mul]
    exact mul_left_cancel two_ne_zero hx
  exact monic_sum_sq_sub_ge_zero hM hlen hMsplit

/-- GENERAL LEADING-COEFFICIENT-2 MOD-2 PARITY BOUND (BOTH `content = 1` AND `content = 2`):
    For ANY `F ∈ Z[w]` of degree `d ≥ 1` with leading coefficient `2` splitting over `K` as `ws`,
    `ofIntK (-1) ≤ ofIntK 4 * (∑ w_i^2 - ∑ w_i)` (equivalently `∑ (w_i^2 - w_i) ≥ -1/4`). -/
theorem lead2_four_sum_sq_sub_ge_neg_one {F : IntPoly} {d : Nat} {ws : List K}
    (hd : 1 ≤ d) (hF : IntPoly.HasLeadCoeffAt F d 2) (hlen : ws.length = d) (hsplit : SplitsAs F 2 ws) :
    ofIntK (-1) ≤ ofIntK 4 * (listSumSqK ws - listSumK ws) := by
  by_cases hzero : IntPoly.evalHalfScaled F d = 0
  · -- Case 1 (Content-1, root at 1/2): F(w) = (2w - 1) * G(w) with G monic of degree d - 1!
    rcases IntPoly.factor_twoX_sub_one_of_evalHalfScaled_zero hd hF hzero with ⟨G, hGmonic, hFG⟩
    rcases splitsAs_factor_twoX_sub_one hFG hsplit with ⟨ws', hlen', hGsplit, hsum', hsq'⟩
    have hws'_len : ws'.length = d - 1 := by omega
    have hrest : 0 ≤ listSumSqK ws' - listSumK ws' :=
      monic_sum_sq_sub_ge_zero hGmonic hws'_len hGsplit
    let half : K := invK (ofIntK 2)
    have h2half : ofIntK (K := K) 2 * half = 1 := mul_inv_cancel (ofIntK 2) two_ne_zero
    have h4half : ofIntK (K := K) 4 * (half * half - half) = ofIntK (-1) := by
      have h4eq : ofIntK (K := K) 4 = ofIntK 2 * ofIntK 2 := by rw [← ofIntK_mul]; rfl
      rw [mul_sub, h4eq]
      have ht1 : (ofIntK (K := K) 2 * ofIntK 2) * (half * half) = 1 := by
        calc (ofIntK 2 * ofIntK 2) * (half * half)
            = (ofIntK 2 * half) * (ofIntK 2 * half) := by
                let A := ofIntK (K := K) 2
                show (A * A) * (half * half) = (A * half) * (A * half)
                rw [mul_assoc, ← mul_assoc A half half, mul_comm A half, mul_assoc half, ← mul_assoc, mul_comm half A]
          _ = 1 := by rw [h2half, one_mul]
      have ht2 : (ofIntK (K := K) 2 * ofIntK 2) * half = ofIntK 2 := by
        rw [mul_assoc, h2half, mul_one]
      rw [ht1, ht2, ← ofIntK_one, ← ofIntK_sub]
      rfl
    have hdecomp : ofIntK 4 * (listSumSqK ws - listSumK ws) =
        ofIntK (-1) + ofIntK 4 * (listSumSqK ws' - listSumK ws') := by
      rw [hsq', hsum', ← h4half, ← left_distrib]
      congr 1
      simp only [sub_eq_add_neg, neg_add]
      calc (half * half + listSumSqK ws') + (-half + -listSumK ws')
          = half * half + (listSumSqK ws' + (-half + -listSumK ws')) := add_assoc _ _ _
        _ = half * half + (-half + (listSumSqK ws' + -listSumK ws')) := by
              congr 1; rw [← add_assoc, add_comm (listSumSqK ws') (-half), add_assoc]
        _ = (half * half + -half) + (listSumSqK ws' + -listSumK ws') := (add_assoc _ _ _).symm
    rw [hdecomp]
    have h4rest : 0 ≤ ofIntK 4 * (listSumSqK ws' - listSumK ws') :=
      mul_nonneg _ _ four_pos.1 hrest
    have hadd := add_le_add_left 0 (ofIntK 4 * (listSumSqK ws' - listSumK ws')) (ofIntK (-1)) h4rest
    rw [add_zero] at hadd
    exact hadd
  · -- Case 2 (F(1/2) ≠ 0, covering ALL of content(F) = 2 AND content(F) = 1 with F(1/2) ≠ 0):
    rcases IntPoly.lead2_evalHalfScaled_even hF with ⟨M, hM⟩
    have hMne : M ≠ 0 := by intro h0; rw [h0, Int.mul_zero] at hM; exact hzero hM
    have hMsq : 1 ≤ M * M := by
      have h1 : M ≥ 1 ∨ M ≤ -1 := by omega
      rcases h1 with hpos | hneg
      · exact Int.mul_le_mul hpos hpos (by omega) (by omega)
      · have hpos : -M ≥ 1 := by omega
        have hsq : (-M) * (-M) = M * M := by rw [Int.neg_mul_neg]
        rw [← hsq]
        exact Int.mul_le_mul hpos hpos (by omega) (by omega)
    have h4eq : ofIntK (K := K) 4 = ofIntK 2 * ofIntK 2 := by rw [← ofIntK_mul]; rfl
    have hprod_eq :
        ofIntK (K := K) 4 * ofIntK (M * M) =
        ofIntK 4 * listProdK (ws.map (fun w => (ofIntK 2 * w - 1) * (ofIntK 2 * w - 1))) := by
      have hLHS : ofIntK (K := K) 4 * ofIntK (M * M) =
          ofIntK (IntPoly.evalHalfScaled F d) * ofIntK (IntPoly.evalHalfScaled F d) := by
        rw [hM, ofIntK_mul, ofIntK_mul, h4eq]
        let A := ofIntK (K := K) 2
        let B := ofIntK (K := K) M
        show (A * A) * (B * B) = (A * B) * (A * B)
        rw [mul_assoc, ← mul_assoc A B B, mul_comm A B, mul_assoc B, ← mul_assoc, mul_comm B A]
      rw [hLHS, evalK_half_scaled hF.2, hsplit, ← hlen]
      let P := powK (ofIntK (K := K) 2) ws.length
      let Q := listProdK (ws.map (fun r => invK (ofIntK 2) - r))
      have hre : (P * (ofIntK 2 * Q)) * (P * (ofIntK 2 * Q)) =
          ofIntK 4 * ((P * Q) * (P * Q)) := by
        have h1 : P * (ofIntK 2 * Q) = ofIntK 2 * (P * Q) := by
          rw [← mul_assoc, mul_comm P (ofIntK 2), mul_assoc]
        rw [h1, h4eq]
        let A := ofIntK (K := K) 2
        let B := P * Q
        show (A * B) * (A * B) = (A * A) * (B * B)
        rw [mul_assoc, ← mul_assoc B A B, mul_comm B A, mul_assoc, ← mul_assoc]
      rw [hre, listProdK_sq_two_sub_one ws]
    have h4ne : ofIntK (K := K) 4 ≠ 0 := fun h => four_pos.2 h.symm
    have hprod_ge : (1 : K) ≤ listProdK (ws.map (fun w => (ofIntK 2 * w - 1) * (ofIntK 2 * w - 1))) := by
      rw [← mul_left_cancel h4ne hprod_eq, ← ofIntK_one]
      exact ofIntK_le_ofIntK hMsq
    have ham := am_gm_prod_ge_one (ws.map (fun w => (ofIntK 2 * w - 1) * (ofIntK 2 * w - 1)))
      (by simp [hlen]; omega)
      (fun x hx => by
        rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
        exact sq_nonneg (ofIntK 2 * w - 1))
      hprod_ge
    rw [List.length_map, sum_sq_two_sub_one] at ham
    have h4nn : 0 ≤ ofIntK 4 * (listSumSqK ws - listSumK ws) := by
      have h1 := add_le_add_right ham (-ofNatK ws.length)
      rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h1
      exact h1
    exact le_trans _ _ _ (ofIntK_le_ofIntK (a := -1) (b := 0) (by omega)) h4nn

/-- Fractional form of the general mod-2 parity bound: `-(1/4) ≤ ∑ (w_i^2 - w_i)`. -/
theorem lead2_sum_sq_sub_ge_neg_quarter {F : IntPoly} {d : Nat} {ws : List K}
    (hd : 1 ≤ d) (hF : IntPoly.HasLeadCoeffAt F d 2) (hlen : ws.length = d) (hsplit : SplitsAs F 2 ws) :
    -(invK (ofIntK 4)) ≤ listSumSqK ws - listSumK ws := by
  have h := lead2_four_sum_sq_sub_ge_neg_one hd hF hlen hsplit
  have h4ne : ofIntK (K := K) 4 ≠ 0 := fun h0 => four_pos.2 h0.symm
  have hL : ofIntK (K := K) 4 * (-(invK (ofIntK 4))) = ofIntK (-1) := by
    rw [mul_neg, mul_inv_cancel (ofIntK 4) h4ne, ← ofIntK_one, ← ofIntK_neg]
  rw [← hL] at h
  exact le_of_mul_le_mul_left four_pos h

/-! ## 3. Zero-Variance Constant-Term Integrality Theorem -/

/-- If `d ≥ 2`, `R ∈ Z[y]` has degree `d`, leading coeff `2`, splits over `K` as `zs`
    with zero variance (`d * ∑ z_i^2 = (∑ z_i)^2`) and `2 * ∑ z_i = M ∈ Z`,
    then `(2 * d) ∣ M` (equivalently `z = Z_1 / d ∈ Z`)! -/
theorem zero_variance_integrality {R : IntPoly} {d : Nat} {zs : List K} {M : Int}
    (hd : 2 ≤ d) (hlen : zs.length = d) (hsplit : SplitsAs R 2 zs)
    (hZ1 : ofIntK 2 * listSumK zs = ofIntK M)
    (hvar0 : ofNatK d * listSumSqK zs = listSumK zs * listSumK zs) :
    ((2 * d : Nat) : Int) ∣ M := by
  have hall : ∀ z ∈ zs, ofIntK ((2 * d : Nat) : Int) * z = ofIntK M := by
    intro z hz
    have hdz := cauchy_schwarz_eq_iff_const zs (by rw [hlen]; exact hvar0) z hz
    rw [hlen] at hdz
    have h2d : ofIntK (K := K) ((2 * d : Nat) : Int) = ofIntK 2 * ofNatK d := by
      rw [ofIntK_ofNat, ofNatK_mul, ← ofIntK_ofNat]; rfl
    rw [h2d, mul_assoc, hdz, hZ1]
  -- Evaluate SplitsAs R 2 zs at x = 0:
  have hR0 : ofIntK (K := K) (R.coeff 0) = ofIntK 2 * listProdK (zs.map (fun z => 0 - z)) := by
    have h0 := hsplit 0
    have hev0 : evalK R (0 : K) = ofIntK (R.coeff 0) := by
      rw [evalK_eq_sumK]
      cases hlenR : R.coeffs.length with
      | zero =>
        rw [R.coeff_eq_zero_of_ge (by omega)]
        rfl
      | succ n =>
        rw [sumK_extend (n := 1) (by omega)]
        · simp [sumK, powK_zero, zero_add, mul_one]
        · intro i hi _
          have hi1 : i = (i - 1) + 1 := by omega
          rw [hi1, powK_succ, mul_zero, mul_zero]
    rw [hev0] at h0
    exact h0
  -- Multiply both sides by (2*d)^d
  have hprod : powK (ofIntK (K := K) ((2 * d : Nat) : Int)) d *
      listProdK (zs.map (fun z => 0 - z)) = ofIntK ((-M) ^ d) := by
    have hmap : zs.map (fun z => ofIntK ((2 * d : Nat) : Int) * (0 - z)) =
        zs.map (fun _ => ofIntK (-M)) := by
      apply List.map_congr_left
      intro z hz
      rw [sub_eq_add_neg, zero_add, mul_neg, hall z hz, ofIntK_neg]
    have hconst_prod : ∀ l : List K, ∀ c : K, listProdK (l.map (fun _ => c)) = powK c l.length := by
      intro l c
      induction l with
      | nil => rfl
      | cons _ rest ih => simp only [List.map_cons, listProdK, List.length_cons, powK_succ, ih, mul_comm]
    rw [← hlen, ← listProdK_map_mul, hlen, hmap, hconst_prod, hlen, ofIntK_pow]
  have heqK : ofIntK (K := K) (R.coeff 0 * ((2 * d : Nat) : Int) ^ d) =
      ofIntK (2 * (-M) ^ d) := by
    rw [ofIntK_mul, ofIntK_pow, hR0, ofIntK_mul, ← hprod]
    rw [mul_assoc, mul_comm (listProdK _) (powK _ d)]
  have heqZ : R.coeff 0 * ((2 * d : Nat) : Int) ^ d = 2 * (-M) ^ d :=
    ofIntK_injective heqK
  have hdvd : (((2 * d : Nat) : Int) ^ d) ∣ (2 * (-M) ^ d) :=
    ⟨R.coeff 0, by rw [Int.mul_comm (((2 * d : Nat) : Int) ^ d)]; exact heqZ.symm⟩
  exact IntPoly.constant_term_integrality_two hd (by omega) hdvd

/-! ## 4. Equiangular Seidel Configuration & Master Exclusion Criteria -/

/-- Exact spectral data of `N` equiangular lines at angle `arccos(1/a)` in `R^d`
    (allowing any rank-deficient effective span `1 ≤ d_eff ≤ d`, `d_eff < N`). -/
structure EquiangularSeidelConfig (K : Type) [LinOrderedField K] (a d N : Nat) where
  S : SeidelMatrix N
  d_eff : Nat
  hd_eff_pos : 1 ≤ d_eff
  hd_eff_le : d_eff ≤ d
  hd_eff_lt_N : d_eff < N
  Q : IntPoly
  hQ_monic : IntPoly.IsMonicAt Q d_eff
  hCharFactor : charPoly S = (IntPoly.X + IntPoly.const (a : Int)) ^ (N - d_eff) * Q
  eigs : List K
  heigs_len : eigs.length = d_eff
  hQ_splits : SplitsAs Q 1 eigs
  hTrace : listSumK eigs = ofIntK ((a : Int) * ((N : Int) - (d_eff : Int)))
  hFrob : listSumSqK eigs = ofIntK ((N : Int) * ((N : Int) - 1) -
    ((a : Int) * (a : Int)) * ((N : Int) - (d_eff : Int)))

/-- Full-Rank Forcing Lemma: whenever `rel(d - 1) < N`, ANY `EquiangularSeidelConfig K a d N`
    MUST span the full ambient dimension `d_eff = d` (rank-deficient case excluded!). -/
theorem config_full_rank_of_rel_prev {a d N : Nat} (hd : 2 ≤ d) (hda : d < a * a)
    (hrel : ((a * a - 1) * (d - 1)) / (a * a - (d - 1)) < N)
    (cfg : EquiangularSeidelConfig K a d N) :
    cfg.d_eff = d := by
  by_cases heq : cfg.d_eff = d
  · exact heq
  · have hlt : cfg.d_eff < d := by have := cfg.hd_eff_le; omega
    have hbound := lemmens_seidel_relative_bound cfg.hd_eff_pos cfg.hd_eff_lt_N
      (by omega) cfg.eigs cfg.heigs_len cfg.hTrace cfg.hFrob
    exact False.elim (rank_deficient_impossible hd hda hlt hrel hbound)

/-- Exact integer expression for `4 * (W_2(k) - W_1(k))`:
    `4 Z_2 - (4k + 2)(2 Z_1) + 4 d (k^2 + k)`. -/
def fourShiftDelta (a d N : Nat) (k : Int) : Int :=
  let s1 : Int := (a : Int) * ((N : Int) - (d : Int))
  let s2 : Int := (N : Int) * ((N : Int) - 1) - ((a : Int) * (a : Int)) * ((N : Int) - (d : Int))
  let z1_2 : Int := s1 + (d : Int)
  let z2_4 : Int := s2 + 2 * s1 + (d : Int)
  z2_4 - (4 * k + 2) * z1_2 + 4 * (d : Int) * (k * k + k)

/-- MASTER MOD-2 PARITY SHIFT EXCLUSION THEOREM:
    Rules out ALL `N`-line equiangular configurations in `R^d` (including rank-deficient ones)
    at odd `1/α = a` whenever `rel(d - 1) < N` and `fourShiftDelta a d N k < -1`! -/
theorem no_config_of_mod2_shift {a d N : Nat} (k : Int)
    (ha_odd : a % 2 = 1) (hd : 2 ≤ d) (hda : d < a * a)
    (hrel : ((a * a - 1) * (d - 1)) / (a * a - (d - 1)) < N)
    (hneg : fourShiftDelta a d N k < -1)
    (cfg : EquiangularSeidelConfig K a d N) : False := by
  -- Step 1: Rule out rank-deficient case d_eff < d
  have hfull : cfg.d_eff = d := config_full_rank_of_rel_prev hd hda hrel cfg
  rcases cfg with ⟨S, d_eff, _, _, hd_eff_lt_N, Q, hQ_monic, hCharFactor, eigs, heigs_len, hQ_splits, hTrace, hFrob⟩
  dsimp only at hfull
  subst hfull
  have hdN : d_eff ≤ N := by omega
  -- Step 2: Obtain reduced Seidel polynomial R(y) = Q(2y - 1) / 2^(d - 1) ∈ Z[y] with leading coeff 2
  have ha_oddZ : ((a : Int) % 2) = 1 := by omega
  rcases seidel_reduced_poly_exists (by omega : 1 ≤ d_eff) hdN ha_oddZ S Q hQ_monic hCharFactor with
    ⟨R, hRlead, hQR⟩
  -- Step 3: Transform roots λ_i ↦ z_i = (λ_i + 1)/2 ↦ w_i = z_i - k
  rcases splitsAs_of_compTwoSubOne (by omega : 1 ≤ d_eff) heigs_len hQ_splits hQR with
    ⟨hzlen, hRsplit, hZ1, hZ2⟩
  rcases splitsAs_of_compShift k hzlen hRsplit with ⟨hwlen, hFsplit, hW1, hW2⟩
  have hFlead : IntPoly.HasLeadCoeffAt (IntPoly.compShift k R) d_eff 2 :=
    IntPoly.hasLeadCoeffAt_compShift k hRlead
  -- Step 4: Lower bound 4 * (W_2 - W_1) ≥ -1 from mod-2 parity AM-GM theorem
  have hlb := lead2_four_sum_sq_sub_ge_neg_one (by omega : 1 ≤ d_eff) hFlead hwlen hFsplit
  -- Step 5: Compute exact value of 4 * (W_2 - W_1) = ofIntK (fourShiftDelta a d_eff N k)
  let s1 : Int := (a : Int) * ((N : Int) - (d_eff : Int))
  let s2 : Int := (N : Int) * ((N : Int) - 1) - ((a : Int) * (a : Int)) * ((N : Int) - (d_eff : Int))
  let z1_2 : Int := s1 + (d_eff : Int)
  let z2_4 : Int := s2 + 2 * s1 + (d_eff : Int)
  have hZ1_val : ofIntK (K := K) 2 * listSumK (eigs.map (fun l => (l + 1) * invK (ofIntK 2))) =
      ofIntK z1_2 := by
    rw [hZ1, hTrace, ← ofIntK_ofNat, ← ofIntK_add]
  have hZ2_val : ofIntK (K := K) 4 * listSumSqK (eigs.map (fun l => (l + 1) * invK (ofIntK 2))) =
      ofIntK z2_4 := by
    rw [hZ2, hFrob, hTrace, ← ofIntK_mul, ← ofIntK_add, ← ofIntK_ofNat, ← ofIntK_add]
  have heval : ofIntK (K := K) 4 *
      (listSumSqK ((eigs.map (fun l => (l + 1) * invK (ofIntK 2))).map (fun z => z - ofIntK k)) -
       listSumK ((eigs.map (fun l => (l + 1) * invK (ofIntK 2))).map (fun z => z - ofIntK k))) =
      ofIntK (fourShiftDelta a d_eff N k) := by
    let zs := eigs.map (fun l => (l + 1) * invK (ofIntK 2))
    rw [hW2, hW1]
    show ofIntK 4 * ((listSumSqK zs - ofIntK 2 * ofIntK k * listSumK zs +
      ofNatK d_eff * (ofIntK k * ofIntK k)) - (listSumK zs - ofNatK d_eff * ofIntK k)) =
      ofIntK (fourShiftDelta a d_eff N k)
    have h4_split :
        ofIntK (K := K) 4 * ((listSumSqK zs - ofIntK 2 * ofIntK k * listSumK zs +
          ofNatK d_eff * (ofIntK k * ofIntK k)) - (listSumK zs - ofNatK d_eff * ofIntK k)) =
        ofIntK 4 * listSumSqK zs - ofIntK (4 * k + 2) * (ofIntK 2 * listSumK zs) +
          ofIntK (4 * (d_eff : Int) * (k * k + k)) := by
      rw [mul_sub, left_distrib, mul_sub, mul_sub]
      have ht2 : ofIntK (K := K) 4 * (ofIntK 2 * ofIntK k * listSumK zs) =
          ofIntK (4 * k) * (ofIntK 2 * listSumK zs) := by
        rw [ofIntK_mul]
        let A := ofIntK (K := K) 4
        let B := ofIntK (K := K) 2
        let C := ofIntK (K := K) k
        let Z := listSumK zs
        show A * (B * C * Z) = (A * C) * (B * Z)
        rw [mul_assoc B C Z, ← mul_assoc A B (C * Z), mul_comm A B, mul_assoc B A (C * Z),
            ← mul_assoc A C Z, ← mul_assoc B (A * C) Z, mul_comm B (A * C), mul_assoc]
      have ht3 : ofIntK (K := K) 4 * listSumK zs = ofIntK 2 * (ofIntK 2 * listSumK zs) := by
        have h4eq : ofIntK (K := K) 4 = ofIntK 2 * ofIntK 2 := by rw [← ofIntK_mul]; rfl
        rw [h4eq, mul_assoc]
      have ht4 : ofIntK (K := K) 4 * (ofNatK d_eff * (ofIntK k * ofIntK k)) +
          ofIntK 4 * (ofNatK d_eff * ofIntK k) = ofIntK (4 * (d_eff : Int) * (k * k + k)) := by
        rw [← left_distrib, ← left_distrib, ← ofIntK_ofNat, ← ofIntK_mul, ← ofIntK_add,
            ← ofIntK_mul, ← ofIntK_mul, Int.mul_assoc]
      rw [ht2, ht3, ofIntK_add, right_distrib]
      let P1 := ofIntK (K := K) 4 * listSumSqK zs
      let P2 := ofIntK (K := K) (4 * k) * (ofIntK 2 * listSumK zs)
      let P3 := ofIntK (K := K) 2 * (ofIntK 2 * listSumK zs)
      let Q1 := ofIntK (K := K) 4 * (ofNatK d_eff * (ofIntK k * ofIntK k))
      let Q2 := ofIntK (K := K) 4 * (ofNatK d_eff * ofIntK k)
      rw [← ht4]
      show ((P1 - P2 + Q1) - (P3 - Q2)) = (P1 - (P2 + P3)) + (Q1 + Q2)
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hswap : ∀ x y z : K, x + (y + z) = y + (x + z) := fun x y z => by
        rw [← add_assoc, add_comm x y, add_assoc]
      simp only [add_assoc]
      congr 1
      rw [hswap Q1 (-P3)]
    rw [h4_split, hZ2_val, hZ1_val, ← ofIntK_mul, ← ofIntK_sub, ← ofIntK_add]
    rfl
  rw [heval] at hlb
  exact not_lt_of_le hlb (ofIntK_lt_ofIntK hneg)

/-- MASTER ZERO-VARIANCE EXCLUSION THEOREM:
    Rules out ALL `N`-line equiangular configurations in `R^d` at odd `1/α = a`
    whenever `rel(d - 1) < N`, `d * (4 Z_2) = (2 Z_1)^2`, and `(2 * d) ∤ (2 Z_1)`! -/
theorem no_config_of_zero_variance {a d N : Nat}
    (ha_odd : a % 2 = 1) (hd : 2 ≤ d) (hda : d < a * a)
    (hrel : ((a * a - 1) * (d - 1)) / (a * a - (d - 1)) < N)
    (hvar0 :
      let s1 : Int := (a : Int) * ((N : Int) - (d : Int))
      let s2 : Int := (N : Int) * ((N : Int) - 1) - ((a : Int) * (a : Int)) * ((N : Int) - (d : Int))
      (d : Int) * (s2 + 2 * s1 + (d : Int)) = (s1 + (d : Int)) * (s1 + (d : Int)))
    (hndvd : ¬ (((2 * d : Nat) : Int) ∣ ((a : Int) * ((N : Int) - (d : Int)) + (d : Int))))
    (cfg : EquiangularSeidelConfig K a d N) : False := by
  have hfull : cfg.d_eff = d := config_full_rank_of_rel_prev hd hda hrel cfg
  rcases cfg with ⟨S, d_eff, _, _, hd_eff_lt_N, Q, hQ_monic, hCharFactor, eigs, heigs_len, hQ_splits, hTrace, hFrob⟩
  dsimp only at hfull
  subst hfull
  have hdN : d_eff ≤ N := by omega
  have ha_oddZ : ((a : Int) % 2) = 1 := by omega
  rcases seidel_reduced_poly_exists (by omega : 1 ≤ d_eff) hdN ha_oddZ S Q hQ_monic hCharFactor with
    ⟨R, _, hQR⟩
  rcases splitsAs_of_compTwoSubOne (by omega : 1 ≤ d_eff) heigs_len hQ_splits hQR with
    ⟨hzlen, hRsplit, hZ1, hZ2⟩
  let zs := eigs.map (fun l => (l + 1) * invK (ofIntK 2))
  let M : Int := (a : Int) * ((N : Int) - (d_eff : Int)) + (d_eff : Int)
  have hZ1_val : ofIntK (K := K) 2 * listSumK zs = ofIntK M := by
    rw [hZ1, hTrace, ← ofIntK_ofNat, ← ofIntK_add]
  have hZ2_val : ofIntK (K := K) 4 * listSumSqK zs =
      ofIntK (((N : Int) * ((N : Int) - 1) - ((a : Int) * (a : Int)) * ((N : Int) - (d_eff : Int))) +
        2 * ((a : Int) * ((N : Int) - (d_eff : Int))) + (d_eff : Int)) := by
    rw [hZ2, hFrob, hTrace, ← ofIntK_mul, ← ofIntK_add, ← ofIntK_ofNat, ← ofIntK_add]
  have hvarK : ofNatK d_eff * listSumSqK zs = listSumK zs * listSumK zs := by
    have h4ne : ofIntK (K := K) 4 ≠ 0 := fun h0 => four_pos.2 h0.symm
    apply mul_left_cancel h4ne
    have h4eq : ofIntK (K := K) 4 = ofIntK 2 * ofIntK 2 := by rw [← ofIntK_mul]; rfl
    have hL : ofIntK (K := K) 4 * (ofNatK d_eff * listSumSqK zs) =
        ofIntK ((d_eff : Int) * (((N : Int) * ((N : Int) - 1) -
          ((a : Int) * (a : Int)) * ((N : Int) - (d_eff : Int))) +
          2 * ((a : Int) * ((N : Int) - (d_eff : Int))) + (d_eff : Int))) := by
      rw [← mul_assoc, mul_comm (ofIntK 4) (ofNatK d_eff), mul_assoc, hZ2_val,
          ← ofIntK_ofNat, ← ofIntK_mul]
    have hR : ofIntK (K := K) 4 * (listSumK zs * listSumK zs) = ofIntK (M * M) := by
      rw [h4eq, ofIntK_mul, ← hZ1_val]
      let A := ofIntK (K := K) 2
      let B := listSumK zs
      show (A * A) * (B * B) = (A * B) * (A * B)
      rw [mul_assoc, ← mul_assoc A B B, mul_comm A B, mul_assoc B, ← mul_assoc, mul_comm B A]
    rw [hL, hR, hvar0]
  have hdvd : ((2 * d_eff : Nat) : Int) ∣ M :=
    zero_variance_integrality hd hzlen hRsplit hZ1_val hvarK
  exact hndvd hdvd

/-! ## 5. All 7 Concrete `α = 1/7` (`d ≤ 43`) + Bonus `d = 44` Kernel-Checked Exclusions -/

/-- `d = 20`: `N_{1/7}(20) ≤ 32` (rules out `N = 33`; `rel(19) = 30 < 33`, `k = 2`, `4(W2 - W1) = -9 < -1`). -/
theorem no_equiangular_1_7_d20_N33 : EquiangularSeidelConfig K 7 20 33 → False :=
  no_config_of_mod2_shift (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d = 22`: `N_{1/7}(22) ≤ 38` (rules out `N = 39`; `rel(21) = 36 < 39`, `k = 3`, `4(W2 - W1) = -9 < -1`). -/
theorem no_equiangular_1_7_d22_N39 : EquiangularSeidelConfig K 7 22 39 → False :=
  no_config_of_mod2_shift (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d = 24`: `N_{1/7}(24) ≤ 45` (rules out `N = 46`; `rel(23) = 42 < 46`, `k = 3`, `4(W2 - W1) = -16 < -1`). -/
theorem no_equiangular_1_7_d24_N46 : EquiangularSeidelConfig K 7 24 46 → False :=
  no_config_of_mod2_shift (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d = 26`: `N_{1/7}(26) ≤ 53` (rules out `N = 54`; `rel(25) = 50 < 54`, `k = 4`, `4(W2 - W1) = -8 < -1`). -/
theorem no_equiangular_1_7_d26_N54 : EquiangularSeidelConfig K 7 26 54 → False :=
  no_config_of_mod2_shift (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d = 33`: `N_{1/7}(33) ≤ 98` (rules out `N = 99`; `rel(32) = 90 < 99`, zero variance `Z_1/d = 15/2 ∉ Z`). -/
theorem no_equiangular_1_7_d33_N99 : EquiangularSeidelConfig K 7 33 99 → False :=
  no_config_of_zero_variance (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

/-- `d = 39`: `N_{1/7}(39) ≤ 186` (rules out `N = 187`; `rel(38) = 165 < 187`, `k = 13`, `4(W2 - W1) = -17 < -1`). -/
theorem no_equiangular_1_7_d39_N187 : EquiangularSeidelConfig K 7 39 187 → False :=
  no_config_of_mod2_shift (k := 13) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d = 40`: `N_{1/7}(40) ≤ 212` (rules out `N = 213`; `rel(39) = 187 < 213`, `k = 15`, `4(W2 - W1) = -21 < -1`). -/
theorem no_equiangular_1_7_d40_N213 : EquiangularSeidelConfig K 7 40 213 → False :=
  no_config_of_mod2_shift (k := 15) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Bonus (`d > 43`): `d = 44`, `N_{1/7}(44) ≤ 421` (rules out `N = 422`; `rel(43) = 344 < 422`, `k = 30`, `4(W2 - W1) = -24 < -1`). -/
theorem no_equiangular_1_7_d44_N422 : EquiangularSeidelConfig K 7 44 422 → False :=
  no_config_of_mod2_shift (k := 30) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Bundled Master Theorem for all 7 tightened `α = 1/7` dimensions with `d ≤ 43`. -/
theorem all_seven_equiangular_1_7_bounds :
    (EquiangularSeidelConfig K 7 20 33 → False) ∧
    (EquiangularSeidelConfig K 7 22 39 → False) ∧
    (EquiangularSeidelConfig K 7 24 46 → False) ∧
    (EquiangularSeidelConfig K 7 26 54 → False) ∧
    (EquiangularSeidelConfig K 7 33 99 → False) ∧
    (EquiangularSeidelConfig K 7 39 187 → False) ∧
    (EquiangularSeidelConfig K 7 40 213 → False) :=
  ⟨no_equiangular_1_7_d20_N33,
   no_equiangular_1_7_d22_N39,
   no_equiangular_1_7_d24_N46,
   no_equiangular_1_7_d26_N54,
   no_equiangular_1_7_d33_N99,
   no_equiangular_1_7_d39_N187,
   no_equiangular_1_7_d40_N213⟩

/-- Literature Sanity Benchmark (`α = 1/5`): `N_{1/5}(17) ≤ 50` (zero variance `z = 11/2 ∉ Z`). -/
theorem benchmark_equiangular_1_5_d17_N51 : EquiangularSeidelConfig K 5 17 51 → False :=
  no_config_of_zero_variance (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

end ParityEngine
end EquiangularParity
