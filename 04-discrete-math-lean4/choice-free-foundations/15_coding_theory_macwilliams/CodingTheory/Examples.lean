/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
Verified classical code families and concrete instantiations:
1. Weight-distribution grouping formula W_C(x, y) = sum_{w=0}^n A_w x^{n-w} y^w
2. Infinite family: [n, 1, n] Repetition Code (Singleton-tight & Plotkin-tight)
   and its dual [n, n-1, 2] Even-Parity Code (Singleton-tight, MacWilliams closed form)
3. [7, 4, 3] Binary Hamming Code (Perfect: achieves Hamming Sphere-Packing equality)
4. [7, 3, 4] Binary Simplex Code (Dual of Hamming [7,4,3], constant weight 4,
   Plotkin-tight, exact MacWilliams identity)
5. [8, 4, 4] Extended Hamming Code (Self-dual, W_C(x,y) = x^8 + 14 x^4 y^4 + y^8,
   exact MacWilliams self-dual invariance)
Choice-free, Init-only Lean 4.34.1.
-/

import CodingTheory.Singleton
import CodingTheory.HammingBound
import CodingTheory.GilbertVarshamov
import CodingTheory.Plotkin
import CodingTheory.MacWilliams

namespace CodingTheory

/-! ### Part 1: Weight-distribution grouping formula and parity-check kernel constructor -/

/-- Exact count `A_w` of codewords of Hamming weight `w` in `C`. -/
def weightCount {n : Nat} (C : LinearCode n) (w : Nat) : Nat :=
  (C.words.filter (fun u => decide (BWord.hammingWeight u = w))).length

private theorem sum_range_ite_eq_int (m k : Nat) (hk : k < m) (v : Int) :
    ((List.range m).map (fun w => if k = w then v else 0)).sum = v := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Int.add_zero]
    by_cases hkm : k = m
    · subst hkm
      simp only [↓reduceIte]
      have hzero : ((List.range k).map (fun w => if k = w then v else 0)).sum =
          ((List.range k).map (fun _ => (0 : Int))).sum := by
        refine sum_map_congr ?_
        intro w hw
        have hlt : w < k := List.mem_range.mp hw
        have hne : k ≠ w := by omega
        simp [hne]
      rw [hzero, sum_map_const_int, Int.mul_zero, Int.zero_add]
    · have hlt : k < m := by omega
      simp only [hkm, ↓reduceIte, Int.add_zero]
      exact ih hlt

private theorem weightCount_mul_eq_sum {n : Nat} (C : LinearCode n) (w : Nat) (c : Int) :
    (weightCount C w : Int) * c =
      (C.words.map (fun u => if BWord.hammingWeight u = w then c else 0)).sum := by
  unfold weightCount
  have h1 : ∀ l : List (BWord n),
      ((l.filter (fun u => decide (BWord.hammingWeight u = w))).length : Int) * c =
      (l.map (fun u => if BWord.hammingWeight u = w then c else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h : BWord.hammingWeight u = w
      · simp only [h, decide_true, ↓reduceIte, List.length_cons]
        rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, ih, Int.add_comm]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Int.zero_add, ih]
  exact h1 C.words

/-- **Weight-Distribution Grouping Formula**:
`W_C(x, y) = ∑_{w=0}^n A_w * x^{n - w} * y^w` for every `n`, every `C : LinearCode n`, and all `x, y : Int`. -/
theorem weightEnum_eq_weightCount_sum {n : Nat} (C : LinearCode n) (x y : Int) :
    weightEnum C x y =
      ((List.range (n + 1)).map (fun w =>
        (weightCount C w : Int) * (x ^ (n - w) * y ^ w))).sum := by
  have hstep :
      ((List.range (n + 1)).map (fun w =>
        (weightCount C w : Int) * (x ^ (n - w) * y ^ w))).sum =
      ((List.range (n + 1)).map (fun w =>
        (C.words.map (fun u =>
          if BWord.hammingWeight u = w then x ^ (n - w) * y ^ w else 0)).sum)).sum := by
    refine sum_map_congr ?_
    intro w _
    exact weightCount_mul_eq_sum C w (x ^ (n - w) * y ^ w)
  rw [hstep, sum_map_swap_int]
  unfold weightEnum
  refine sum_map_congr ?_
  intro u _
  have hcongr :
      ((List.range (n + 1)).map (fun w =>
        if BWord.hammingWeight u = w then x ^ (n - w) * y ^ w else 0)).sum =
      ((List.range (n + 1)).map (fun w =>
        if BWord.hammingWeight u = w then x ^ (n - BWord.hammingWeight u) * y ^ BWord.hammingWeight u else 0)).sum := by
    refine sum_map_congr ?_
    intro w _
    by_cases h : BWord.hammingWeight u = w
    · rw [h]
    · simp [h]
  rw [hcongr]
  have hlt : BWord.hammingWeight u < n + 1 := Nat.lt_succ_of_le (BWord.hammingWeight_le u)
  exact (sum_range_ite_eq_int (n + 1) (BWord.hammingWeight u) hlt _).symm

/-- Construct a binary linear code as the kernel of a list of parity-check rows `H`. -/
def kernelCode {n : Nat} (rows : List (BWord n)) : LinearCode n where
  words := (BWord.allBWords n).filter (fun v => rows.all (fun r => !(BWord.dotBit r v)))
  nodup := (BWord.allBWords_nodup n).filter _
  zero_mem := by
    refine List.mem_filter.mpr ⟨BWord.allBWords_mem _, ?_⟩
    rw [List.all_eq_true]
    intro r _
    rw [BWord.dotBit_zero_right]
    rfl
  add_mem := by
    intro v1 v2 hv1 hv2
    have h1 := List.all_eq_true.mp (List.mem_filter.mp hv1).2
    have h2 := List.all_eq_true.mp (List.mem_filter.mp hv2).2
    refine List.mem_filter.mpr ⟨BWord.allBWords_mem _, ?_⟩
    rw [List.all_eq_true]
    intro r hr
    have hr1 : BWord.dotBit r v1 = false := by
      have h := h1 r hr
      cases hb : BWord.dotBit r v1 <;> simp [hb] at h ⊢
    have hr2 : BWord.dotBit r v2 = false := by
      have h := h2 r hr
      cases hb : BWord.dotBit r v2 <;> simp [hb] at h ⊢
    rw [BWord.dotBit_xor_right, hr1, hr2]
    rfl

/-! ### Part 2: Infinite MDS Family — Repetition `[n, 1, n]` and Dual Even-Parity `[n, n-1, 2]` -/

theorem onesWord_ne_zeroWord {n : Nat} (hn : 1 ≤ n) :
    BWord.onesWord n ≠ BWord.zeroWord n := by
  cases n with
  | zero => omega
  | succ k =>
    intro h
    cases h

/-- The `[n, 1, n]` binary repetition code `{0^n, 1^n}` for all `n ≥ 1`. -/
def repetitionCode (n : Nat) (hn : 1 ≤ n) : LinearCode n where
  words := [BWord.zeroWord n, BWord.onesWord n]
  nodup := by
    have hne : BWord.zeroWord n ≠ BWord.onesWord n := fun h => onesWord_ne_zeroWord hn h.symm
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_nil⟩⟩
    · intro h
      exact hne (List.mem_singleton.mp h)
    · exact List.not_mem_nil
  zero_mem := List.Mem.head _
  add_mem := by
    intro u v hu hv
    cases hu with
    | head =>
      rw [BWord.xorWord_zero_left]; exact hv
    | tail _ hu' =>
      cases hu' with
      | head =>
        cases hv with
        | head =>
          rw [BWord.xorWord_zero_right]
          exact List.Mem.tail _ (List.Mem.head _)
        | tail _ hv' =>
          cases hv' with
          | head =>
            rw [BWord.xorWord_self]
            exact List.Mem.head _
          | tail _ hv'' => cases hv''
      | tail _ hu'' => cases hu''

/-- Exact weight enumerator of the `[n, 1, n]` repetition code: `W(x, y) = x^n + y^n`. -/
theorem repetitionCode_weightEnum (n : Nat) (hn : 1 ≤ n) (x y : Int) :
    weightEnum (repetitionCode n hn) x y = x ^ n + y ^ n := by
  simp only [weightEnum, repetitionCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
             BWord.hammingWeight_zero, BWord.hammingWeight_ones, Nat.sub_zero, Nat.sub_self,
             Int.add_zero]
  rw [Int.pow_zero, Int.pow_zero, Int.mul_one, Int.one_mul]

/-- The `[n, 1, n]` repetition code achieves BOTH Singleton equality `|C| = 2^(n - n + 1)`
and Plotkin equality `|C| * (2n - n) = 2n` for all `n ≥ 1`. -/
theorem repetitionCode_singleton_plotkin_tight (n : Nat) (hn : 1 ≤ n) :
    (repetitionCode n hn).words.length = 2 ^ (n - n + 1) ∧
    (repetitionCode n hn).words.length * (2 * n - n) = 2 * n ∧
    Word.HasMinDist ((repetitionCode n hn).words.map BWord.toWord2) n := by
  refine ⟨?_, ?_, ?_⟩
  · simp [repetitionCode]
  · simp only [repetitionCode, List.length_cons, List.length_nil]
    omega
  · refine linearCode_hasMinDist (repetitionCode n hn) ?_
    intro u hu hne
    cases hu with
    | head => exact absurd rfl hne
    | tail _ hu' =>
      cases hu' with
      | head => rw [BWord.hammingWeight_ones]; exact Nat.le_refl n
      | tail _ hu'' => cases hu''

/-- The `[n, n-1, 2]` binary even-parity code `dualCode (repetitionCode n hn)` for all `n ≥ 1`. -/
def evenParityCode (n : Nat) (hn : 1 ≤ n) : LinearCode n :=
  dualCode (repetitionCode n hn)

/-- Exact MacWilliams closed form and Singleton-tight cardinality `|C| = 2^(n-1)`
for the `[n, n-1, 2]` even-parity code for all `n ≥ 1`. -/
theorem evenParityCode_macwilliams_and_card (n : Nat) (hn : 1 ≤ n) (x y : Int) :
    2 * weightEnum (evenParityCode n hn) x y = (x + y) ^ n + (x - y) ^ n ∧
    (evenParityCode n hn).words.length = 2 ^ (n - 1) := by
  constructor
  · have hmw := macwilliams_identity_all_n (repetitionCode n hn) x y
    rw [repetitionCode_weightEnum] at hmw
    simpa [evenParityCode, repetitionCode] using hmw
  · have hcard := linear_code_dual_card_mul (repetitionCode n hn)
    have hrep : (repetitionCode n hn).words.length = 2 := rfl
    rw [hrep] at hcard
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ k => rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hcard
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcard

/-! ### Part 3: Concrete Benchmark Codes — `[7,4,3]` Hamming, `[7,3,4]` Simplex, `[8,4,4]` Extended Hamming -/

/-- Helper to construct a `BWord 7` from 7 Booleans. -/
def mkB7 (b0 b1 b2 b3 b4 b5 b6 : Bool) : BWord 7 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 .nil))))))

/-- Helper to construct a `BWord 8` from 8 Booleans. -/
def mkB8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BWord 8 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 .nil)))))))

/-- Parity-check matrix rows for the standard `[7, 4, 3]` binary Hamming code
(columns 1..7 in binary). -/
def hammingH : List (BWord 7) :=
  [ mkB7 true  false true  false true  false true,
    mkB7 false true  true  false false true  true,
    mkB7 false false false true  true  true  true ]

/-- The `[7, 4, 3]` binary Hamming linear code. -/
def hamming743 : LinearCode 7 := kernelCode hammingH

/-- The `[7, 3, 4]` binary Simplex code, defined directly as the orthogonal dual of `hamming743`. -/
def simplex734 : LinearCode 7 := dualCode hamming743

/-- Parity-check matrix rows for the `[8, 4, 4]` Extended Hamming code (`RM(1,3)`). -/
def extHammingH : List (BWord 8) :=
  [ mkB8 true  true  true  true  true  true  true  true,
    mkB8 false true  false true  false true  false true,
    mkB8 false false true  true  false false true  true,
    mkB8 false false false false true  true  true  true ]

/-- The `[8, 4, 4]` Extended Hamming self-dual binary linear code. -/
def extHamming844 : LinearCode 8 := kernelCode extHammingH

/-- **Verified `[7, 4, 3]` Hamming Code Properties**:
cardinality `16`, minimum distance `≥ 3`, and **Hamming Sphere-Packing Perfection**
(`16 * V_2(7, 1) = 2^7 = 128`). -/
theorem hamming743_params_and_perfect :
    hamming743.words.length = 16 ∧
    Word.HasMinDist (hamming743.words.map BWord.toWord2) 3 ∧
    hamming743.words.length * ballVolume 2 7 1 = 2 ^ 7 := by
  refine ⟨rfl, ?_, rfl⟩
  refine linearCode_hasMinDist hamming743 ?_
  have hall : hamming743.words.all
      (fun u => decide (u = BWord.zeroWord 7) || decide (3 ≤ BWord.hammingWeight u)) = true := rfl
  intro u hu hne
  have h := List.all_eq_true.mp hall u hu
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  cases h with
  | inl heq => exact absurd heq hne
  | inr hwt => exact hwt

/-- **Exact Weight Enumerator of `[7, 4, 3]` Hamming Code (all `x, y : Int`)**:
`W_{Hamming[7,4,3]}(x, y) = x^7 + 7 x^4 y^3 + 7 x^3 y^4 + y^7`. -/
theorem hamming743_weightEnum (x y : Int) :
    weightEnum hamming743 x y = x ^ 7 + 7 * (x ^ 4 * y ^ 3) + 7 * (x ^ 3 * y ^ 4) + y ^ 7 := by
  rw [weightEnum_eq_weightCount_sum]
  have h0 : weightCount hamming743 0 = 1 := rfl
  have h1 : weightCount hamming743 1 = 0 := rfl
  have h2 : weightCount hamming743 2 = 0 := rfl
  have h3 : weightCount hamming743 3 = 7 := rfl
  have h4 : weightCount hamming743 4 = 7 := rfl
  have h5 : weightCount hamming743 5 = 0 := rfl
  have h6 : weightCount hamming743 6 = 0 := rfl
  have h7 : weightCount hamming743 7 = 1 := rfl
  have hrange : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
             h0, h1, h2, h3, h4, h5, h6, h7,
             Int.natCast_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
             Int.natCast_one, Int.one_mul, Int.pow_zero, Int.mul_one]
  change x ^ 7 + ((7 : Int) * (x ^ 4 * y ^ 3) + ((7 : Int) * (x ^ 3 * y ^ 4) + x ^ 0 * y ^ 7)) = _
  rw [Int.pow_zero, Int.one_mul]
  omega

/-- **Verified `[7, 3, 4]` Simplex Code Properties**:
cardinality `8`, minimum distance `≥ 4` (constant-weight 4!), and **Plotkin Bound Equality**
(`8 * (2 * 4 - 7) = 2 * 4 = 8`). -/
theorem simplex734_params_and_plotkin_tight :
    simplex734.words.length = 8 ∧
    Word.HasMinDist (simplex734.words.map BWord.toWord2) 4 ∧
    simplex734.words.length * (2 * 4 - 7) = 2 * 4 := by
  refine ⟨rfl, ?_, rfl⟩
  refine linearCode_hasMinDist simplex734 ?_
  have hall : simplex734.words.all
      (fun u => decide (u = BWord.zeroWord 7) || decide (4 ≤ BWord.hammingWeight u)) = true := rfl
  intro u hu hne
  have h := List.all_eq_true.mp hall u hu
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  cases h with
  | inl heq => exact absurd heq hne
  | inr hwt => exact hwt

/-- **Exact Weight Enumerator of `[7, 3, 4]` Simplex Code (all `x, y : Int`)**:
`W_{Simplex[7,3,4]}(x, y) = x^7 + 7 x^3 y^4`. -/
theorem simplex734_weightEnum (x y : Int) :
    weightEnum simplex734 x y = x ^ 7 + 7 * (x ^ 3 * y ^ 4) := by
  rw [weightEnum_eq_weightCount_sum]
  have h0 : weightCount simplex734 0 = 1 := rfl
  have h1 : weightCount simplex734 1 = 0 := rfl
  have h2 : weightCount simplex734 2 = 0 := rfl
  have h3 : weightCount simplex734 3 = 0 := rfl
  have h4 : weightCount simplex734 4 = 7 := rfl
  have h5 : weightCount simplex734 5 = 0 := rfl
  have h6 : weightCount simplex734 6 = 0 := rfl
  have h7 : weightCount simplex734 7 = 0 := rfl
  have hrange : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
             h0, h1, h2, h3, h4, h5, h6, h7,
             Int.natCast_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
             Int.natCast_one, Int.one_mul, Int.pow_zero, Int.mul_one]
  rfl

/-- **Exact MacWilliams Identity Instantiated on `[7,4,3]` Hamming ↔ `[7,3,4]` Simplex (all `x, y : Int`)**:
    16 * (x^7 + 7 x^3 y^4) = (x + y)^7 + 7 (x + y)^4 (x - y)^3 + 7 (x + y)^3 (x - y)^4 + (x - y)^7. -/
theorem hamming743_macwilliams_explicit (x y : Int) :
    16 * (x ^ 7 + 7 * (x ^ 3 * y ^ 4)) =
      (x + y) ^ 7 + 7 * ((x + y) ^ 4 * (x - y) ^ 3) +
      7 * ((x + y) ^ 3 * (x - y) ^ 4) + (x - y) ^ 7 := by
  have hmw := macwilliams_identity_all_n hamming743 x y
  have hlen : (hamming743.words.length : Int) = 16 := rfl
  rw [hlen, hamming743_weightEnum] at hmw
  change 16 * weightEnum simplex734 x y = _ at hmw
  rw [simplex734_weightEnum] at hmw
  exact hmw

/-- **Verified `[8, 4, 4]` Extended Hamming Code Properties**:
cardinality `16`, minimum distance `≥ 4`, and **Exact Self-Duality** (`C^perp = C`). -/
theorem extHamming844_params_and_self_dual :
    extHamming844.words.length = 16 ∧
    Word.HasMinDist (extHamming844.words.map BWord.toWord2) 4 ∧
    (∀ v : BWord 8, v ∈ (dualCode extHamming844).words ↔ v ∈ extHamming844.words) := by
  refine ⟨rfl, ?_, ?_⟩
  · refine linearCode_hasMinDist extHamming844 ?_
    have hall : extHamming844.words.all
        (fun u => decide (u = BWord.zeroWord 8) || decide (4 ≤ BWord.hammingWeight u)) = true := rfl
    intro u hu hne
    have h := List.all_eq_true.mp hall u hu
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    cases h with
    | inl heq => exact absurd heq hne
    | inr hwt => exact hwt
  · -- Self-orthogonality C ⊆ C^perp (only 16 × 16 = 256 checks) + Dimension-Duality |C| * |C^perp| = 2^8
    have hself_orth :
        extHamming844.words.all (fun u =>
          extHamming844.words.all (fun v => !(BWord.dotBit u v))) = true := rfl
    have hsub : ∀ v, v ∈ extHamming844.words → v ∈ (dualCode extHamming844).words := by
      intro v hv
      refine (mem_dualCode extHamming844 v).mpr ?_
      intro u hu
      have h1 := List.all_eq_true.mp hself_orth u hu
      have h2 := List.all_eq_true.mp h1 v hv
      cases hb : BWord.dotBit u v <;> simp [hb] at h2 ⊢
    have hcard := linear_code_dual_card_mul extHamming844
    have hlen16 : extHamming844.words.length = 16 := rfl
    rw [hlen16] at hcard
    have hdual16 : (dualCode extHamming844).words.length = 16 := by omega
    have hperm : extHamming844.words.Perm (dualCode extHamming844).words :=
      nodup_perm_of_subset_eq_length extHamming844.nodup (dualCode extHamming844).nodup
        hsub (by rw [hlen16, hdual16])
    intro v
    exact (perm_mem_iff hperm).symm

/-- **Exact Weight Enumerator of `[8, 4, 4]` Extended Hamming Code (all `x, y : Int`)**:
`W_{ExtHamming[8,4,4]}(x, y) = x^8 + 14 x^4 y^4 + y^8`. -/
theorem extHamming844_weightEnum (x y : Int) :
    weightEnum extHamming844 x y = x ^ 8 + 14 * (x ^ 4 * y ^ 4) + y ^ 8 := by
  rw [weightEnum_eq_weightCount_sum]
  have h0 : weightCount extHamming844 0 = 1 := rfl
  have h1 : weightCount extHamming844 1 = 0 := rfl
  have h2 : weightCount extHamming844 2 = 0 := rfl
  have h3 : weightCount extHamming844 3 = 0 := rfl
  have h4 : weightCount extHamming844 4 = 14 := rfl
  have h5 : weightCount extHamming844 5 = 0 := rfl
  have h6 : weightCount extHamming844 6 = 0 := rfl
  have h7 : weightCount extHamming844 7 = 0 := rfl
  have h8 : weightCount extHamming844 8 = 1 := rfl
  have hrange : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
             h0, h1, h2, h3, h4, h5, h6, h7, h8,
             Int.natCast_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
             Int.natCast_one, Int.one_mul, Int.pow_zero, Int.mul_one]
  change x ^ 8 + ((14 : Int) * (x ^ 4 * y ^ 4) + x ^ 0 * y ^ 8) = _
  rw [Int.pow_zero, Int.one_mul]
  omega

/-- **Exact MacWilliams Self-Dual Invariance on `[8, 4, 4]` Extended Hamming (all `x, y : Int`)**:
    16 * (x^8 + 14 x^4 y^4 + y^8) = (x + y)^8 + 14 (x + y)^4 (x - y)^4 + (x - y)^8. -/
theorem extHamming844_macwilliams_self_dual (x y : Int) :
    16 * (x ^ 8 + 14 * (x ^ 4 * y ^ 4) + y ^ 8) =
      (x + y) ^ 8 + 14 * ((x + y) ^ 4 * (x - y) ^ 4) + (x - y) ^ 8 := by
  have ⟨hmw, _⟩ := macwilliams_self_dual_invariance extHamming844
    extHamming844_params_and_self_dual.2.2 x y
  have hlen : (extHamming844.words.length : Int) = 16 := rfl
  rw [hlen, extHamming844_weightEnum, extHamming844_weightEnum] at hmw
  exact hmw

end CodingTheory
