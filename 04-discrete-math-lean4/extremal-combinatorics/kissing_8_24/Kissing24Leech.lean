-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Kissing8E8

namespace KissingOrderedField

/-!
# Choice-Free, Zero-Mathlib Proof that the 24D Kissing Number Is 196,560 over Every Linearly Ordered Field

Proves:
- `kissing24_le_196560_oring`: over every linearly ordered commutative ring `O : ORing R`,
  every finite unit-sphere kissing configuration in `R^24` has cardinality at most `196,560`.
- `leech24_attained_ofield`: over every linearly ordered field `F : OField K`, there exists an
  explicit 196,560-vector unit-sphere kissing configuration in `K^24` (rational Hadamard-block
  realization of the minimal vectors of the Leech lattice `Λ₂₄` via the extended binary Golay
  code `G₂₄`, requiring zero square roots).
- `kissing24_eq_196560_ofield`: exact 24D kissing number `τ(24) = 196,560` over every `OField K`.

Zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/

-- ============================================================================
-- Section 1: Exact Degree-10 Odlyzko–Sloane / Levenshtein Polynomial for d = 24
-- ============================================================================

/-- Scaled degree-10 Delsarte polynomial for `d = 24`:
    `F₂₄(t) = 55293227458560000 · (t + 1) · (2t + 1)² · (4t + 1)² · t² · (4t - 1)² · (2t - 1)`. -/
def polyF24 {R : Type} (C : CRing R) (t : R) : R :=
  let t2p1 := C.add (C.rZMul 2 t) C.one
  let t4p1 := C.add (C.rZMul 4 t) C.one
  let t4m1 := C.sub (C.rZMul 4 t) C.one
  let t2m1 := C.sub (C.rZMul 2 t) C.one
  C.rNMul 55293227458560000
    (C.mul (C.add t C.one)
      (C.mul (C.mul t2p1 t2p1)
        (C.mul (C.mul t4p1 t4p1)
          (C.mul (C.mul t t)
            (C.mul (C.mul t4m1 t4m1) t2m1)))))

/-- `UPoly` representation of `polyF24`. -/
def polyF24UPoly : UPoly :=
  UPoly.scale 55293227458560000
    (UPoly.mul [1, 1]
      (UPoly.mul (UPoly.mul [1, 2] [1, 2])
        (UPoly.mul (UPoly.mul [1, 4] [1, 4])
          (UPoly.mul (UPoly.mul [0, 1] [0, 1])
            (UPoly.mul (UPoly.mul [-1, 4] [-1, 4]) [-1, 2])))))

/-- Exact positive integer Gegenbauer coefficients of `polyF24` in the `gegenQ 24` basis. -/
def coeffsF24 : List Nat :=
  [1139283532800000, 27342804787200000, 4791692505600000, 377899603200000,
   13432422780000, 303436627200, 3801407400, 33825600, 171000, 600, 1]

theorem eval_polyF24UPoly {R : Type} (C : CRing R) (t : R) :
    UPoly.eval C polyF24UPoly t = polyF24 C t := by
  unfold polyF24UPoly polyF24
  simp only [UPoly.eval_scale, UPoly.eval_mul, UPoly.eval,
             C.ofInt_zero, C.ofInt_one, C.mul_zero, C.add_zero, C.zero_add, C.mul_one]
  have h2t : C.mul t (C.ofInt 2) = C.rZMul 2 t := by rw [C.mul_comm, C.ofInt_mul]
  have h4t : C.mul t (C.ofInt 4) = C.rZMul 4 t := by rw [C.mul_comm, C.ofInt_mul]
  have h2p1 : C.add C.one (C.mul t (C.ofInt 2)) = C.add (C.rZMul 2 t) C.one := by rw [h2t, C.add_comm]
  have h4p1 : C.add C.one (C.mul t (C.ofInt 4)) = C.add (C.rZMul 4 t) C.one := by rw [h4t, C.add_comm]
  have h4m1 : C.add (C.ofInt (-1)) (C.mul t (C.ofInt 4)) = C.sub (C.rZMul 4 t) C.one := by
    rw [h4t, C.ofInt_neg, C.ofInt_one, C.add_comm]; rfl
  have h2m1 : C.add (C.ofInt (-1)) (C.mul t (C.ofInt 2)) = C.sub (C.rZMul 2 t) C.one := by
    rw [h2t, C.ofInt_neg, C.ofInt_one, C.add_comm]; rfl
  have ht1 : C.add C.one t = C.add t C.one := C.add_comm _ _
  rw [ht1, h2p1, h4p1, h4m1, h2m1]; rfl

theorem polyF24_trim_eq : UPoly.trim polyF24UPoly = UPoly.trim (gegenSumPoly 24 coeffsF24) := by
  decide +kernel

theorem polyF24_gegenQ_expansion {R : Type} (C : CRing R) (t : R) :
    polyF24 C t = gegenSum C 24 coeffsF24 t := by
  rw [← eval_polyF24UPoly, ← eval_gegenSumPoly]
  exact UPoly.eval_eq_of_trim_eq C polyF24_trim_eq t

theorem polyF24_diag {R : Type} (C : CRing R) :
    polyF24 C C.one = C.rNMul (1139283532800000 * 196560) C.one := by
  unfold polyF24
  dsimp only
  have h1p1 : C.add C.one C.one = C.ofInt 2 := by rw [← C.ofInt_one, ← C.ofInt_add]; rfl
  have h2p1 : C.add (C.rZMul 2 C.one) C.one = C.ofInt 3 := by
    show C.add (C.ofInt 2) C.one = C.ofInt 3
    rw [← C.ofInt_one, ← C.ofInt_add]; rfl
  have h4p1 : C.add (C.rZMul 4 C.one) C.one = C.ofInt 5 := by
    show C.add (C.ofInt 4) C.one = C.ofInt 5
    rw [← C.ofInt_one, ← C.ofInt_add]; rfl
  have h4m1 : C.sub (C.rZMul 4 C.one) C.one = C.ofInt 3 := by
    show C.add (C.ofInt 4) (C.neg C.one) = C.ofInt 3
    rw [← C.ofInt_one, ← C.ofInt_neg, ← C.ofInt_add]; rfl
  have h2m1 : C.sub (C.rZMul 2 C.one) C.one = C.ofInt 1 := by
    show C.add (C.ofInt 2) (C.neg C.one) = C.ofInt 1
    rw [← C.ofInt_one, ← C.ofInt_neg, ← C.ofInt_add]; rfl
  rw [h1p1, h2p1, h4p1, h4m1, h2m1, C.mul_one, ← C.ofInt_one,
      C.ofInt_mul_ofInt, C.ofInt_mul_ofInt, C.ofInt_mul_ofInt, C.ofInt_mul_ofInt,
      C.ofInt_mul_ofInt, C.ofInt_mul_ofInt, C.ofInt_mul_ofInt]
  have h4050 : C.ofInt (2 * (3 * 3 * (5 * 5 * (1 * (3 * 3 * 1))))) = C.rNMul 4050 C.one := rfl
  rw [h4050, C.ofInt_one, ← C.rNMul_mul_left]

theorem polyF24_nonpos_oring {R : Type} (O : ORing R) (t : R)
    (hlo : O.le O.zero (O.add t O.one))
    (hhi : O.le (O.toCRing.rZMul 2 t) O.one) :
    O.le (polyF24 O.toCRing t) O.zero := by
  unfold polyF24
  dsimp only
  have hs1 := O.sq_nonneg (O.add (O.toCRing.rZMul 2 t) O.one)
  have hs2 := O.sq_nonneg (O.add (O.toCRing.rZMul 4 t) O.one)
  have hs3 := O.sq_nonneg t
  have hs4 := O.sq_nonneg (O.toCRing.sub (O.toCRing.rZMul 4 t) O.one)
  have hle0 := O.sub_nonpos_of_le hhi
  have hp1 := O.mul_nonpos_of_nonneg_of_nonpos hs4 hle0
  have hp2 := O.mul_nonpos_of_nonneg_of_nonpos hs3 hp1
  have hp3 := O.mul_nonpos_of_nonneg_of_nonpos hs2 hp2
  have hp4 := O.mul_nonpos_of_nonneg_of_nonpos hs1 hp3
  have hp5 := O.mul_nonpos_of_nonneg_of_nonpos hlo hp4
  have hsc := O.rNMul_le_rNMul_left 55293227458560000 hp5
  rw [O.toCRing.rNMul_of_zero] at hsc
  exact hsc

/-- **Theorem (`kissing24_le_196560_oring`):** Over every linearly ordered commutative ring `O : ORing R`,
    every finite unit-sphere kissing configuration in `R^24` has at most `196,560` vectors. -/
theorem kissing24_le_196560_oring {R : Type} (O : ORing R)
    (X : List (Fin 24 → R)) (hK : IsUnitKissingRing 24 O X) :
    X.length ≤ 196560 :=
  delsarte_upper_bound_oring O 24 (by decide) 1139283532800000 196560 (by decide)
    [27342804787200000, 4791692505600000, 377899603200000,
     13432422780000, 303436627200, 3801407400, 33825600, 171000, 600, 1]
    (polyF24 O.toCRing)
    (polyF24_gegenQ_expansion O.toCRing)
    (polyF24_diag O.toCRing)
    (polyF24_nonpos_oring O)
    X hK

/-- Field-level upper bound `τ(24) ≤ 196,560` over every linearly ordered field `F : OField K`. -/
theorem kissing24_le_196560_ofield {K : Type} (F : OField K)
    (X : List (Fin 24 → K)) (hK : IsUnitKissing 24 F X) :
    X.length ≤ 196560 :=
  kissing24_le_196560_oring F.toORing X hK

/-- Concrete ordered-ring instantiation at `Int` (`intORing`). -/
theorem kissing24_le_196560_int (X : List (Fin 24 → Int)) (hK : IsUnitKissingRing 24 intORing X) :
    X.length ≤ 196560 :=
  kissing24_le_196560_oring intORing X hK

-- ============================================================================
-- Section 2: Extended Binary Golay Code `G₂₄` (Self-Dual `[24, 12, 8]`)
-- ============================================================================

/-- Number of set bits of `x` strictly below `n`. -/
def popcountN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x.testBit n then 1 else 0) + popcountN n x

/-- 24-bit Hamming weight. -/
def popcount24 (x : Nat) : Nat := popcountN 24 x

theorem popcountN_xor_and_mod2 (n a b r : Nat) :
    popcountN n ((a ^^^ b) &&& r) % 2 = (popcountN n (a &&& r) + popcountN n (b &&& r)) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [popcountN, Nat.testBit_and, Nat.testBit_xor]
    cases a.testBit n <;> cases b.testBit n <;> cases r.testBit n <;> simp <;> omega

theorem popcountN_le (n x : Nat) : popcountN n x ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [popcountN]
    cases x.testBit n <;> simp <;> omega

theorem popcountN_eq_zero_iff (n x : Nat) :
    popcountN n x = 0 ↔ ∀ i, i < n → x.testBit i = false := by
  induction n with
  | zero => simp [popcountN]
  | succ n ih =>
    simp only [popcountN]
    constructor
    · intro h i hi
      cases hb : x.testBit n <;> simp [hb] at h
      by_cases hin : i = n
      · rw [hin]; exact hb
      · exact ih.mp h i (by omega)
    · intro h
      have hn := h n (Nat.lt_succ_self n)
      simp only [hn, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))

/-- Fast 4-bit nibble popcount for kernel reduction speed. -/
def pop4 (n : Nat) : Nat :=
  match n with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4

/-- Fast 24-bit popcount via six 4-bit nibbles. -/
def pop24Fast (x : Nat) : Nat :=
  pop4 (x &&& 15) + pop4 ((x >>> 4) &&& 15) + pop4 ((x >>> 8) &&& 15) +
  pop4 ((x >>> 12) &&& 15) + pop4 ((x >>> 16) &&& 15) + pop4 ((x >>> 20) &&& 15)

private theorem pop4_eq_popcountN (n : Nat) (hn : n < 16) : pop4 n = popcountN 4 n := by
  have hall : (List.range 16).all (fun k => pop4 k == popcountN 4 k) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall n (List.mem_range.mpr hn))

private theorem popcountN_add (a b x : Nat) :
    popcountN (a + b) x = popcountN a x + popcountN b (x >>> a) := by
  induction b with
  | zero => simp [popcountN]
  | succ b ih =>
    rw [Nat.add_succ, popcountN, popcountN, ih, Nat.testBit_shiftRight]
    omega

/-- Choice-free `Nat` BEq reflexivity. -/
private theorem nat_beq_self (n : Nat) : (n == n) = true := decide_eq_true rfl

/-- Choice-free `Nat` BEq false from inequality. -/
private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd (of_decide_eq_true hb) h

/-- Choice-free `Nat` BEq true from equality. -/
private theorem nat_beq_true {a b : Nat} (h : a = b) : (a == b) = true := by
  rw [h]; exact decide_eq_true rfl

/-- Choice-free `Int` BEq false from inequality. -/
private theorem int_beq_false {a b : Int} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd (of_decide_eq_true hb) h

/-- Choice-free `Int` BEq true from equality. -/
private theorem int_beq_true {a b : Int} (h : a = b) : (a == b) = true := by
  rw [h]; exact decide_eq_true rfl

/-- Choice-free `testBit` on `15` for `i < 4`. -/
private theorem testBit_15 {i : Nat} (hi : i < 4) : (15 : Nat).testBit i = true := by
  have hall : (List.range 4).all (fun k => (15 : Nat).testBit k) = true := by decide +kernel
  exact List.all_eq_true.mp hall i (List.mem_range.mpr hi)

/-- Choice-free `testBit` on `4095` for `i < 12`. -/
private theorem testBit_4095 {i : Nat} (hi : i < 12) : (4095 : Nat).testBit i = true := by
  have hall : (List.range 12).all (fun k => (4095 : Nat).testBit k) = true := by decide +kernel
  exact List.all_eq_true.mp hall i (List.mem_range.mpr hi)

private theorem popcountN_and15 (x : Nat) : popcountN 4 (x &&& 15) = popcountN 4 x := by
  have hbit : ∀ i, i < 4 → (x &&& 15).testBit i = x.testBit i := by
    intro i hi
    rw [Nat.testBit_and, testBit_15 hi, Bool.and_true]
  simp only [popcountN, hbit 3 (by decide), hbit 2 (by decide), hbit 1 (by decide), hbit 0 (by decide)]

/-- Monotonicity of powers of `2`. -/
private theorem two_pow_le_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

/-- Sum of a constant integer over `Fin n`. -/
private theorem intSum_const (n : Nat) (c : Int) :
    intSum (fun (_ : Fin n) => c) = (n : Int) * c := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih]
    have h1 : ((n + 1 : Nat) : Int) * c = (n : Int) * c + c := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem pop24Fast_eq_popcount24 (x : Nat) : pop24Fast x = popcount24 x := by
  have h15 : ∀ y : Nat, y &&& 15 < 16 := fun y => by
    have : y &&& 15 ≤ 15 := Nat.and_le_right; omega
  have h4 : ∀ y : Nat, pop4 (y &&& 15) = popcountN 4 y := fun y => by
    rw [pop4_eq_popcountN _ (h15 y), popcountN_and15]
  unfold pop24Fast popcount24
  rw [h4 x, h4 (x >>> 4), h4 (x >>> 8), h4 (x >>> 12), h4 (x >>> 16), h4 (x >>> 20)]
  have s1 : popcountN 8 x = popcountN 4 x + popcountN 4 (x >>> 4) := popcountN_add 4 4 x
  have s2 : popcountN 12 x = popcountN 8 x + popcountN 4 (x >>> 8) := popcountN_add 8 4 x
  have s3 : popcountN 16 x = popcountN 12 x + popcountN 4 (x >>> 12) := popcountN_add 12 4 x
  have s4 : popcountN 20 x = popcountN 16 x + popcountN 4 (x >>> 16) := popcountN_add 16 4 x
  have s5 : popcountN 24 x = popcountN 20 x + popcountN 4 (x >>> 20) := popcountN_add 20 4 x
  omega

/-- The 12 rows of the self-dual generator/parity-check matrix `[I₁₂ | B]` of `G₂₄`. -/
def golayRow : Nat → Nat
  | 0 => 16769025 | 1 => 4681730  | 2 => 9359364  | 3 => 1945608
  | 4 => 3887120  | 5 => 7770144  | 6 => 15536192 | 7 => 14299264
  | 8 => 11825408 | 9 => 6877696  | 10 => 13751296 | 11 => 10729472
  | _ => 0

def golayGenRows : List Nat :=
  [16769025, 4681730, 9359364, 1945608, 3887120, 7770144,
   15536192, 14299264, 11825408, 6877696, 13751296, 10729472]

/-- Columns of `B` (giving `B^T B = I₁₂`, i.e., `⊕_{r ∈ B_cols[j]} row_r` has high bits `2^j`). -/
def golayBCols : List Nat :=
  [4094, 2955, 1815, 3629, 3163, 2231, 367, 733, 1465, 2929, 1763, 3525]

/-- Linear encoder over the lowest `k` generator rows (`k ≤ 12`). -/
def golayEncodeK : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => golayEncodeK k m ^^^ (if m.testBit k then golayRow k else 0)

/-- Full 12-bit linear encoder `m ∈ [0, 4096) ↦ G₂₄(m) < 2^24`. -/
def golayEncode (m : Nat) : Nat := golayEncodeK 12 m

/-- Parity-check membership predicate for the self-dual extended binary Golay code `G₂₄`. -/
def inGolay (c : Nat) : Prop :=
  c < 16777216 ∧ ∀ r ∈ golayGenRows, popcount24 (c &&& r) % 2 = 0

theorem nat_xor_lt_pow2 {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ^^^ b < 2 ^ k := Nat.xor_lt_two_pow ha hb

theorem inGolay_zero : inGolay 0 := by
  refine ⟨by decide, ?_⟩
  intro r _
  have h0 : 0 &&& r = 0 := Nat.zero_and r
  rw [h0]; decide

theorem inGolay_allOnes : inGolay 16777215 := by
  refine ⟨by decide, ?_⟩
  have hall : golayGenRows.all (fun r => pop24Fast (16777215 &&& r) % 2 == 0) = true := by decide +kernel
  intro r hr
  rw [← pop24Fast_eq_popcount24]
  exact beq_iff_eq.mp (List.all_eq_true.mp hall r hr)

theorem inGolay_xor {a b : Nat} (ha : inGolay a) (hb : inGolay b) :
    inGolay (a ^^^ b) := by
  refine ⟨nat_xor_lt_pow2 (k := 24) ha.1 hb.1, ?_⟩
  intro r hr
  have ha' := ha.2 r hr
  have hb' := hb.2 r hr
  unfold popcount24 at ha' hb' ⊢
  rw [popcountN_xor_and_mod2]
  omega

/-- All 12 generator rows belong to `G₂₄` (self-duality `G G^T = 0 mod 2`, only 144 checks!). -/
private theorem golayRow_inGolay (k : Nat) (hk : k < 12) : inGolay (golayRow k) := by
  have hchk : (List.range 12).all (fun i =>
      let row := golayRow i
      row < 16777216 && golayGenRows.all (fun r => pop24Fast (row &&& r) % 2 == 0)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hchk k (List.mem_range.mpr hk)
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun r hr => ?_⟩
  rw [← pop24Fast_eq_popcount24]
  exact beq_iff_eq.mp (List.all_eq_true.mp h.2 r hr)

theorem golayEncodeK_inGolay (k : Nat) (hk : k ≤ 12) (m : Nat) : inGolay (golayEncodeK k m) := by
  induction k with
  | zero => exact inGolay_zero
  | succ k ih =>
    unfold golayEncodeK
    cases m.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
      exact ih (by omega)
    · simp only [↓reduceIte]
      exact inGolay_xor (ih (by omega)) (golayRow_inGolay k (by omega))

theorem golayEncode_inGolay (m : Nat) : inGolay (golayEncode m) :=
  golayEncodeK_inGolay 12 (Nat.le_refl 12) m

/-- Low 12 bits of `golayRow k` equal `2^k` (the `I₁₂` block). -/
private theorem golayRow_low12 (k : Nat) (hk : k < 12) : golayRow k &&& 4095 = 2 ^ k := by
  have hchk : (List.range 12).all (fun i => (golayRow i &&& 4095) == 2 ^ i) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hchk k (List.mem_range.mpr hk))

theorem golayEncode_low12 (m : Nat) (hm : m < 4096) : golayEncode m &&& 4095 = m := by
  have hbit_row : ∀ (k i : Nat), k < 12 → i < 12 → (golayRow k).testBit i = (k == i) := by
    intro k i hk hi
    have hlow := golayRow_low12 k hk
    have h1 := congrArg (fun x => x.testBit i) hlow
    rw [Nat.testBit_and, Nat.testBit_two_pow, testBit_4095 hi, Bool.and_true] at h1
    rw [h1]
    by_cases hki : k = i
    · rw [decide_eq_true hki, nat_beq_true hki]
    · rw [decide_eq_false hki, nat_beq_false hki]
  have hgo : ∀ (k i : Nat), k ≤ 12 → i < 12 →
      (golayEncodeK k m).testBit i = if i < k then m.testBit i else false := by
    intro k i hk hi
    induction k with
    | zero => simp [golayEncodeK]
    | succ k ih =>
      simp only [golayEncodeK, Nat.testBit_xor, ih (by omega)]
      by_cases hik : i = k
      · subst hik
        have hlt1 : ¬ (i < i) := Nat.lt_irrefl i
        have hlt2 : i < i + 1 := Nat.lt_succ_self i
        simp only [hlt1, hlt2, ↓reduceIte, Bool.false_bne]
        cases hm_i : m.testBit i
        · simp
        · simp only [↓reduceIte, hbit_row i i (by omega) hi]; exact nat_beq_self i
      · have hrow0 : (if m.testBit k then golayRow k else 0).testBit i = false := by
          cases m.testBit k
          · simp
          · simp only [↓reduceIte, hbit_row k i (by omega) hi]
            exact nat_beq_false (Ne.symm hik)
        rw [hrow0, Bool.xor_false]
        by_cases hc : i < k
        · have hc' : i < k + 1 := Nat.lt_succ_of_lt hc
          simp only [hc, hc', ↓reduceIte]
        · have hc' : ¬ (i < k + 1) := fun h => hc (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hik)
          simp only [hc, hc', ↓reduceIte]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 12
  · rw [testBit_4095 hi, Bool.and_true, golayEncode, hgo 12 i (Nat.le_refl 12) hi]
    simp only [hi, ↓reduceIte]
  · have hpow : 4096 ≤ 2 ^ i := two_pow_le_of_le (a := 12) (by omega)
    have h4095 : (4095 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 4095 < 4096) hpow)
    rw [h4095, Bool.and_false, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hpow)]

/-- Any vector orthogonal to all 12 rows of `G₂₄` is orthogonal to every linear combination `golayEncode mask`. -/
private theorem ortho_golayEncodeK (d : Nat) (hd : ∀ r ∈ golayGenRows, popcount24 (d &&& r) % 2 = 0)
    (k : Nat) (hk : k ≤ 12) (mask : Nat) :
    popcount24 (d &&& golayEncodeK k mask) % 2 = 0 := by
  have hrow_mem : ∀ i, i < 12 → golayRow i ∈ golayGenRows := by
    intro i hi
    have hchk : (List.range 12).all (fun j => golayGenRows.contains (golayRow j)) = true := by decide +kernel
    have h := List.all_eq_true.mp hchk i (List.mem_range.mpr hi)
    exact List.elem_iff.mp h
  induction k with
  | zero =>
    unfold golayEncodeK
    rw [Nat.and_zero]; decide
  | succ k ih =>
    unfold golayEncodeK
    have hih := ih (by omega)
    cases mask.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]; exact hih
    · simp only [↓reduceIte]
      have hr := hd (golayRow k) (hrow_mem k (by omega))
      unfold popcount24 at hih hr ⊢
      rw [Nat.and_comm d (golayEncodeK k mask ^^^ golayRow k), popcountN_xor_and_mod2,
          Nat.and_comm (golayEncodeK k mask) d, Nat.and_comm (golayRow k) d]
      omega

/-- Exact `B^T B = I₁₂` check (only 12 evaluations!): for each `j < 12`, the high 12 bits of
    `golayEncode (golayBCols[j])` equal `2^j`. -/
private theorem golayBCols_inv (j : Nat) (hj : j < 12) :
    golayEncode (golayBCols.getD j 0) >>> 12 = 2 ^ j := by
  have hchk : (List.range 12).all (fun i => (golayEncode (golayBCols.getD i 0) >>> 12) == 2 ^ i) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hchk j (List.mem_range.mpr hj))

theorem inGolay_eq_encode {c : Nat} (hc : inGolay c) :
    c = golayEncode (c &&& 4095) := by
  have hm : c &&& 4095 < 4096 := by have : c &&& 4095 ≤ 4095 := Nat.and_le_right; omega
  have hEncG := golayEncode_inGolay (c &&& 4095)
  have hEncLow := golayEncode_low12 (c &&& 4095) hm
  let d := c ^^^ golayEncode (c &&& 4095)
  have hdG : inGolay d := inGolay_xor hc hEncG
  -- Low 12 bits of d are 0!
  have hd_low : ∀ i, i < 12 → d.testBit i = false := by
    intro i hi
    have hbit : d.testBit i = (c.testBit i ^^ (golayEncode (c &&& 4095)).testBit i) := Nat.testBit_xor _ _ _
    have hlow_eq : (golayEncode (c &&& 4095)).testBit i = c.testBit i := by
      have h1 := congrArg (fun x => x.testBit i) hEncLow
      simp only [Nat.testBit_and, testBit_4095 hi, Bool.and_true] at h1
      exact h1
    rw [hbit, hlow_eq, Bool.xor_self]
  -- High 12 bits of d are 0 by B^T B = I₁₂!
  have hd_hi : ∀ j, j < 12 → d.testBit (12 + j) = false := by
    intro j hj
    let w := golayEncode (golayBCols.getD j 0)
    have hortho : popcount24 (d &&& w) % 2 = 0 :=
      ortho_golayEncodeK d hdG.2 12 (Nat.le_refl 12) (golayBCols.getD j 0)
    -- Show d &&& w = if d.testBit (12 + j) then 2^(12 + j) else 0!
    have hand_eq : d &&& w = if d.testBit (12 + j) then 2 ^ (12 + j) else 0 := by
      have hw_hi := golayBCols_inv j hj
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and]
      by_cases hi12 : i < 12
      · rw [hd_low i hi12, Bool.false_and]
        cases d.testBit (12 + j)
        · simp
        · simp only [↓reduceIte, Nat.testBit_two_pow]
          have : 12 + j ≠ i := by omega
          simp [this]
      · by_cases hi24 : i < 24
        · have hw_bit : w.testBit i = (12 + j == i) := by
            have h1 := congrArg (fun x => x.testBit (i - 12)) hw_hi
            rw [Nat.testBit_shiftRight, Nat.testBit_two_pow] at h1
            have h12i : 12 + (i - 12) = i := by omega
            rw [h12i] at h1
            change w.testBit i = (j == i - 12) at h1
            rw [h1]
            by_cases heq : 12 + j = i
            · have hje : j = i - 12 := by omega
              rw [nat_beq_true heq, nat_beq_true hje]
            · have hje : j ≠ i - 12 := by omega
              rw [nat_beq_false heq, nat_beq_false hje]
          rw [hw_bit]
          by_cases heq : 12 + j = i
          · subst heq
            simp only [nat_beq_self, Bool.and_true]
            cases hd_b : d.testBit (12 + j) <;> simp
          · have hne : (12 + j == i) = false := nat_beq_false heq
            rw [hne, Bool.and_false]
            cases d.testBit (12 + j) <;> simp [heq]
        · have hpow : 16777216 ≤ 2 ^ i := two_pow_le_of_le (a := 24) (by omega)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hdG.1 hpow), Bool.false_and]
          cases d.testBit (12 + j)
          · simp
          · simp only [↓reduceIte, Nat.testBit_two_pow]
            have : 12 + j ≠ i := by omega
            simp [this]
    rw [hand_eq] at hortho
    cases hdb : d.testBit (12 + j)
    · rfl
    · simp only [hdb, ↓reduceIte] at hortho
      have hpop1 : popcount24 (2 ^ (12 + j)) = 1 := by
        have hgo : ∀ n k, k < n → popcountN n (2 ^ k) = 1 := by
          intro n k hk
          induction n with
          | zero => omega
          | succ n ih =>
            simp only [popcountN, Nat.testBit_two_pow]
            by_cases hkn : k = n
            · subst hkn
              have h0 : popcountN k (2 ^ k) = 0 := (popcountN_eq_zero_iff k (2 ^ k)).mpr (fun i hi => by
                rw [Nat.testBit_two_pow]; exact decide_eq_false (Nat.ne_of_gt hi))
              simp [h0]
            · simp only [decide_eq_false hkn, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ih (by omega)
        exact hgo 24 (12 + j) (by omega)
      rw [hpop1] at hortho; omega
  have hd0 : d = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    by_cases hi12 : i < 12
    · exact hd_low i hi12
    · by_cases hi24 : i < 24
      · have heq : 12 + (i - 12) = i := by omega
        rw [← heq]; exact hd_hi (i - 12) (by omega)
      · have hpow : 16777216 ≤ 2 ^ i := two_pow_le_of_le (a := 24) (by omega)
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hdG.1 hpow)
  apply Nat.eq_of_testBit_eq; intro i
  have hbit := congrArg (fun x => x.testBit i) hd0
  simp only [d, Nat.testBit_xor, Nat.zero_testBit] at hbit
  cases hc_i : c.testBit i <;> cases he_i : (golayEncode (c &&& 4095)).testBit i <;> simp_all

/-- Zero-allocation depth-`k` XOR binary tree verifying `w % 4 == 0 ∧ (c == 0 ∨ 8 ≤ w)` on all 4096 codewords. -/
private def checkWeightsTree : Nat → Nat → Bool
  | 0, acc =>
      let w := pop24Fast acc
      w % 4 == 0 && (acc == 0 || 8 ≤ w)
  | k + 1, acc => checkWeightsTree k acc && checkWeightsTree k (acc ^^^ golayRow k)

private theorem checkWeightsTree_true : checkWeightsTree 12 0 = true := by decide +kernel

private theorem checkWeightsTree_sound :
    ∀ (k acc m : Nat), checkWeightsTree k acc = true →
      let c := acc ^^^ golayEncodeK k m
      pop24Fast c % 4 = 0 ∧ (c ≠ 0 → 8 ≤ pop24Fast c)
  | 0, acc, m, h => by
      simp only [checkWeightsTree, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      simp only [golayEncodeK, Nat.xor_zero]
      refine ⟨h.1, fun hnz => ?_⟩
      rcases h.2 with h0 | h8
      · exact False.elim (hnz h0)
      · exact h8
  | k + 1, acc, m, h => by
      simp only [checkWeightsTree, Bool.and_eq_true] at h
      simp only [golayEncodeK]
      cases m.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
        exact checkWeightsTree_sound k acc m h.1
      · simp only [↓reduceIte]
        have heq : acc ^^^ (golayEncodeK k m ^^^ golayRow k) = (acc ^^^ golayRow k) ^^^ golayEncodeK k m := by
          rw [Nat.xor_comm (golayEncodeK k m) (golayRow k), Nat.xor_assoc]
        rw [heq]
        exact checkWeightsTree_sound k (acc ^^^ golayRow k) m h.2

theorem golayEncode_props {m : Nat} (hm : m < 4096) :
    inGolay (golayEncode m) ∧
    (golayEncode m &&& 4095) = m ∧
    popcount24 (golayEncode m) % 4 = 0 ∧
    (golayEncode m ≠ 0 → 8 ≤ popcount24 (golayEncode m)) := by
  have hw := checkWeightsTree_sound 12 0 m checkWeightsTree_true
  simp only [Nat.zero_xor, pop24Fast_eq_popcount24] at hw
  exact ⟨golayEncode_inGolay m, golayEncode_low12 m hm, hw.1, hw.2⟩

theorem inGolay_weights {c : Nat} (hc : inGolay c) :
    popcount24 c % 4 = 0 ∧ (c ≠ 0 → 8 ≤ popcount24 c) := by
  have heq := inGolay_eq_encode hc
  have hm : c &&& 4095 < 4096 := by have : c &&& 4095 ≤ 4095 := Nat.and_le_right; omega
  have ⟨_, _, hw4, hw8⟩ := golayEncode_props hm
  rw [← heq] at hw4 hw8
  exact ⟨hw4, hw8⟩

/-- Bit-packing a predicate `f : Fin 24 → Bool` into a 24-bit `Nat < 2^24`. -/
def packBits24 (f : Fin 24 → Bool) : Nat := go 24
where
  go : (k : Nat) → Nat
    | 0 => 0
    | k + 1 => go k + (if h : k < 24 then (if f ⟨k, h⟩ then 2 ^ k else 0) else 0)

theorem packBits24_go_lt (f : Fin 24 → Bool) : ∀ k : Nat, packBits24.go f k < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
      simp only [packBits24.go]
      have ih := packBits24_go_lt f k
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      by_cases hk : k < 24
      · simp only [hk, ↓reduceDIte]
        cases f ⟨k, hk⟩ <;> simp <;> omega
      · simp only [hk, ↓reduceDIte]; omega

theorem packBits24_go_testBit (f : Fin 24 → Bool) :
    ∀ (k i : Nat),
      (packBits24.go f k).testBit i = if h : i < k ∧ i < 24 then f ⟨i, h.2⟩ else false
  | 0, i => by simp [packBits24.go]
  | k + 1, i => by
      simp only [packBits24.go]
      have ih := packBits24_go_testBit f k i
      have hlt := packBits24_go_lt f k
      -- Key fact: adding `b * 2^k` to `a < 2^k` only affects bit `k`!
      have hadd_bit : ∀ (a : Nat) (b : Bool), a < 2 ^ k →
          (a + if b then 2 ^ k else 0).testBit i = if i = k then b else a.testBit i := by
        intro a b ha
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases hik : i = k
          · subst hik
            simp only [↓reduceIte]
            exact Nat.testBit_lt_two_pow ha
          · simp only [hik, ↓reduceIte]
        · simp only [↓reduceIte]
          by_cases hik : i = k
          · subst hik
            simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (a + 2 ^ i) / 2 ^ i = 1 := by
              have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide : 0 < 2)
              rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt ha]
            rw [hdiv]; rfl
          · simp only [hik, ↓reduceIte]
            by_cases hlt_ik : i < k
            · simp only [Nat.testBit_eq_decide_div_mod_eq]
              have hk_eq : k = i + (k - i) := by omega
              have hpow_mul : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, ← hk_eq]
              have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide : 0 < 2)
              have hdiv : (a + 2 ^ k) / 2 ^ i = a / 2 ^ i + 2 ^ (k - i) := by
                rw [hpow_mul, Nat.mul_comm (2 ^ i), Nat.add_mul_div_right _ _ hpos]
              have heven : 2 ^ (k - i) % 2 = 0 := by
                have hkm1 : k - i = (k - i - 1) + 1 := by omega
                rw [hkm1, Nat.pow_succ]; omega
              rw [hdiv]
              have hmod : (a / 2 ^ i + 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by omega
              rw [hmod]
            · have hgt : k + 1 ≤ i := by omega
              have hpow_le : 2 ^ (k + 1) ≤ 2 ^ i := two_pow_le_of_le hgt
              have hpow_k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
              have hlt1 : a + 2 ^ k < 2 ^ i := by omega
              have hlt2 : a < 2 ^ i := by omega
              rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
      by_cases hk : k < 24
      · simp only [hk, ↓reduceDIte]
        rw [hadd_bit _ (f ⟨k, hk⟩) hlt, ih]
        by_cases hik : i = k
        · subst hik
          simp only [↓reduceIte]
          split
          · rfl
          · rename_i h; exact absurd ⟨Nat.lt_succ_self i, hk⟩ h
        · simp only [hik, ↓reduceIte]
          split <;> split
          · rfl
          · rename_i h1 h2; exact absurd ⟨Nat.lt_succ_of_lt h1.1, h1.2⟩ h2
          · rename_i h1 h2; exact absurd ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2.1) hik, h2.2⟩ h1
          · rfl
      · simp only [hk, ↓reduceDIte, Nat.add_zero, ih]
        split <;> split
        · rfl
        · rename_i h1 h2; exact absurd ⟨Nat.lt_succ_of_lt h1.1, h1.2⟩ h2
        · rename_i h1 h2; exact absurd ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2.1) (fun heq => hk (heq ▸ h2.2)), h2.2⟩ h1
        · rfl

theorem packBits24_lt (f : Fin 24 → Bool) : packBits24 f < 16777216 :=
  packBits24_go_lt f 24

theorem packBits24_testBit (f : Fin 24 → Bool) (i : Fin 24) :
    (packBits24 f).testBit i.val = f i := by
  unfold packBits24
  rw [packBits24_go_testBit f 24 i.val]
  have h : i.val < 24 ∧ i.val < 24 := ⟨i.isLt, i.isLt⟩
  simp [h]

theorem packBits24_xor (f g : Fin 24 → Bool) :
    packBits24 (fun i => f i ^^ g i) = packBits24 f ^^^ packBits24 g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < 24
  · exact (by
      have h1 := packBits24_testBit (fun j => f j ^^ g j) ⟨i, hi⟩
      have h2 := packBits24_testBit f ⟨i, hi⟩
      have h3 := packBits24_testBit g ⟨i, hi⟩
      rw [h1, h2, h3])
  · have hlt1 := packBits24_lt (fun j => f j ^^ g j)
    have hlt2 := packBits24_lt f
    have hlt3 := packBits24_lt g
    have hpow : 16777216 ≤ 2 ^ i := two_pow_le_of_le (a := 24) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt3 hpow)]
    rfl

theorem packBits24_true : packBits24 (fun _ => true) = 16777215 := by decide +kernel
theorem packBits24_false : packBits24 (fun _ => false) = 0 := by decide +kernel

-- ============================================================================
-- Section 3: Scaled Leech Lattice `Λ₂₄ ⊂ ℤ²⁴` (Min Squared Norm = 32)
-- ============================================================================

/-- Extract the 24-bit Golay codeword associated to a uniform-parity vector `v : Fin 24 → Int`
    with parity `m ∈ {0, 1}`: bit `i` is `((v i - m) / 2) % 2 == 1`. -/
def leechCodeword (v : Fin 24 → Int) (m : Int) : Nat :=
  packBits24 (fun i => (((v i - m) / 2) % 2 == 1))

/-- Scaled Leech lattice predicate in `ℤ²⁴` (minimum nonzero squared norm is `32`). -/
def inLeech (v : Fin 24 → Int) : Prop :=
  ∃ m : Int, (m = 0 ∨ m = 1) ∧
    (∀ i : Fin 24, v i % 2 = m) ∧
    intSum v % 8 = 4 * m ∧
    inGolay (leechCodeword v m)

theorem inLeech_sub {u v : Fin 24 → Int} (hu : inLeech u) (hv : inLeech v) :
    inLeech (fun i => u i - v i) := by
  rcases hu with ⟨m1, hm1, hpar1, hsum1, hg1⟩
  rcases hv with ⟨m2, hm2, hpar2, hsum2, hg2⟩
  have b1 : ∀ x : Int, x = 1 → (x == 1) = true := fun _ h => beq_iff_eq.mpr h
  have b0 : ∀ x : Int, x ≠ 1 → (x == 1) = false := fun _ h => beq_false_of_ne h
  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
  · -- m1 = 0, m2 = 0 ⇒ m = 0, codeword = c1 ^^^ c2
    refine ⟨0, Or.inl rfl, fun i => by dsimp only; have := hpar1 i; have := hpar2 i; omega,
            by rw [intSum_sub]; omega, ?_⟩
    have hcw : leechCodeword (fun i => u i - v i) 0 = leechCodeword u 0 ^^^ leechCodeword v 0 := by
      unfold leechCodeword
      rw [← packBits24_xor]
      refine congrArg packBits24 (funext fun i => ?_)
      simp only [Int.sub_zero]
      have h1 := hpar1 i; have h2 := hpar2 i
      have hdiv : (u i - v i) / 2 = u i / 2 - v i / 2 := by omega
      rw [hdiv]
      by_cases hb1 : (u i / 2) % 2 = 1 <;> by_cases hb2 : (v i / 2) % 2 = 1
      · rw [b0 _ (by omega : (u i / 2 - v i / 2) % 2 ≠ 1), b1 _ hb1, b1 _ hb2]; rfl
      · rw [b1 _ (by omega : (u i / 2 - v i / 2) % 2 = 1), b1 _ hb1, b0 _ hb2]; rfl
      · rw [b1 _ (by omega : (u i / 2 - v i / 2) % 2 = 1), b0 _ hb1, b1 _ hb2]; rfl
      · rw [b0 _ (by omega : (u i / 2 - v i / 2) % 2 ≠ 1), b0 _ hb1, b0 _ hb2]; rfl
    rw [hcw]; exact inGolay_xor hg1 hg2
  · -- m1 = 0, m2 = 1 ⇒ m = 1, codeword = c1 ^^^ c2 ^^^ 1
    refine ⟨1, Or.inr rfl, fun i => by dsimp only; have := hpar1 i; have := hpar2 i; omega,
            by rw [intSum_sub]; omega, ?_⟩
    have hcw : leechCodeword (fun i => u i - v i) 1 =
        (leechCodeword u 0 ^^^ leechCodeword v 1) ^^^ 16777215 := by
      unfold leechCodeword
      rw [← packBits24_true, ← packBits24_xor, ← packBits24_xor]
      refine congrArg packBits24 (funext fun i => ?_)
      simp only [Int.sub_zero]
      have h1 := hpar1 i; have h2 := hpar2 i
      have hdiv : (u i - v i - 1) / 2 = u i / 2 - (v i - 1) / 2 - 1 := by omega
      rw [hdiv]
      by_cases hb1 : (u i / 2) % 2 = 1 <;> by_cases hb2 : ((v i - 1) / 2) % 2 = 1
      · rw [b1 _ (by omega : (u i / 2 - (v i - 1) / 2 - 1) % 2 = 1), b1 _ hb1, b1 _ hb2]; rfl
      · rw [b0 _ (by omega : (u i / 2 - (v i - 1) / 2 - 1) % 2 ≠ 1), b1 _ hb1, b0 _ hb2]; rfl
      · rw [b0 _ (by omega : (u i / 2 - (v i - 1) / 2 - 1) % 2 ≠ 1), b0 _ hb1, b1 _ hb2]; rfl
      · rw [b1 _ (by omega : (u i / 2 - (v i - 1) / 2 - 1) % 2 = 1), b0 _ hb1, b0 _ hb2]; rfl
    rw [hcw]; exact inGolay_xor (inGolay_xor hg1 hg2) inGolay_allOnes
  · -- m1 = 1, m2 = 0 ⇒ m = 1, codeword = c1 ^^^ c2
    refine ⟨1, Or.inr rfl, fun i => by dsimp only; have := hpar1 i; have := hpar2 i; omega,
            by rw [intSum_sub]; omega, ?_⟩
    have hcw : leechCodeword (fun i => u i - v i) 1 = leechCodeword u 1 ^^^ leechCodeword v 0 := by
      unfold leechCodeword
      rw [← packBits24_xor]
      refine congrArg packBits24 (funext fun i => ?_)
      simp only [Int.sub_zero]
      have h1 := hpar1 i; have h2 := hpar2 i
      have hdiv : (u i - v i - 1) / 2 = (u i - 1) / 2 - v i / 2 := by omega
      rw [hdiv]
      by_cases hb1 : ((u i - 1) / 2) % 2 = 1 <;> by_cases hb2 : (v i / 2) % 2 = 1
      · rw [b0 _ (by omega : ((u i - 1) / 2 - v i / 2) % 2 ≠ 1), b1 _ hb1, b1 _ hb2]; rfl
      · rw [b1 _ (by omega : ((u i - 1) / 2 - v i / 2) % 2 = 1), b1 _ hb1, b0 _ hb2]; rfl
      · rw [b1 _ (by omega : ((u i - 1) / 2 - v i / 2) % 2 = 1), b0 _ hb1, b1 _ hb2]; rfl
      · rw [b0 _ (by omega : ((u i - 1) / 2 - v i / 2) % 2 ≠ 1), b0 _ hb1, b0 _ hb2]; rfl
    rw [hcw]; exact inGolay_xor hg1 hg2
  · -- m1 = 1, m2 = 1 ⇒ m = 0, codeword = c1 ^^^ c2
    refine ⟨0, Or.inl rfl, fun i => by dsimp only; have := hpar1 i; have := hpar2 i; omega,
            by rw [intSum_sub]; omega, ?_⟩
    have hcw : leechCodeword (fun i => u i - v i) 0 = leechCodeword u 1 ^^^ leechCodeword v 1 := by
      unfold leechCodeword
      rw [← packBits24_xor]
      refine congrArg packBits24 (funext fun i => ?_)
      simp only [Int.sub_zero]
      have h1 := hpar1 i; have h2 := hpar2 i
      have hdiv : (u i - v i) / 2 = (u i - 1) / 2 - (v i - 1) / 2 := by omega
      rw [hdiv]
      by_cases hb1 : ((u i - 1) / 2) % 2 = 1 <;> by_cases hb2 : ((v i - 1) / 2) % 2 = 1
      · rw [b0 _ (by omega : ((u i - 1) / 2 - (v i - 1) / 2) % 2 ≠ 1), b1 _ hb1, b1 _ hb2]; rfl
      · rw [b1 _ (by omega : ((u i - 1) / 2 - (v i - 1) / 2) % 2 = 1), b1 _ hb1, b0 _ hb2]; rfl
      · rw [b1 _ (by omega : ((u i - 1) / 2 - (v i - 1) / 2) % 2 = 1), b0 _ hb1, b1 _ hb2]; rfl
      · rw [b0 _ (by omega : ((u i - 1) / 2 - (v i - 1) / 2) % 2 ≠ 1), b0 _ hb1, b0 _ hb2]; rfl
    rw [hcw]; exact inGolay_xor hg1 hg2

/-- Helper: sum of `f : Fin 24 → Int` bounded below by `c * popcount24 (packBits24 p)` when
    `p i = true → c ≤ f i` and `∀ i, 0 ≤ f i`. -/
private theorem intSum24_ge_popcount (f : Fin 24 → Int) (p : Fin 24 → Bool) (c : Int)
    (h0 : ∀ i, 0 ≤ f i) (hp : ∀ i, p i = true → c ≤ f i) :
    c * (popcount24 (packBits24 p) : Int) ≤ intSum f := by
  -- Express both sides as sums over k = 0..23
  have hgo : ∀ (k : Nat) (hk : k ≤ 24),
      let s := (List.range k).foldl (fun acc j => acc + if h : j < 24 then f ⟨j, h⟩ else 0) 0
      c * (popcountN k (packBits24 p) : Int) ≤ s := by
    intro k hk
    induction k with
    | zero => simp [popcountN]
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, popcountN]
      have hih := ih (by omega)
      have hk24 : k < 24 := by omega
      simp only [hk24, ↓reduceDIte]
      have htb := packBits24_testBit p ⟨k, hk24⟩
      rw [htb]
      cases hpk : p ⟨k, hk24⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hfk := h0 ⟨k, hk24⟩; omega
      · simp only [↓reduceIte, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
        have hfk := hp ⟨k, hk24⟩ hpk; omega
  have h24 := hgo 24 (Nat.le_refl 24)
  have hsum_eq : (List.range 24).foldl (fun acc j => acc + if h : j < 24 then f ⟨j, h⟩ else 0) 0 = intSum f := by
    change 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
           f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 =
           f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 +
           (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + 0)))))))))))))))))))))))
    omega
  rw [hsum_eq] at h24
  exact h24

/-- Helper: sum of `1 - 2 * bit_i` over `Fin 24` equals `24 - 2 * popcount24 (packBits24 p)`. -/
private theorem intSum24_pm1 (p : Fin 24 → Bool) :
    intSum (fun i : Fin 24 => if p i then (-1 : Int) else 1) =
    24 - 2 * (popcount24 (packBits24 p) : Int) := by
  have hgo : ∀ (k : Nat) (hk : k ≤ 24),
      (List.range k).foldl (fun acc j => acc + if h : j < 24 then (if p ⟨j, h⟩ then (-1 : Int) else 1) else 0) 0 =
      (k : Int) - 2 * (popcountN k (packBits24 p) : Int) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, popcountN]
      have hih := ih (by omega)
      have hk24 : k < 24 := by omega
      simp only [hk24, ↓reduceDIte]
      rw [hih, packBits24_testBit p ⟨k, hk24⟩]
      cases p ⟨k, hk24⟩ <;> simp <;> omega
  have h24 := hgo 24 (Nat.le_refl 24)
  have hsum_eq : (List.range 24).foldl
      (fun acc j => acc + if h : j < 24 then (if p ⟨j, h⟩ then (-1 : Int) else 1) else 0) 0 =
      intSum (fun i : Fin 24 => if p i then (-1 : Int) else 1) := by
    let g : Fin 24 → Int := fun i => if p i then (-1 : Int) else 1
    change 0 + g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 +
           g 12 + g 13 + g 14 + g 15 + g 16 + g 17 + g 18 + g 19 + g 20 + g 21 + g 22 + g 23 =
           g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + (g 10 + (g 11 +
           (g 12 + (g 13 + (g 14 + (g 15 + (g 16 + (g 17 + (g 18 + (g 19 + (g 20 + (g 21 + (g 22 + (g 23 + 0)))))))))))))))))))))))
    omega
  rw [← hsum_eq, h24]
  rfl

/-- **Minimum Norm Theorem for the Leech Lattice (`inLeech_min_norm`):**
    Every nonzero vector `v ∈ Λ₂₄` satisfies `‖v‖² ≥ 32`. -/
theorem inLeech_min_norm {v : Fin 24 → Int} (hv : inLeech v) (hnz : ∃ i : Fin 24, v i ≠ 0) :
    32 ≤ intDot 24 v v := by
  rcases hv with ⟨m, hm, hpar, hsum, hgol⟩
  have ⟨hw4, hw8⟩ := inGolay_weights hgol
  rcases hm with rfl | rfl
  · -- Case m = 0: all coordinates even, sum ≡ 0 (mod 8)
    by_cases hc0 : leechCodeword v 0 = 0
    · -- All coordinates divisible by 4: v i = 4 * b i, and ∑ b i is even.
      have hdiv4 : ∀ i : Fin 24, v i % 4 = 0 := by
        intro i
        have hbit : (leechCodeword v 0).testBit i.val = false := by rw [hc0]; exact Nat.zero_testBit _
        unfold leechCodeword at hbit
        rw [packBits24_testBit] at hbit
        have hp := hpar i
        have hne1 : ((v i - 0) / 2) % 2 ≠ 1 := fun h =>
          Bool.false_ne_true (by rw [← hbit, int_beq_true h])
        omega
      rcases hnz with ⟨j, hj⟩
      by_cases hbig : 8 ≤ v j ∨ v j ≤ -8
      · have hsqj : 64 ≤ v j * v j := by
          rcases hbig with h1 | h1
          · exact Int.mul_le_mul h1 h1 (by omega) (by omega)
          · have hneg : 8 ≤ -v j := by omega
            have hm := Int.mul_le_mul hneg hneg (by omega) (by omega)
            have heq : (-v j) * (-v j) = v j * v j := Int.neg_mul_neg _ _
            omega
        have hge := intSum_ge_single (fun i => v i * v i) (fun i => intORing.sq_nonneg (v i)) j
        unfold intDot; omega
      · -- |v j| = 4; must have a second nonzero coordinate since 8 ∣ ∑ v i!
        have hvj4 : v j = 4 ∨ v j = -4 := by have := hdiv4 j; omega
        have hother : ∃ k : Fin 24, k ≠ j ∧ v k ≠ 0 := by
          rcases fin_exists_or_forall_not (fun k : Fin 24 => k ≠ j ∧ v k ≠ 0) with h | hnone
          · exact h
          · have hall0 : ∀ k : Fin 24, k ≠ j → v k = 0 := fun k hkj => by
              by_cases hk0 : v k = 0; · exact hk0
              · exact False.elim (hnone k ⟨hkj, hk0⟩)
            have hsum_eq : intSum v = v j := by
              have hgen : ∀ (n : Nat) (f : Fin n → Int) (j : Fin n),
                  (∀ k : Fin n, k ≠ j → f k = 0) → intSum f = f j := by
                intro n f j h0
                induction n with
                | zero => exact Fin.elim0 j
                | succ n ih =>
                  simp only [intSum]; revert h0; refine Fin.cases ?_ ?_ j
                  · intro h0
                    have hzero : ∀ (m : Nat) (g : Fin m → Int), (∀ i, g i = 0) → intSum g = 0 := by
                      intro m g hg
                      induction m with
                      | zero => rfl
                      | succ m ihm => simp [intSum, hg 0, ihm _ (fun i => hg i.succ)]
                    have hr := hzero n (fun i => f i.succ) (fun i => h0 i.succ (Fin.succ_ne_zero i))
                    omega
                  · intro j' h0
                    have hf0 := h0 0 (fun h => Fin.succ_ne_zero j' h.symm)
                    have hr := ih (fun i => f i.succ) j' (fun k hk => h0 k.succ (fun h => hk (Fin.succ_inj.mp h)))
                    omega
              exact hgen 24 v j hall0
            rw [hsum_eq] at hsum; omega
        rcases hother with ⟨k, hkj, hvk⟩
        have hsqj : 16 ≤ v j * v j := by rcases hvj4 with h | h <;> simp [h]
        have hsqk : 16 ≤ v k * v k := by
          have hk4 := hdiv4 k
          by_cases hpos : 4 ≤ v k
          · exact Int.mul_le_mul hpos hpos (by omega) (by omega)
          · have hneg : 4 ≤ -v k := by omega
            have hm := Int.mul_le_mul hneg hneg (by omega) (by omega)
            have heq : (-v k) * (-v k) = v k * v k := Int.neg_mul_neg _ _
            omega
        have hpair := intSum_ge_pair (fun i => v i * v i) (fun i => intORing.sq_nonneg (v i)) j k (Ne.symm hkj)
        unfold intDot; omega
    · -- Nonzero Golay codeword c ⇒ at least 8 coordinates have v i ≡ 2 (mod 4), so v i ^ 2 ≥ 4!
      have h8 := hw8 hc0
      have hge := intSum24_ge_popcount (fun i => v i * v i)
        (fun i => (((v i - 0) / 2) % 2 == 1)) 4
        (fun i => intORing.sq_nonneg (v i))
        (fun i hi => by
          have hp := hpar i
          have hi : ((v i - 0) / 2) % 2 = 1 := of_decide_eq_true hi
          by_cases hpos : 2 ≤ v i
          · exact Int.mul_le_mul hpos hpos (by omega) (by omega)
          · have hneg : 2 ≤ -v i := by omega
            have hm := Int.mul_le_mul hneg hneg (by omega) (by omega)
            have heq : (-v i) * (-v i) = v i * v i := Int.neg_mul_neg _ _
            omega)
      unfold intDot leechCodeword at *
      omega
  · -- Case m = 1: all coordinates odd, sum ≡ 4 (mod 8)
    -- At least one coordinate has |v j| ≥ 3 (otherwise v i = ±1 and ∑ v i = 24 - 2 w(c) ≡ 0 (mod 8)!)
    have hbig : ∃ j : Fin 24, 3 ≤ v j ∨ v j ≤ -3 := by
      rcases fin_exists_or_forall_not (fun j : Fin 24 => 3 ≤ v j ∨ v j ≤ -3) with h | hnone
      · exact h
      · have hpm1 : ∀ i : Fin 24, v i = if (((v i - 1) / 2) % 2 == 1) then (-1 : Int) else 1 := by
          intro i
          have hp := hpar i
          have hnb := hnone i
          have h1 : v i = 1 ∨ v i = -1 := by omega
          rcases h1 with h | h <;> (rw [h]; rfl)
        have hsum_pm := intSum24_pm1 (fun i => (((v i - 1) / 2) % 2 == 1))
        have hveq : intSum v = intSum (fun i : Fin 24 => if (((v i - 1) / 2) % 2 == 1) then (-1 : Int) else 1) :=
          congrArg intSum (funext hpm1)
        rw [hveq, hsum_pm] at hsum
        unfold leechCodeword at hw4
        omega
    rcases hbig with ⟨j, hj⟩
    -- Every coordinate has v i ^ 2 ≥ 1, and coordinate j has v j ^ 2 ≥ 9, so ∑ v i ^ 2 ≥ 24 + 8 = 32!
    have hsq1 : ∀ i : Fin 24, 1 ≤ v i * v i := by
      intro i
      have hp := hpar i
      by_cases hpos : 1 ≤ v i
      · exact Int.mul_le_mul hpos hpos (by omega) (by omega)
      · have hneg : 1 ≤ -v i := by omega
        have hm := Int.mul_le_mul hneg hneg (by omega) (by omega)
        have heq : (-v i) * (-v i) = v i * v i := Int.neg_mul_neg _ _
        omega
    have hsqj : 9 ≤ v j * v j := by
      rcases hj with h1 | h1
      · exact Int.mul_le_mul h1 h1 (by omega) (by omega)
      · have hneg : 3 ≤ -v j := by omega
        have hm := Int.mul_le_mul hneg hneg (by omega) (by omega)
        have heq : (-v j) * (-v j) = v j * v j := Int.neg_mul_neg _ _
        omega
    -- Sum of (v i ^ 2 - 1) ≥ v j ^ 2 - 1 ≥ 8, and sum of 1 is 24 ⇒ sum of v i ^ 2 ≥ 32!
    have hdiff := intSum_ge_single (fun i : Fin 24 => v i * v i - 1) (fun i => by have := hsq1 i; omega) j
    have hones : intSum (fun (_ : Fin 24) => (1 : Int)) = 24 := intSum_const 24 1
    have hsplit : intSum (fun i : Fin 24 => v i * v i - 1) = intDot 24 v v - 24 := by
      unfold intDot
      rw [intSum_sub (fun i : Fin 24 => v i * v i) (fun (_ : Fin 24) => (1 : Int)), hones]
    rw [hsplit] at hdiff
    omega

theorem inLeech_pairwise_dot {u v : Fin 24 → Int}
    (hu : inLeech u) (hv : inLeech v)
    (hnu : intDot 24 u u = 32) (hnv : intDot 24 v v = 32)
    (hne : ∃ i : Fin 24, u i ≠ v i) :
    2 * intDot 24 u v ≤ 32 := by
  have hsub := inLeech_sub hu hv
  have hnz : ∃ i : Fin 24, u i - v i ≠ 0 := by
    rcases hne with ⟨i, hi⟩; exact ⟨i, by omega⟩
  have hmin := inLeech_min_norm hsub hnz
  rw [intDot_sub_self, hnu, hnv] at hmin
  omega

-- ============================================================================
-- Section 4: Explicit 196,560 Minimal Vectors of `Λ₂₄` (3 Disjoint Shapes)
-- ============================================================================

/-- Helper: `Pairwise` on `L.map f` given injectivity of `f` on `L` and `Pairwise (≠)` on `L`. -/
theorem pairwise_map_of_inj {α β : Type} (f : α → β) (R : β → β → Prop) (L : List α)
    (hL : L.Pairwise (fun a b => R (f a) (f b))) :
    (L.map f).Pairwise R := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    cases hL with
    | cons hx hxs =>
      simp only [List.map_cons]
      refine List.Pairwise.cons ?_ (ih hxs)
      intro b hb
      rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
      exact hx y hy

/-- Helper: `Pairwise` on `L1 ++ L2`. -/
theorem pairwise_append {α : Type} {R : α → α → Prop} {L1 L2 : List α}
    (h1 : L1.Pairwise R) (h2 : L2.Pairwise R) (h12 : ∀ a ∈ L1, ∀ b ∈ L2, R a b) :
    (L1 ++ L2).Pairwise R := by
  induction L1 with
  | nil => exact h2
  | cons x xs ih =>
    cases h1 with
    | cons hx hxs =>
      simp only [List.cons_append]
      refine List.Pairwise.cons ?_ (ih hxs (fun a ha => h12 a (List.mem_cons_of_mem x ha)))
      intro y hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · exact hx y hy1
      · exact h12 x List.mem_cons_self y hy2

/-- Helper: `Pairwise` on `L.flatMap g` when each `g a` is `Pairwise R` and distinct `a, b` give `R` across `g a, g b`. -/
theorem pairwise_flatMap {α β : Type} {R : β → β → Prop} {g : α → List β} {L : List α}
    (hself : ∀ a ∈ L, (g a).Pairwise R)
    (hcross : L.Pairwise (fun a b => ∀ x ∈ g a, ∀ y ∈ g b, R x y)) :
    (L.flatMap g).Pairwise R := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    cases hcross with
    | cons ha has =>
      simp only [List.flatMap_cons]
      refine pairwise_append (hself a List.mem_cons_self)
        (ih (fun x hx => hself x (List.mem_cons_of_mem a hx)) has) ?_
      intro x hx y hy
      rcases List.mem_flatMap.mp hy with ⟨b, hb, hyb⟩
      exact ha b hb x hx y hyb

/-- Helper: `length` of `L.flatMap g` when every `g a` has constant length `c`. -/
theorem length_flatMap_const {α β : Type} (g : α → List β) (c : Nat) (L : List α)
    (hg : ∀ a ∈ L, (g a).length = c) :
    (L.flatMap g).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
               hg a List.mem_cons_self, ih (fun x hx => hg x (List.mem_cons_of_mem a hx)),
               Nat.succ_mul, Nat.add_comm]

theorem pairwise_range_lt (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ]
    exact pairwise_append ih (List.Pairwise.cons (fun _ h => absurd h (List.not_mem_nil)) List.Pairwise.nil)
      (fun a ha b hb => by
        have ha' : a < n := List.mem_range.mp ha
        have hb' : b = n := List.mem_singleton.mp hb
        omega)

-- ---------- Shape 1: 1,104 vectors `(±4, ±4, 0²²)` ----------

def shape1Vec (i j : Nat) (s1 s2 : Int) : Fin 24 → Int :=
  fun k => if k.val = i then s1 else if k.val = j then s2 else 0

def pairs24 : List (Nat × Nat) :=
  (List.range 24).flatMap (fun i => (List.range 24).filterMap (fun j => if i < j then some (i, j) else none))

def shape1List : List (Fin 24 → Int) :=
  pairs24.flatMap (fun p =>
    [shape1Vec p.1 p.2 4 4, shape1Vec p.1 p.2 4 (-4),
     shape1Vec p.1 p.2 (-4) 4, shape1Vec p.1 p.2 (-4) (-4)])

private theorem pairs24_len : pairs24.length = 276 := by decide +kernel

private theorem pairs24_props :
    pairs24.all (fun p => p.1 < p.2 && p.2 < 24) = true := by decide +kernel

private theorem pairs24_nodup : listNodupBool pairs24 = true := by decide +kernel

theorem shape1List_len : shape1List.length = 1104 := by
  unfold shape1List
  rw [length_flatMap_const _ 4 pairs24 (fun _ _ => rfl), pairs24_len]

theorem shape1Vec_valid {i j : Nat} (hij : i < j) (hj : j < 24) {s1 s2 : Int}
    (hs1 : s1 = 4 ∨ s1 = -4) (hs2 : s2 = 4 ∨ s2 = -4) :
    inLeech (shape1Vec i j s1 s2) ∧ intDot 24 (shape1Vec i j s1 s2) (shape1Vec i j s1 s2) = 32 := by
  -- Helper: sum over Fin 24 of function supported on {i, j}
  have hsum2 : ∀ (a b : Int),
      intSum (fun k : Fin 24 => if k.val = i then a else if k.val = j then b else 0) = a + b := by
    intro a b
    have hfold : ∀ (n : Nat) (hn : n ≤ 24),
        (List.range n).foldl (fun acc t => acc + (if t = i then a else if t = j then b else 0)) 0 =
        (if i < n then a else 0) + (if j < n then b else 0) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        by_cases hni : n = i
        · subst hni
          have hne : n ≠ j := by omega
          have h1 : ¬ (n < n) := by omega
          have h2 : n < n + 1 := by omega
          have h3 : ¬ (j < n) := by omega
          have h4 : ¬ (j < n + 1) := by omega
          simp [h1, h2, h3, h4]
        · by_cases hnj : n = j
          · subst hnj
            have h1 : i < n := by omega
            have h2 : i < n + 1 := by omega
            have h3 : ¬ (n < n) := by omega
            have h4 : n < n + 1 := by omega
            simp [hni, h1, h2, h3, h4]
          · simp only [hni, hnj, ↓reduceIte, Int.add_zero]
            by_cases hi1 : i < n
            · have hi2 : i < n + 1 := Nat.lt_succ_of_lt hi1
              by_cases hj1 : j < n
              · have hj2 : j < n + 1 := Nat.lt_succ_of_lt hj1
                simp only [hi1, hi2, hj1, hj2, ↓reduceIte]
              · have hj2 : ¬ (j < n + 1) := fun h => hj1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm hnj))
                simp only [hi1, hi2, hj1, hj2, ↓reduceIte]
            · have hi2 : ¬ (i < n + 1) := fun h => hi1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm hni))
              by_cases hj1 : j < n
              · have hj2 : j < n + 1 := Nat.lt_succ_of_lt hj1
                simp only [hi1, hi2, hj1, hj2, ↓reduceIte]
              · have hj2 : ¬ (j < n + 1) := fun h => hj1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm hnj))
                simp only [hi1, hi2, hj1, hj2, ↓reduceIte]
    have h24 := hfold 24 (Nat.le_refl 24)
    have hi24 : i < 24 := by omega
    simp only [hi24, hj, ↓reduceIte] at h24
    have heq : (List.range 24).foldl (fun acc t => acc + (if t = i then a else if t = j then b else 0)) 0 =
        intSum (fun k : Fin 24 => if k.val = i then a else if k.val = j then b else 0) := by
      let f : Nat → Int := fun t => if t = i then a else if t = j then b else 0
      change 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
             f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 =
             f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 +
             (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + 0)))))))))))))))))))))))
      omega
    rw [← heq, h24]
  constructor
  · refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
    · intro k; unfold shape1Vec
      by_cases hki : k.val = i
      · simp only [hki, ↓reduceIte]; rcases hs1 with rfl | rfl <;> decide
      · simp only [hki, ↓reduceIte]
        by_cases hkj : k.val = j
        · simp only [hkj, ↓reduceIte]; rcases hs2 with rfl | rfl <;> decide
        · simp only [hkj, ↓reduceIte]; decide
    · unfold shape1Vec; rw [hsum2 s1 s2]
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> decide
    · have hcw : leechCodeword (shape1Vec i j s1 s2) 0 = 0 := by
        unfold leechCodeword shape1Vec
        rw [← packBits24_false]
        congr 1; funext k
        by_cases hki : k.val = i
        · simp only [hki, ↓reduceIte]; rcases hs1 with rfl | rfl <;> decide
        · simp only [hki, ↓reduceIte]
          by_cases hkj : k.val = j
          · simp only [hkj, ↓reduceIte]; rcases hs2 with rfl | rfl <;> decide
          · simp only [hkj, ↓reduceIte]; decide
      rw [hcw]; exact inGolay_zero
  · unfold intDot shape1Vec
    have hpt : (fun k : Fin 24 => (if k.val = i then s1 else if k.val = j then s2 else 0) *
                                   (if k.val = i then s1 else if k.val = j then s2 else 0)) =
               (fun k : Fin 24 => if k.val = i then s1 * s1 else if k.val = j then s2 * s2 else 0) := by
      funext k
      by_cases hki : k.val = i
      · simp only [hki, ↓reduceIte]
      · simp only [hki, ↓reduceIte]
        by_cases hkj : k.val = j
        · simp only [hkj, ↓reduceIte]
        · simp only [hkj, ↓reduceIte, Int.mul_zero]
    rw [hpt, hsum2 (s1 * s1) (s2 * s2)]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> decide

theorem shape1List_valid : ∀ v ∈ shape1List, inLeech v ∧ intDot 24 v v = 32 := by
  intro v hv
  unfold shape1List at hv
  rcases List.mem_flatMap.mp hv with ⟨p, hp, hvp⟩
  have hpp := List.all_eq_true.mp pairs24_props p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
  rcases hvp with rfl | rfl | rfl | rfl
  · exact shape1Vec_valid hpp.1 hpp.2 (Or.inl rfl) (Or.inl rfl)
  · exact shape1Vec_valid hpp.1 hpp.2 (Or.inl rfl) (Or.inr rfl)
  · exact shape1Vec_valid hpp.1 hpp.2 (Or.inr rfl) (Or.inl rfl)
  · exact shape1Vec_valid hpp.1 hpp.2 (Or.inr rfl) (Or.inr rfl)

theorem shape1List_pairwise : shape1List.Pairwise (fun u v => ∃ k : Fin 24, u k ≠ v k) := by
  have hp_ne : pairs24.Pairwise (fun p q => p ≠ q) := by
    have hpair_beq_self : ∀ p : Nat × Nat, (p == p) = true := fun p => by
      show (p.1 == p.1 && p.2 == p.2) = true
      rw [nat_beq_self p.1, nat_beq_self p.2]; rfl
    have hgo : ∀ (L : List (Nat × Nat)), listNodupBool L = true → L.Pairwise (· ≠ ·) := by
      intro L hnd
      induction L with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        unfold listNodupBool at hnd
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnd
        refine List.Pairwise.cons (fun y hy heq => ?_) (ih hnd.2)
        subst heq
        have hany := List.any_eq_true.mpr ⟨x, hy, hpair_beq_self x⟩
        rw [hnd.1] at hany; exact Bool.false_ne_true hany
    exact hgo pairs24 pairs24_nodup
  have hmem_p : ∀ p ∈ pairs24, p.1 < p.2 ∧ p.2 < 24 := fun p hp => by
    have h := List.all_eq_true.mp pairs24_props p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  unfold shape1List
  refine pairwise_flatMap ?_ ?_
  · intro p hp
    have ⟨hij, hj⟩ := hmem_p p hp
    have hi24 : p.1 < 24 := by omega
    have hne : p.2 ≠ p.1 := by omega
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil)))
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨⟨p.2, hj⟩, by simp [shape1Vec, hne]⟩
      · exact ⟨⟨p.1, hi24⟩, by simp [shape1Vec]⟩
      · exact ⟨⟨p.1, hi24⟩, by simp [shape1Vec]⟩
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨⟨p.1, hi24⟩, by simp [shape1Vec]⟩
      · exact ⟨⟨p.1, hi24⟩, by simp [shape1Vec]⟩
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl
      exact ⟨⟨p.2, hj⟩, by simp [shape1Vec, hne]⟩
  · -- Cross-pair distinctness: if p ≠ q, then {p.1, p.2} ≠ {q.1, q.2}, so one position is ±4 vs 0!
    have hlift : ∀ (L : List (Nat × Nat)),
        (∀ p ∈ L, p.1 < p.2 ∧ p.2 < 24) → L.Pairwise (· ≠ ·) →
        L.Pairwise (fun p q =>
          ∀ x ∈ [shape1Vec p.1 p.2 4 4, shape1Vec p.1 p.2 4 (-4), shape1Vec p.1 p.2 (-4) 4, shape1Vec p.1 p.2 (-4) (-4)],
          ∀ y ∈ [shape1Vec q.1 q.2 4 4, shape1Vec q.1 q.2 4 (-4), shape1Vec q.1 q.2 (-4) 4, shape1Vec q.1 q.2 (-4) (-4)],
          ∃ k : Fin 24, x k ≠ y k) := by
      intro L hV hP
      induction L with
      | nil => exact List.Pairwise.nil
      | cons p ps ih =>
        cases hP with
        | cons hp hps =>
          refine List.Pairwise.cons ?_ (ih (fun r hr => hV r (List.mem_cons_of_mem p hr)) hps)
          intro q hq x hx y hy
          have ⟨hp12, hp2⟩ := hV p List.mem_cons_self
          have ⟨hq12, hq2⟩ := hV q (List.mem_cons_of_mem p hq)
          have hpq : p ≠ q := hp q hq
          have hx_nz : ∀ k : Fin 24, x k ≠ 0 ↔ k.val = p.1 ∨ k.val = p.2 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;>
            · intro k; unfold shape1Vec
              by_cases h1 : k.val = p.1
              · simp [h1]
              · simp only [h1, ↓reduceIte, false_or]
                by_cases h2 : k.val = p.2
                · simp [h2]
                · simp [h2]
          have hy_nz : ∀ k : Fin 24, y k ≠ 0 ↔ k.val = q.1 ∨ k.val = q.2 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl <;>
            · intro k; unfold shape1Vec
              by_cases h1 : k.val = q.1
              · simp [h1]
              · simp only [h1, ↓reduceIte, false_or]
                by_cases h2 : k.val = q.2
                · simp [h2]
                · simp [h2]
          -- Since p.1 < p.2, q.1 < q.2, and p ≠ q, either p.1 ∉ {q.1, q.2}, p.2 ∉ {q.1, q.2}, q.1 ∉ {p.1, p.2}, or q.2 ∉ {p.1, p.2}!
          by_cases h1 : p.1 = q.1 ∨ p.1 = q.2
          · by_cases h2 : p.2 = q.1 ∨ p.2 = q.2
            · have heq : p = q := by
                cases p; cases q; dsimp at *
                rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> (congr <;> omega)
              exact False.elim (hpq heq)
            · refine ⟨⟨p.2, hp2⟩, ?_⟩
              have hxn := (hx_nz ⟨p.2, hp2⟩).mpr (Or.inr rfl)
              have hy0 : y ⟨p.2, hp2⟩ = 0 := by
                by_cases hz : y ⟨p.2, hp2⟩ = 0
                · exact hz
                · have hm := (hy_nz ⟨p.2, hp2⟩).mp hz; exact False.elim (h2 hm)
              rw [hy0]; exact hxn
          · refine ⟨⟨p.1, by omega⟩, ?_⟩
            have hxn := (hx_nz ⟨p.1, by omega⟩).mpr (Or.inl rfl)
            have hy0 : y ⟨p.1, by omega⟩ = 0 := by
              by_cases hz : y ⟨p.1, by omega⟩ = 0
              · exact hz
              · have hm := (hy_nz ⟨p.1, by omega⟩).mp hz; exact False.elim (h1 hm)
            rw [hy0]; exact hxn
    exact hlift pairs24 hmem_p hp_ne

-- ---------- Shape 2: 97,152 vectors `(±2⁸, 0¹⁶)` on the 759 Golay octads ----------

/-- Depth-`k` XOR binary tree enumerating Golay octad messages in strictly increasing order. -/
def octadTree : Nat → Nat → Nat → List Nat
  | 0, mAcc, cAcc => if pop24Fast cAcc == 8 then [mAcc] else []
  | k + 1, mAcc, cAcc =>
      octadTree k mAcc cAcc ++ octadTree k (mAcc + 2 ^ k) (cAcc ^^^ golayRow k)

/-- Zero-allocation depth-`k` octad counter matching `(octadTree k mAcc cAcc).length`. -/
def countOctadsTree : Nat → Nat → Nat
  | 0, cAcc => if pop24Fast cAcc == 8 then 1 else 0
  | k + 1, cAcc => countOctadsTree k cAcc + countOctadsTree k (cAcc ^^^ golayRow k)

theorem octadTree_len_eq : ∀ (k mAcc cAcc : Nat), (octadTree k mAcc cAcc).length = countOctadsTree k cAcc
  | 0, mAcc, cAcc => by unfold octadTree countOctadsTree; cases pop24Fast cAcc == 8 <;> rfl
  | k + 1, mAcc, cAcc => by
      simp only [octadTree, countOctadsTree, List.length_append,
                 octadTree_len_eq k mAcc cAcc, octadTree_len_eq k (mAcc + 2 ^ k) (cAcc ^^^ golayRow k)]

private theorem countOctadsTree_12 : countOctadsTree 12 0 = 759 := by decide +kernel

/-- The 759 Golay octad messages `m < 4096` with `popcount24 (golayEncode m) = 8`. -/
def octadMsgs : List Nat := octadTree 12 0 0

theorem octadMsgs_len : octadMsgs.length = 759 := by
  unfold octadMsgs
  rw [octadTree_len_eq, countOctadsTree_12]

private theorem octadTree_mem_props :
    ∀ (k mAcc cAcc m : Nat), mAcc % 2 ^ k = 0 → m ∈ octadTree k mAcc cAcc →
      mAcc ≤ m ∧ m < mAcc + 2 ^ k ∧
      popcount24 (cAcc ^^^ golayEncodeK k m) = 8 := by
  intro k
  induction k with
  | zero =>
    intro mAcc cAcc m _ hm
    unfold octadTree at hm
    cases h8 : pop24Fast cAcc == 8
    · simp [h8] at hm
    · simp only [h8, ↓reduceIte, List.mem_singleton] at hm
      subst hm
      have hpop := beq_iff_eq.mp h8
      rw [pop24Fast_eq_popcount24] at hpop
      refine ⟨Nat.le_refl _, by omega, ?_⟩
      simp [golayEncodeK, hpop]
  | succ k ih =>
    intro mAcc cAcc m hmod hm
    unfold octadTree at hm
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hmod_k : mAcc % 2 ^ k = 0 := by
      have hdiv : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, by rw [Nat.pow_succ]⟩
      have hdiv2 : 2 ^ (k + 1) ∣ mAcc := Nat.dvd_of_mod_eq_zero hmod
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdiv hdiv2)
    have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    have hdiv_acc : mAcc / 2 ^ k = 2 * (mAcc / 2 ^ (k + 1)) := by
      have hmul : mAcc = 2 ^ (k + 1) * (mAcc / 2 ^ (k + 1)) := by
        have := Nat.div_add_mod mAcc (2 ^ (k + 1)); omega
      have hmul2 : mAcc = (2 * (mAcc / 2 ^ (k + 1))) * 2 ^ k := by
        calc mAcc = 2 ^ (k + 1) * (mAcc / 2 ^ (k + 1)) := hmul
          _ = (2 ^ k * 2) * (mAcc / 2 ^ (k + 1)) := by rw [Nat.pow_succ]
          _ = 2 ^ k * (2 * (mAcc / 2 ^ (k + 1))) := Nat.mul_assoc _ _ _
          _ = (2 * (mAcc / 2 ^ (k + 1))) * 2 ^ k := Nat.mul_comm _ _
      have hdiv := congrArg (fun z => z / 2 ^ k) hmul2
      rw [Nat.mul_div_cancel _ hpow_pos] at hdiv
      exact hdiv
    rcases List.mem_append.mp hm with hL | hR
    · have ⟨hlo, hhi, hpop⟩ := ih mAcc cAcc m hmod_k hL
      have hbit : m.testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hq : m / 2 ^ k = mAcc / 2 ^ k := by
          have hrem : m = 2 ^ k * (mAcc / 2 ^ k) + (m - mAcc) := by
            have := Nat.div_add_mod mAcc (2 ^ k); omega
          have hlt_r : m - mAcc < 2 ^ k := by omega
          have hdiv := congrArg (fun z => z / 2 ^ k) hrem
          rw [Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hlt_r, Nat.add_zero] at hdiv
          exact hdiv
        rw [hq, hdiv_acc]; simp
      refine ⟨hlo, by omega, ?_⟩
      simp only [golayEncodeK, hbit, Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
      exact hpop
    · have hmod_k' : (mAcc + 2 ^ k) % 2 ^ k = 0 := by
        rw [Nat.add_mod, hmod_k, Nat.mod_self]; simp
      have ⟨hlo, hhi, hpop⟩ := ih (mAcc + 2 ^ k) (cAcc ^^^ golayRow k) m hmod_k' hR
      have hbit : m.testBit k = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hq : m / 2 ^ k = mAcc / 2 ^ k + 1 := by
          have hrem : m = 2 ^ k * (mAcc / 2 ^ k + 1) + (m - (mAcc + 2 ^ k)) := by
            have := Nat.div_add_mod mAcc (2 ^ k); rw [Nat.mul_add, Nat.mul_one]; omega
          have hlt_r : m - (mAcc + 2 ^ k) < 2 ^ k := by omega
          have hdiv := congrArg (fun z => z / 2 ^ k) hrem
          rw [Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hlt_r, Nat.add_zero] at hdiv
          exact hdiv
        rw [hq, hdiv_acc]; simp
      refine ⟨by omega, by omega, ?_⟩
      simp only [golayEncodeK, hbit, ↓reduceIte]
      have heq : cAcc ^^^ (golayEncodeK k m ^^^ golayRow k) = (cAcc ^^^ golayRow k) ^^^ golayEncodeK k m := by
        rw [Nat.xor_comm (golayEncodeK k m) (golayRow k), Nat.xor_assoc]
      rw [heq]; exact hpop

private theorem octadTree_pairwise_lt :
    ∀ (k mAcc cAcc : Nat), mAcc % 2 ^ k = 0 → (octadTree k mAcc cAcc).Pairwise (· < ·)
  | 0, mAcc, cAcc, _ => by
      unfold octadTree
      cases pop24Fast cAcc == 8
      · exact List.Pairwise.nil
      · exact List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil
  | k + 1, mAcc, cAcc, hmod => by
      unfold octadTree
      have hmod_k : mAcc % 2 ^ k = 0 := by
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨2, by rw [Nat.pow_succ]⟩ (Nat.dvd_of_mod_eq_zero hmod))
      have hmod_k' : (mAcc + 2 ^ k) % 2 ^ k = 0 := by
        rw [Nat.add_mod, hmod_k, Nat.mod_self]; simp
      refine pairwise_append (octadTree_pairwise_lt k mAcc cAcc hmod_k)
        (octadTree_pairwise_lt k (mAcc + 2 ^ k) (cAcc ^^^ golayRow k) hmod_k') ?_
      intro a ha b hb
      have ⟨_, ha_hi, _⟩ := octadTree_mem_props k mAcc cAcc a hmod_k ha
      have ⟨hb_lo, _, _⟩ := octadTree_mem_props k (mAcc + 2 ^ k) (cAcc ^^^ golayRow k) b hmod_k' hb
      omega

theorem octadMsgs_mem_props {m : Nat} (hm : m ∈ octadMsgs) :
    m < 4096 ∧ popcount24 (golayEncode m) = 8 := by
  have ⟨_, hlt, hpop⟩ := octadTree_mem_props 12 0 0 m (by decide) hm
  simp only [Nat.zero_add, Nat.zero_xor] at hlt hpop
  exact ⟨hlt, hpop⟩

theorem octadMsgs_pairwise_lt : octadMsgs.Pairwise (· < ·) :=
  octadTree_pairwise_lt 12 0 0 (by decide)

/-- Shape-2 vector `(±2⁸, 0¹⁶)` for octad `c` and 7-bit sign mask `mask < 128`. -/
def shape2Vec (c mask : Nat) : Fin 24 → Int :=
  fun i =>
    if c.testBit i.val then
      let r := popcountN i.val c
      let negBit := if r < 7 then mask.testBit r else (popcountN 7 mask % 2 == 1)
      if negBit then -2 else 2
    else 0

def shape2List : List (Fin 24 → Int) :=
  octadMsgs.flatMap (fun m =>
    let c := golayEncode m
    (List.range 128).map (fun mask => shape2Vec c mask))

theorem shape2List_len : shape2List.length = 97152 := by
  unfold shape2List
  rw [length_flatMap_const _ 128 octadMsgs (fun _ _ => by simp), octadMsgs_len]

/-- Helper: every rank `r < popcountN n c` is hit at a unique index `i < n` with `c.testBit i = true`. -/
theorem exists_index_of_rank (c : Nat) :
    ∀ (n r : Nat), r < popcountN n c →
      ∃ i : Nat, i < n ∧ c.testBit i = true ∧ popcountN i c = r
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | n + 1, r, hr => by
      simp only [popcountN] at hr
      cases hb : c.testBit n
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hr
        rcases exists_index_of_rank c n r hr with ⟨i, hi, hbi, hri⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hbi, hri⟩
      · simp only [hb, ↓reduceIte] at hr
        by_cases hlt : r < popcountN n c
        · rcases exists_index_of_rank c n r hlt with ⟨i, hi, hbi, hri⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, hbi, hri⟩
        · have heq : popcountN n c = r := by omega
          exact ⟨n, Nat.lt_succ_self n, hb, heq⟩

/-- Helper: sum of `shape2Vec c mask` over the first `n` coordinates equals
    `2 * popcountN n c - 4 * (number of minus signs among the first `popcountN n c` bits)`. -/
private theorem shape2_sum_and_sq {c mask : Nat} (hc : inGolay c) (hw : popcount24 c = 8) :
    inLeech (shape2Vec c mask) ∧ intDot 24 (shape2Vec c mask) (shape2Vec c mask) = 32 := by
  let lastBit : Bool := (popcountN 7 mask % 2 == 1)
  let sgn (r : Nat) : Bool := if r < 7 then mask.testBit r else lastBit
  let cntNeg (k : Nat) : Nat := (List.range k).foldl (fun acc r => acc + if sgn r then 1 else 0) 0
  have hfold_sum : ∀ (n : Nat) (hn : n ≤ 24),
      (List.range n).foldl (fun acc j => acc + if h : j < 24 then shape2Vec c mask ⟨j, h⟩ else 0) 0 =
      2 * (popcountN n c : Int) - 4 * (cntNeg (popcountN n c) : Int) := by
    intro n hn
    induction n with
    | zero => simp [popcountN, cntNeg]
    | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, popcountN]
      have hih := ih (by omega)
      have hn24 : n < 24 := by omega
      simp only [hn24, ↓reduceDIte, hih]
      unfold shape2Vec
      cases c.testBit n
      · simp
      · simp only [↓reduceIte]
        have hcnt_step : cntNeg (1 + popcountN n c) = cntNeg (popcountN n c) + if sgn (popcountN n c) then 1 else 0 := by
          unfold cntNeg
          rw [Nat.add_comm 1, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hcnt_step]
        change (2 * (popcountN n c : Int) - 4 * (cntNeg (popcountN n c) : Int)) +
               (if sgn (popcountN n c) then (-2 : Int) else 2) = _
        cases sgn (popcountN n c) <;> simp <;> omega
  have hfold_sq : ∀ (n : Nat) (hn : n ≤ 24),
      (List.range n).foldl (fun acc j => acc + if h : j < 24 then shape2Vec c mask ⟨j, h⟩ * shape2Vec c mask ⟨j, h⟩ else 0) 0 =
      4 * (popcountN n c : Int) := by
    intro n hn
    induction n with
    | zero => simp [popcountN]
    | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, popcountN]
      have hih := ih (by omega)
      have hn24 : n < 24 := by omega
      simp only [hn24, ↓reduceDIte, hih]
      unfold shape2Vec
      cases c.testBit n
      · simp
      · simp only [↓reduceIte]
        cases (if popcountN n c < 7 then mask.testBit (popcountN n c) else (popcountN 7 mask % 2 == 1)) <;>
          simp <;> omega
  -- Evaluate cntNeg 8 % 2 = 0!
  have hcnt8_even : cntNeg 8 % 2 = 0 := by
    have h7 : cntNeg 7 = popcountN 7 mask := by
      have hgo : ∀ k, k ≤ 7 → cntNeg k = popcountN k mask := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          unfold cntNeg
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hih : (List.range k).foldl (fun acc r => acc + if sgn r then 1 else 0) 0 = popcountN k mask :=
            ih (by omega)
          rw [hih]
          have hk7 : k < 7 := by omega
          simp only [popcountN, sgn, hk7, ↓reduceIte]
          omega
      exact hgo 7 (Nat.le_refl 7)
    have h8 : cntNeg 8 = cntNeg 7 + if lastBit then 1 else 0 := by
      unfold cntNeg
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [sgn]
    rw [h8, h7]
    cases hb : lastBit
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have : popcountN 7 mask % 2 ≠ 1 := by
        have h' : (popcountN 7 mask % 2 == 1) = false := hb
        exact beq_eq_false_iff_ne.mp h'
      omega
    · simp only [↓reduceIte]
      have : popcountN 7 mask % 2 = 1 := beq_iff_eq.mp hb
      omega
  -- Relate foldl to intSum / intDot
  have hsum_eq : intSum (shape2Vec c mask) = 2 * (popcount24 c : Int) - 4 * (cntNeg (popcount24 c) : Int) := by
    have h24 := hfold_sum 24 (Nat.le_refl 24)
    have hlink : (List.range 24).foldl (fun acc j => acc + if h : j < 24 then shape2Vec c mask ⟨j, h⟩ else 0) 0 =
        intSum (shape2Vec c mask) := by
      let g := shape2Vec c mask
      change 0 + g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 +
             g 12 + g 13 + g 14 + g 15 + g 16 + g 17 + g 18 + g 19 + g 20 + g 21 + g 22 + g 23 =
             g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + (g 10 + (g 11 +
             (g 12 + (g 13 + (g 14 + (g 15 + (g 16 + (g 17 + (g 18 + (g 19 + (g 20 + (g 21 + (g 22 + (g 23 + 0)))))))))))))))))))))))
      omega
    rw [← hlink]; exact h24
  have hsq_eq : intDot 24 (shape2Vec c mask) (shape2Vec c mask) = 4 * (popcount24 c : Int) := by
    have h24 := hfold_sq 24 (Nat.le_refl 24)
    have hlink : (List.range 24).foldl (fun acc j => acc + if h : j < 24 then shape2Vec c mask ⟨j, h⟩ * shape2Vec c mask ⟨j, h⟩ else 0) 0 =
        intDot 24 (shape2Vec c mask) (shape2Vec c mask) := by
      let g : Fin 24 → Int := fun i => shape2Vec c mask i * shape2Vec c mask i
      change 0 + g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 +
             g 12 + g 13 + g 14 + g 15 + g 16 + g 17 + g 18 + g 19 + g 20 + g 21 + g 22 + g 23 =
             g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + (g 10 + (g 11 +
             (g 12 + (g 13 + (g 14 + (g 15 + (g 16 + (g 17 + (g 18 + (g 19 + (g 20 + (g 21 + (g 22 + (g 23 + 0)))))))))))))))))))))))
      omega
    rw [← hlink]; exact h24
  constructor
  · refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
    · intro i; unfold shape2Vec
      cases c.testBit i.val
      · simp
      · simp only [↓reduceIte]; cases (if popcountN i.val c < 7 then mask.testBit (popcountN i.val c) else (popcountN 7 mask % 2 == 1)) <;> decide
    · rw [hsum_eq, hw]; omega
    · have hcw : leechCodeword (shape2Vec c mask) 0 = c := by
        unfold leechCodeword
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < 24
        · rw [packBits24_testBit _ ⟨i, hi⟩]
          unfold shape2Vec
          cases c.testBit i
          · simp
          · simp only [↓reduceIte]
            cases (if popcountN i c < 7 then mask.testBit (popcountN i c) else (popcountN 7 mask % 2 == 1)) <;> decide
        · have hpow : 16777216 ≤ 2 ^ i := two_pow_le_of_le (a := 24) (by omega)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBits24_lt _) hpow),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc.1 hpow)]
      rw [hcw]; exact hc
  · rw [hsq_eq, hw]; decide

theorem shape2List_valid : ∀ v ∈ shape2List, inLeech v ∧ intDot 24 v v = 32 := by
  intro v hv
  unfold shape2List at hv
  rcases List.mem_flatMap.mp hv with ⟨m, hm, hvm⟩
  rcases List.mem_map.mp hvm with ⟨mask, _, rfl⟩
  have ⟨hm_lt, hm_w⟩ := octadMsgs_mem_props hm
  have ⟨hg, _, _, _⟩ := golayEncode_props hm_lt
  exact shape2_sum_and_sq hg hm_w

theorem shape2List_pairwise : shape2List.Pairwise (fun u v => ∃ k : Fin 24, u k ≠ v k) := by
  have hm_pair : octadMsgs.Pairwise (· < ·) := octadMsgs_pairwise_lt
  unfold shape2List
  refine pairwise_flatMap ?_ ?_
  · intro m hm
    have ⟨_, hw⟩ := octadMsgs_mem_props hm
    refine pairwise_map_of_inj (shape2Vec (golayEncode m)) _ (List.range 128) ?_
    have hlt := pairwise_range_lt 128
    -- Lift a < b (< 128) ⇒ ∃ r < 7, a.testBit r ≠ b.testBit r ⇒ ∃ i < 24, shape2Vec c a i ≠ shape2Vec c b i!
    have hlift : ∀ L : List Nat, (∀ x ∈ L, x < 128) → L.Pairwise (· < ·) →
        L.Pairwise (fun a b => ∃ k : Fin 24, shape2Vec (golayEncode m) a k ≠ shape2Vec (golayEncode m) b k) := by
      intro L hL hP
      induction L with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
        cases hP with
        | cons ha has =>
          refine List.Pairwise.cons ?_ (ih (fun x hx => hL x (List.mem_cons_of_mem a hx)) has)
          intro b hb
          have ha128 := hL a List.mem_cons_self
          have hb128 := hL b (List.mem_cons_of_mem a hb)
          have hne : a ≠ b := Nat.ne_of_lt (ha b hb)
          -- Find differing bit r < 7 constructively
          have hbit : ∃ r : Fin 7, a.testBit r.val ≠ b.testBit r.val := by
            rcases fin_exists_or_forall_not (fun r : Fin 7 => a.testBit r.val ≠ b.testBit r.val) with h | hnone
            · exact h
            · exfalso; apply hne
              apply Nat.eq_of_testBit_eq; intro r
              by_cases hr7 : r < 7
              · have := hnone ⟨r, hr7⟩; exact Decidable.not_not.mp this
              · have hpow : 128 ≤ 2 ^ r := two_pow_le_of_le (a := 7) (by omega)
                rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha128 hpow),
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb128 hpow)]
          rcases hbit with ⟨r, hr⟩
          have hr8 : r.val < popcountN 24 (golayEncode m) := by rw [← popcount24, hw]; omega
          rcases exists_index_of_rank (golayEncode m) 24 r.val hr8 with ⟨i, hi24, hbi, hri⟩
          refine ⟨⟨i, hi24⟩, ?_⟩
          unfold shape2Vec
          simp only [hbi, ↓reduceIte, hri, r.isLt]
          cases ha_r : a.testBit r.val <;> cases hb_r : b.testBit r.val <;> simp_all
    exact hlift (List.range 128) (fun x hx => List.mem_range.mp hx) hlt
  · -- Cross-octad distinctness: m1 < m2 (< 4096) ⇒ golayEncode m1 ≠ golayEncode m2 ⇒ supports differ.
    have hlift : ∀ L : List Nat, (∀ m ∈ L, m < 4096) → L.Pairwise (· < ·) →
        L.Pairwise (fun m1 m2 =>
          ∀ x ∈ (List.range 128).map (shape2Vec (golayEncode m1)),
          ∀ y ∈ (List.range 128).map (shape2Vec (golayEncode m2)),
          ∃ k : Fin 24, x k ≠ y k) := by
      intro L hL hP
      induction L with
      | nil => exact List.Pairwise.nil
      | cons m1 ms ih =>
        cases hP with
        | cons hm1 hms =>
          refine List.Pairwise.cons ?_ (ih (fun x hx => hL x (List.mem_cons_of_mem m1 hx)) hms)
          intro m2 hm2 x hx y hy
          rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
          have hm1_lt := hL m1 List.mem_cons_self
          have hm2_lt := hL m2 (List.mem_cons_of_mem m1 hm2)
          have ⟨hg1, hlow1, _, _⟩ := golayEncode_props hm1_lt
          have ⟨hg2, hlow2, _, _⟩ := golayEncode_props hm2_lt
          have hc_ne : golayEncode m1 ≠ golayEncode m2 := by
            intro heq
            have h1 := congrArg (fun z => z &&& 4095) heq
            rw [hlow1, hlow2] at h1
            exact Nat.ne_of_lt (hm1 m2 hm2) h1
          have hbit : ∃ k : Fin 24, (golayEncode m1).testBit k.val ≠ (golayEncode m2).testBit k.val := by
            rcases fin_exists_or_forall_not (fun k : Fin 24 => (golayEncode m1).testBit k.val ≠ (golayEncode m2).testBit k.val) with h | hnone
            · exact h
            · exfalso; apply hc_ne
              apply Nat.eq_of_testBit_eq; intro k
              by_cases hk : k < 24
              · exact Decidable.not_not.mp (hnone ⟨k, hk⟩)
              · have hpow : 16777216 ≤ 2 ^ k := two_pow_le_of_le (a := 24) (by omega)
                rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg1.1 hpow),
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg2.1 hpow)]
          rcases hbit with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          unfold shape2Vec
          cases hb1 : (golayEncode m1).testBit k.val <;> cases hb2 : (golayEncode m2).testBit k.val
          · exact False.elim (hk (by rw [hb1, hb2]))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases (if popcountN k.val (golayEncode m2) < 7 then b.testBit (popcountN k.val (golayEncode m2)) else (popcountN 7 b % 2 == 1)) <;> decide
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases (if popcountN k.val (golayEncode m1) < 7 then a.testBit (popcountN k.val (golayEncode m1)) else (popcountN 7 a % 2 == 1)) <;> decide
          · exact False.elim (hk (by rw [hb1, hb2]))
    exact hlift octadMsgs (fun m hm => (octadMsgs_mem_props hm).1) hm_pair

-- ---------- Shape 3: 98,304 vectors `(±3¹, ±1²³)` on all 4,096 Golay codewords ----------

def shape3Vec (c : Nat) (k : Fin 24) : Fin 24 → Int :=
  fun i =>
    if i = k then (if c.testBit i.val then 3 else -3)
    else (if c.testBit i.val then -1 else 1)

def fin24List : List (Fin 24) :=
  (List.range 24).filterMap (fun i => if h : i < 24 then some ⟨i, h⟩ else none)

private theorem fin24List_len : fin24List.length = 24 := by decide +kernel

private theorem fin24List_pairwise : fin24List.Pairwise (· ≠ ·) := by
  have hnd : listNodupBool fin24List = true := by decide +kernel
  have hfin_beq_self : ∀ x : Fin 24, (x == x) = true := fun _ => decide_eq_true rfl
  have hgo : ∀ (L : List (Fin 24)), listNodupBool L = true → L.Pairwise (· ≠ ·) := by
    intro L h
    induction L with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      unfold listNodupBool at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.Pairwise.cons (fun y hy heq => ?_) (ih h.2)
      subst heq
      have hany := List.any_eq_true.mpr ⟨x, hy, hfin_beq_self x⟩
      rw [h.1] at hany; exact Bool.false_ne_true hany
  exact hgo fin24List hnd

def shape3List : List (Fin 24 → Int) :=
  (List.range 4096).flatMap (fun m =>
    let c := golayEncode m
    fin24List.map (fun k => shape3Vec c k))

theorem shape3List_len : shape3List.length = 98304 := by
  unfold shape3List
  rw [length_flatMap_const _ 24 (List.range 4096) (fun _ _ => by simp [fin24List_len]),
      List.length_range]

theorem shape3Vec_valid {c : Nat} (hc : inGolay c) (k : Fin 24) :
    inLeech (shape3Vec c k) ∧ intDot 24 (shape3Vec c k) (shape3Vec c k) = 32 := by
  have ⟨hw4, _⟩ := inGolay_weights hc
  let base : Fin 24 → Int := fun i => if c.testBit i.val then (-1 : Int) else 1
  have hdiff_pt : ∀ i : Fin 24,
      shape3Vec c k i = base i + if i = k then (if c.testBit k.val then 4 else -4) else 0 := by
    intro i; unfold shape3Vec base
    by_cases hik : i = k
    · subst hik; cases c.testBit i.val <;> simp
    · simp [hik]
  have hsum_single : ∀ (val : Int),
      intSum (fun i : Fin 24 => if i = k then val else 0) = val := by
    intro val
    have hgen : ∀ (n : Nat) (k : Fin n), intSum (fun i : Fin n => if i = k then val else 0) = val := by
      intro n k
      induction n with
      | zero => exact Fin.elim0 k
      | succ n ih =>
        simp only [intSum]
        refine Fin.cases ?_ ?_ k
        · have h0 : ∀ (m : Nat) (g : Fin m → Int), (∀ i, g i = 0) → intSum g = 0 := by
            intro m g hg
            induction m with
            | zero => rfl
            | succ m ihm => simp [intSum, hg 0, ihm _ (fun i => hg i.succ)]
          have hzero : intSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then val else 0) = 0 :=
            h0 n _ (fun i => by simp [Fin.succ_ne_zero])
          simp only [↓reduceIte, hzero]; omega
        · intro k'
          have h0ne : (0 : Fin (n + 1)) ≠ k'.succ := fun h => Fin.succ_ne_zero k' h.symm
          simp only [h0ne, ↓reduceIte]
          have hcongr : (fun i : Fin n => if i.succ = k'.succ then val else 0) =
                        (fun i : Fin n => if i = k' then val else 0) := by
            funext i
            by_cases h : i = k'
            · subst h; simp
            · have h' : i.succ ≠ k'.succ := fun heq => h (Fin.succ_inj.mp heq)
              simp [h, h']
          rw [hcongr, ih k']; omega
    exact hgen 24 k
  have hpack_c : packBits24 (fun i : Fin 24 => c.testBit i.val) = c := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 24
    · exact packBits24_testBit (fun j : Fin 24 => c.testBit j.val) ⟨i, hi⟩
    · have hpow : 16777216 ≤ 2 ^ i := two_pow_le_of_le (a := 24) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBits24_lt _) hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc.1 hpow)]
  constructor
  · refine ⟨1, Or.inr rfl, ?_, ?_, ?_⟩
    · intro i; unfold shape3Vec
      by_cases hik : i = k
      · simp only [hik, ↓reduceIte]; cases c.testBit k.val <;> decide
      · simp only [hik, ↓reduceIte]; cases c.testBit i.val <;> decide
    · have hsum_s3 : intSum (shape3Vec c k) =
          intSum base + (if c.testBit k.val then 4 else -4) := by
        have hfn : shape3Vec c k = fun i => base i + if i = k then (if c.testBit k.val then 4 else -4) else 0 :=
          funext hdiff_pt
        rw [hfn, intSum_add, hsum_single]
      rw [hsum_s3]
      have hbase_sum := intSum24_pm1 (fun i : Fin 24 => c.testBit i.val)
      rw [hpack_c] at hbase_sum
      change intSum (fun i : Fin 24 => if c.testBit i.val then (-1 : Int) else 1) = _ at hbase_sum
      change (intSum (fun i : Fin 24 => if c.testBit i.val then (-1 : Int) else 1) +
              if c.testBit k.val then 4 else -4) % 8 = 4 * 1
      rw [hbase_sum]
      cases c.testBit k.val <;> simp <;> omega
    · have hcw : leechCodeword (shape3Vec c k) 1 = c := by
        have h1 : leechCodeword (shape3Vec c k) 1 = packBits24 (fun i : Fin 24 => c.testBit i.val) := by
          unfold leechCodeword
          refine congrArg packBits24 (funext fun i => ?_)
          unfold shape3Vec
          by_cases hik : i = k
          · subst hik; simp only [↓reduceIte]; cases c.testBit i.val <;> decide
          · simp only [hik, ↓reduceIte]; cases c.testBit i.val <;> decide
        rw [h1, hpack_c]
      rw [hcw]; exact hc
  · unfold intDot
    have hsq_pt : (fun i : Fin 24 => shape3Vec c k i * shape3Vec c k i) =
                  (fun i : Fin 24 => (1 : Int) + if i = k then 8 else 0) := by
      funext i; unfold shape3Vec
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte]; cases c.testBit i.val <;> decide
      · simp only [hik, ↓reduceIte]; cases c.testBit i.val <;> decide
    rw [hsq_pt, intSum_add (fun (_ : Fin 24) => (1 : Int)) (fun i : Fin 24 => if i = k then 8 else 0),
        hsum_single 8, intSum_const 24 1]
    decide

theorem shape3List_valid : ∀ v ∈ shape3List, inLeech v ∧ intDot 24 v v = 32 := by
  intro v hv
  unfold shape3List at hv
  rcases List.mem_flatMap.mp hv with ⟨m, hm, hvm⟩
  rcases List.mem_map.mp hvm with ⟨k, _, rfl⟩
  have ⟨hg, _, _, _⟩ := golayEncode_props (List.mem_range.mp hm)
  exact shape3Vec_valid hg k

theorem shape3List_pairwise : shape3List.Pairwise (fun u v => ∃ i : Fin 24, u i ≠ v i) := by
  unfold shape3List
  refine pairwise_flatMap ?_ ?_
  · intro m _
    refine pairwise_map_of_inj (shape3Vec (golayEncode m)) _ fin24List ?_
    exact fin24List_pairwise.imp (fun {k1 k2} hne => by
      refine ⟨k1, ?_⟩
      unfold shape3Vec
      simp only [↓reduceIte, hne]
      cases (golayEncode m).testBit k1.val <;> decide)
  · -- Cross-codeword distinctness: m1 < m2 ⇒ golayEncode m1 ≠ golayEncode m2 ⇒ codewords differ at some bit i!
    have hlift : ∀ L : List Nat, (∀ m ∈ L, m < 4096) → L.Pairwise (· < ·) →
        L.Pairwise (fun m1 m2 =>
          ∀ x ∈ fin24List.map (shape3Vec (golayEncode m1)),
          ∀ y ∈ fin24List.map (shape3Vec (golayEncode m2)),
          ∃ i : Fin 24, x i ≠ y i) := by
      intro L hL hP
      induction L with
      | nil => exact List.Pairwise.nil
      | cons m1 ms ih =>
        cases hP with
        | cons hm1 hms =>
          refine List.Pairwise.cons ?_ (ih (fun x hx => hL x (List.mem_cons_of_mem m1 hx)) hms)
          intro m2 hm2 x hx y hy
          rcases List.mem_map.mp hx with ⟨k1, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨k2, _, rfl⟩
          have ⟨hg1, hlow1, _, _⟩ := golayEncode_props (hL m1 List.mem_cons_self)
          have ⟨hg2, hlow2, _, _⟩ := golayEncode_props (hL m2 (List.mem_cons_of_mem m1 hm2))
          have hc_ne : golayEncode m1 ≠ golayEncode m2 := by
            intro heq
            have h1 := congrArg (fun z => z &&& 4095) heq
            rw [hlow1, hlow2] at h1
            exact Nat.ne_of_lt (hm1 m2 hm2) h1
          have hbit : ∃ i : Fin 24, (golayEncode m1).testBit i.val ≠ (golayEncode m2).testBit i.val := by
            rcases fin_exists_or_forall_not (fun i : Fin 24 => (golayEncode m1).testBit i.val ≠ (golayEncode m2).testBit i.val) with h | hnone
            · exact h
            · exfalso; apply hc_ne
              apply Nat.eq_of_testBit_eq; intro i
              by_cases hi : i < 24
              · exact Decidable.not_not.mp (hnone ⟨i, hi⟩)
              · have hpow : 16777216 ≤ 2 ^ i := two_pow_le_of_le (a := 24) (by omega)
                rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg1.1 hpow),
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg2.1 hpow)]
          rcases hbit with ⟨i, hi⟩
          refine ⟨i, ?_⟩
          -- Notice: bit=true ⇒ entry ∈ {-1, 3} (≡ 3 mod 4), bit=false ⇒ entry ∈ {1, -3} (≡ 1 mod 4)!
          unfold shape3Vec
          cases hb1 : (golayEncode m1).testBit i.val <;> cases hb2 : (golayEncode m2).testBit i.val
          · exact False.elim (hi (by rw [hb1, hb2]))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases h1 : i = k1
            · simp only [h1, ↓reduceIte]
              by_cases h2 : k1 = k2
              · simp only [h2, ↓reduceIte]; decide
              · simp only [h2, ↓reduceIte]; decide
            · simp only [h1, ↓reduceIte]
              by_cases h2 : i = k2
              · simp only [h2, ↓reduceIte]; decide
              · simp only [h2, ↓reduceIte]; decide
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases h1 : i = k1
            · simp only [h1, ↓reduceIte]
              by_cases h2 : k1 = k2
              · simp only [h2, ↓reduceIte]; decide
              · simp only [h2, ↓reduceIte]; decide
            · simp only [h1, ↓reduceIte]
              by_cases h2 : i = k2
              · simp only [h2, ↓reduceIte]; decide
              · simp only [h2, ↓reduceIte]; decide
          · exact False.elim (hi (by rw [hb1, hb2]))
    exact hlift (List.range 4096) (fun m hm => List.mem_range.mp hm) (pairwise_range_lt 4096)

/-- Complete explicit list of all 196,560 minimal vectors of `Λ₂₄` in `ℤ²⁴`. -/
def leechIntList : List (Fin 24 → Int) :=
  shape1List ++ (shape2List ++ shape3List)

theorem leechIntList_len : leechIntList.length = 196560 := by
  unfold leechIntList
  rw [List.length_append, List.length_append, shape1List_len, shape2List_len, shape3List_len]

theorem leechIntList_valid : ∀ v ∈ leechIntList, inLeech v ∧ intDot 24 v v = 32 := by
  intro v hv
  unfold leechIntList at hv
  rcases List.mem_append.mp hv with h1 | h23
  · exact shape1List_valid v h1
  · rcases List.mem_append.mp h23 with h2 | h3
    · exact shape2List_valid v h2
    · exact shape3List_valid v h3

theorem leechIntList_pairwise : leechIntList.Pairwise (fun u v => ∃ i : Fin 24, u i ≠ v i) := by
  -- Disjointness helpers between shapes
  have h12 : ∀ u ∈ shape1List, ∀ v ∈ shape2List, ∃ i : Fin 24, u i ≠ v i := by
    intro u hu v hv
    unfold shape1List at hu
    rcases List.mem_flatMap.mp hu with ⟨p, hp, hup⟩
    have hpp := List.all_eq_true.mp pairs24_props p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpp
    have hi24 : p.1 < 24 := by omega
    have hu_big : u ⟨p.1, hi24⟩ = 4 ∨ u ⟨p.1, hi24⟩ = -4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hup
      rcases hup with rfl | rfl | rfl | rfl <;> simp [shape1Vec]
    unfold shape2List at hv
    rcases List.mem_flatMap.mp hv with ⟨m, _, hvm⟩
    rcases List.mem_map.mp hvm with ⟨mask, _, rfl⟩
    refine ⟨⟨p.1, hi24⟩, ?_⟩
    unfold shape2Vec
    cases hb : (golayEncode m).testBit p.1
    · simp only [Bool.false_eq_true, ↓reduceIte]; rcases hu_big with h | h <;> rw [h] <;> decide
    · simp only [↓reduceIte]
      cases (if popcountN p.1 (golayEncode m) < 7 then mask.testBit (popcountN p.1 (golayEncode m)) else (popcountN 7 mask % 2 == 1)) <;>
        rcases hu_big with h | h <;> rw [h] <;> decide
  have h_even_odd : ∀ u v : Fin 24 → Int, u 0 % 2 = 0 → v 0 % 2 = 1 → ∃ i : Fin 24, u i ≠ v i := by
    intro u v hu hv; exact ⟨0, by omega⟩
  have h1_even : ∀ u ∈ shape1List, u 0 % 2 = 0 := by
    intro u hu
    unfold shape1List at hu
    rcases List.mem_flatMap.mp hu with ⟨p, _, hup⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hup
    rcases hup with rfl | rfl | rfl | rfl <;>
    · unfold shape1Vec
      dsimp only [Fin.val_zero]
      by_cases h1 : (0 : Nat) = p.1
      · simp only [h1, ↓reduceIte]; decide
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (0 : Nat) = p.2
        · simp only [h2, ↓reduceIte]; decide
        · simp only [h2, ↓reduceIte]; decide
  have h2_even : ∀ u ∈ shape2List, u 0 % 2 = 0 := by
    intro u hu
    unfold shape2List at hu
    rcases List.mem_flatMap.mp hu with ⟨m, _, hum⟩
    rcases List.mem_map.mp hum with ⟨mask, _, rfl⟩
    unfold shape2Vec
    change (if (golayEncode m).testBit 0 = true then
              (if (if popcountN 0 (golayEncode m) < 7 then mask.testBit (popcountN 0 (golayEncode m))
                   else (popcountN 7 mask % 2 == 1)) = true then (-2 : Int) else 2)
            else 0) % 2 = 0
    cases (golayEncode m).testBit 0
    · simp
    · simp only [↓reduceIte]
      generalize (if popcountN 0 (golayEncode m) < 7 then mask.testBit (popcountN 0 (golayEncode m))
                  else (popcountN 7 mask % 2 == 1)) = b
      cases b <;> decide
  have h3_odd : ∀ v ∈ shape3List, v 0 % 2 = 1 := by
    intro v hv
    unfold shape3List at hv
    rcases List.mem_flatMap.mp hv with ⟨m, _, hvm⟩
    rcases List.mem_map.mp hvm with ⟨k, _, rfl⟩
    unfold shape3Vec
    by_cases h0 : (0 : Fin 24) = k
    · simp only [h0, ↓reduceIte]
      generalize (golayEncode m).testBit k.val = b
      cases b <;> decide
    · simp only [h0, ↓reduceIte]
      generalize (golayEncode m).testBit (0 : Fin 24).val = b
      cases b <;> decide
  unfold leechIntList
  refine pairwise_append shape1List_pairwise (pairwise_append shape2List_pairwise shape3List_pairwise ?_) ?_
  · intro u hu v hv; exact h_even_odd u v (h2_even u hu) (h3_odd v hv)
  · intro u hu v hv
    rcases List.mem_append.mp hv with h2 | h3
    · exact h12 u hu v h2
    · exact h_even_odd u v (h1_even u hu) (h3_odd v h3)

-- ============================================================================
-- Section 5: Rational Orthogonal Embedding `M₂₄ : Λ₂₄ → S²³(K)` Over Every `OField K`
-- ============================================================================

/-- Block-Hadamard integer transform `diag(B₂, …, B₂)` (12 copies of `B₂`) on `ℤ²⁴`.
    Satisfies `dot24(B u, B v) = 2 * dot24(u, v)` identically. -/
def hadamard24 (u : Fin 24 → Int) : Fin 24 → Int :=
  fun i =>
    let p := i.val / 2
    if i.val % 2 = 0 then u ⟨2 * p, by omega⟩ + u ⟨2 * p + 1, by omega⟩
    else u ⟨2 * p, by omega⟩ - u ⟨2 * p + 1, by omega⟩

theorem intDot_hadamard24 (u v : Fin 24 → Int) :
    intDot 24 (hadamard24 u) (hadamard24 v) = 2 * intDot 24 u v := by
  have hpair : ∀ a b c d : Int, (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c + b * d) := by
    intro a b c d
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  -- Prove by pairing 12 blocks via foldl
  have hgo : ∀ (k : Nat) (hk : k ≤ 12),
      (List.range (2 * k)).foldl (fun acc j => acc + if h : j < 24 then hadamard24 u ⟨j, h⟩ * hadamard24 v ⟨j, h⟩ else 0) 0 =
      2 * (List.range (2 * k)).foldl (fun acc j => acc + if h : j < 24 then u ⟨j, h⟩ * v ⟨j, h⟩ else 0) 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hih := ih (by omega)
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, List.range_succ, List.range_succ,
          List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append,
          List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons,
          List.foldl_nil, List.foldl_nil, List.foldl_nil, List.foldl_nil]
      have hk0 : 2 * k < 24 := by omega
      have hk1 : 2 * k + 1 < 24 := by omega
      simp only [hk0, hk1, ↓reduceDIte, hih]
      have hh0 : hadamard24 u ⟨2 * k, hk0⟩ = u ⟨2 * k, hk0⟩ + u ⟨2 * k + 1, hk1⟩ := by
        unfold hadamard24
        have hm0 : (2 * k) % 2 = 0 := by omega
        have hd0 : 2 * ((2 * k) / 2) = 2 * k := by omega
        have hd0' : 2 * ((2 * k) / 2) + 1 = 2 * k + 1 := by omega
        simp only [hm0, ↓reduceIte]
        have e1 : (⟨2 * ((2 * k) / 2), by omega⟩ : Fin 24) = ⟨2 * k, hk0⟩ := Fin.ext hd0
        have e2 : (⟨2 * ((2 * k) / 2) + 1, by omega⟩ : Fin 24) = ⟨2 * k + 1, hk1⟩ := Fin.ext hd0'
        rw [e1, e2]
      have hh1 : hadamard24 u ⟨2 * k + 1, hk1⟩ = u ⟨2 * k, hk0⟩ - u ⟨2 * k + 1, hk1⟩ := by
        unfold hadamard24
        have hm1 : (2 * k + 1) % 2 ≠ 0 := by omega
        have hd1 : 2 * ((2 * k + 1) / 2) = 2 * k := by omega
        have hd1' : 2 * ((2 * k + 1) / 2) + 1 = 2 * k + 1 := by omega
        simp only [hm1, ↓reduceIte]
        have e1 : (⟨2 * ((2 * k + 1) / 2), by omega⟩ : Fin 24) = ⟨2 * k, hk0⟩ := Fin.ext hd1
        have e2 : (⟨2 * ((2 * k + 1) / 2) + 1, by omega⟩ : Fin 24) = ⟨2 * k + 1, hk1⟩ := Fin.ext hd1'
        rw [e1, e2]
      have hv0 : hadamard24 v ⟨2 * k, hk0⟩ = v ⟨2 * k, hk0⟩ + v ⟨2 * k + 1, hk1⟩ := by
        unfold hadamard24
        have hm0 : (2 * k) % 2 = 0 := by omega
        have hd0 : 2 * ((2 * k) / 2) = 2 * k := by omega
        have hd0' : 2 * ((2 * k) / 2) + 1 = 2 * k + 1 := by omega
        simp only [hm0, ↓reduceIte]
        have e1 : (⟨2 * ((2 * k) / 2), by omega⟩ : Fin 24) = ⟨2 * k, hk0⟩ := Fin.ext hd0
        have e2 : (⟨2 * ((2 * k) / 2) + 1, by omega⟩ : Fin 24) = ⟨2 * k + 1, hk1⟩ := Fin.ext hd0'
        rw [e1, e2]
      have hv1 : hadamard24 v ⟨2 * k + 1, hk1⟩ = v ⟨2 * k, hk0⟩ - v ⟨2 * k + 1, hk1⟩ := by
        unfold hadamard24
        have hm1 : (2 * k + 1) % 2 ≠ 0 := by omega
        have hd1 : 2 * ((2 * k + 1) / 2) = 2 * k := by omega
        have hd1' : 2 * ((2 * k + 1) / 2) + 1 = 2 * k + 1 := by omega
        simp only [hm1, ↓reduceIte]
        have e1 : (⟨2 * ((2 * k + 1) / 2), by omega⟩ : Fin 24) = ⟨2 * k, hk0⟩ := Fin.ext hd1
        have e2 : (⟨2 * ((2 * k + 1) / 2) + 1, by omega⟩ : Fin 24) = ⟨2 * k + 1, hk1⟩ := Fin.ext hd1'
        rw [e1, e2]
      rw [hh0, hh1, hv0, hv1]
      have hp := hpair (u ⟨2 * k, hk0⟩) (u ⟨2 * k + 1, hk1⟩) (v ⟨2 * k, hk0⟩) (v ⟨2 * k + 1, hk1⟩)
      omega
  have h24 := hgo 12 (Nat.le_refl 12)
  have hlink : ∀ (f : Fin 24 → Int),
      (List.range 24).foldl (fun acc j => acc + if h : j < 24 then f ⟨j, h⟩ else 0) 0 = intSum f := by
    intro f
    change 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
           f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 =
           f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 +
           (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + 0)))))))))))))))))))))))
    omega
  unfold intDot
  rw [← hlink (fun i => hadamard24 u i * hadamard24 v i), ← hlink (fun i => u i * v i)]
  exact h24

/-- Rational unit-sphere embedding of `Λ₂₄` into `S²³(K)` over any linearly ordered field `F : OField K`:
    `embedLeech24 F v = (1/8) • hadamard24 v`, using zero square roots. -/
def embedLeech24 {K : Type} (F : OField K) (v : Fin 24 → Int) : Fin 24 → K :=
  let inv8 := F.inv (F.toCRing.ofInt 8)
  fun i => F.mul inv8 (F.toCRing.ofInt (hadamard24 v i))

theorem ofInt_eight_ne_zero {K : Type} (F : OField K) : F.toCRing.ofInt 8 ≠ F.zero :=
  Ne.symm (F.toORing.rNMul_one_pos 8 (by decide)).2

theorem inv8_sq_mul_64 {K : Type} (F : OField K) :
    F.mul (F.mul (F.inv (F.toCRing.ofInt 8)) (F.inv (F.toCRing.ofInt 8))) (F.toCRing.ofInt 64) = F.one := by
  let inv8 := F.inv (F.toCRing.ofInt 8)
  have h8 : F.mul (F.toCRing.ofInt 8) inv8 = F.one := F.mul_inv_cancel _ (ofInt_eight_ne_zero F)
  have h8' : F.mul inv8 (F.toCRing.ofInt 8) = F.one := by rw [F.mul_comm]; exact h8
  have h64 : F.toCRing.ofInt 64 = F.mul (F.toCRing.ofInt 8) (F.toCRing.ofInt 8) := by
    rw [F.toCRing.ofInt_mul_ofInt]; rfl
  rw [h64]
  calc F.mul (F.mul inv8 inv8) (F.mul (F.toCRing.ofInt 8) (F.toCRing.ofInt 8))
      = F.mul inv8 (F.mul inv8 (F.mul (F.toCRing.ofInt 8) (F.toCRing.ofInt 8))) := F.mul_assoc _ _ _
    _ = F.mul inv8 (F.mul (F.mul inv8 (F.toCRing.ofInt 8)) (F.toCRing.ofInt 8)) := by
          rw [(F.mul_assoc inv8 (F.toCRing.ofInt 8) (F.toCRing.ofInt 8)).symm]
    _ = F.mul inv8 (F.mul F.one (F.toCRing.ofInt 8)) := by rw [h8']
    _ = F.mul inv8 (F.toCRing.ofInt 8) := by rw [F.one_mul]
    _ = F.one := h8'

theorem dot24_embedLeech24 {K : Type} (F : OField K) (u v : Fin 24 → Int) :
    F.toCRing.dot 24 (embedLeech24 F u) (embedLeech24 F v) =
    F.mul (F.mul (F.inv (F.toCRing.ofInt 8)) (F.inv (F.toCRing.ofInt 8)))
          (F.toCRing.ofInt (2 * intDot 24 u v)) := by
  let inv8 := F.inv (F.toCRing.ofInt 8)
  have hdot_int : ∀ (n : Nat) (a b : Fin n → Int),
      F.toCRing.dot n (fun i => F.mul inv8 (F.toCRing.ofInt (a i)))
                      (fun i => F.mul inv8 (F.toCRing.ofInt (b i))) =
      F.mul (F.mul inv8 inv8) (F.toCRing.ofInt (intDot n a b)) := by
    intro n a b
    unfold CRing.dot intDot
    induction n with
    | zero => simp [CRing.fSum, intSum, F.toCRing.ofInt_zero, F.toCRing.mul_zero]
    | succ n ih =>
      simp only [CRing.fSum, intSum, F.toCRing.ofInt_add]
      have hhead : F.mul (F.mul inv8 (F.toCRing.ofInt (a 0))) (F.mul inv8 (F.toCRing.ofInt (b 0))) =
          F.mul (F.mul inv8 inv8) (F.toCRing.ofInt (a 0 * b 0)) := by
        rw [← F.toCRing.ofInt_mul_ofInt]
        calc F.mul (F.mul inv8 (F.toCRing.ofInt (a 0))) (F.mul inv8 (F.toCRing.ofInt (b 0)))
            = F.mul inv8 (F.mul (F.toCRing.ofInt (a 0)) (F.mul inv8 (F.toCRing.ofInt (b 0)))) := F.mul_assoc _ _ _
          _ = F.mul inv8 (F.mul inv8 (F.mul (F.toCRing.ofInt (a 0)) (F.toCRing.ofInt (b 0)))) := by
                rw [← F.mul_assoc (F.toCRing.ofInt (a 0)) inv8, F.mul_comm (F.toCRing.ofInt (a 0)) inv8, F.mul_assoc]
          _ = F.mul (F.mul inv8 inv8) (F.mul (F.toCRing.ofInt (a 0)) (F.toCRing.ofInt (b 0))) := (F.mul_assoc _ _ _).symm
      rw [hhead, ih (fun i => a i.succ) (fun i => b i.succ), ← F.left_distrib]
  unfold embedLeech24
  rw [hdot_int 24 (hadamard24 u) (hadamard24 v), intDot_hadamard24]

/-- Explicit 196,560-vector Leech lattice `Λ₂₄` unit-sphere kissing configuration over any `OField K`. -/
def leech24Witness {K : Type} (F : OField K) : List (Fin 24 → K) :=
  leechIntList.map (embedLeech24 F)

theorem leech24_attained_ofield {K : Type} (F : OField K) :
    ∃ X : List (Fin 24 → K), IsUnitKissing 24 F X ∧ X.length = 196560 := by
  refine ⟨leech24Witness F, ⟨?_, ?_⟩, ?_⟩
  · -- Unit norm for all 196,560 vectors
    intro x hx
    unfold leech24Witness at hx
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    have ⟨_, hnorm⟩ := leechIntList_valid v hv
    rw [dot24_embedLeech24, hnorm]
    exact inv8_sq_mul_64 F
  · -- Pairwise 2 * ⟨a, b⟩ ≤ 1
    have hlift : ∀ (Ls : List (Fin 24 → Int)),
        (∀ v ∈ Ls, inLeech v ∧ intDot 24 v v = 32) →
        Ls.Pairwise (fun u v => ∃ i : Fin 24, u i ≠ v i) →
        (Ls.map (embedLeech24 F)).Pairwise
          (fun a b => F.toORing.le (F.toCRing.rZMul 2 (F.toCRing.dot 24 a b)) F.one) := by
      intro Ls hV hP
      induction Ls with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        cases hP with
        | cons hx hxs =>
          simp only [List.map_cons]
          refine List.Pairwise.cons ?_ (ih (fun v hv => hV v (List.mem_cons_of_mem x hv)) hxs)
          intro b hb
          rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
          have ⟨hux, hnx⟩ := hV x List.mem_cons_self
          have ⟨huy, hny⟩ := hV y (List.mem_cons_of_mem x hy)
          have hdot_le := inLeech_pairwise_dot hux huy hnx hny (hx y hy)
          rw [dot24_embedLeech24, ← F.toCRing.rZMul_mul_assoc_right, ← F.toCRing.ofInt_mul,
              F.toCRing.ofInt_mul_ofInt]
          have h4le : 2 * (2 * intDot 24 x y) ≤ 64 := by omega
          have hle_int := F.toORing.ofInt_le_ofInt h4le
          have hinv_sq : F.toORing.le F.zero (F.mul (F.inv (F.toCRing.ofInt 8)) (F.inv (F.toCRing.ofInt 8))) :=
            F.toORing.sq_nonneg _
          have hsub := F.toORing.sub_nonneg_of_le hle_int
          have hmul := F.toORing.mul_nonneg _ _ hinv_sq hsub
          rw [F.toCRing.mul_sub] at hmul
          have hle_prod := F.toORing.le_of_sub_nonneg hmul
          rw [inv8_sq_mul_64 F] at hle_prod
          exact hle_prod
    exact hlift leechIntList leechIntList_valid leechIntList_pairwise
  · simp [leech24Witness, leechIntList_len]

/-- **Headline Theorem (`kissing24_eq_196560_ofield`):**
    Over every linearly ordered field `F : OField K`, the 24D kissing number is exactly `196,560`. -/
theorem kissing24_eq_196560_ofield {K : Type} (F : OField K) :
    (∀ X : List (Fin 24 → K), IsUnitKissing 24 F X → X.length ≤ 196560) ∧
    (∃ X : List (Fin 24 → K), IsUnitKissing 24 F X ∧ X.length = 196560) :=
  ⟨kissing24_le_196560_ofield F, leech24_attained_ofield F⟩

/-- **Combined Headline Theorem (`kissing_8_and_24_ofield`):**
    Over every linearly ordered field `F : OField K`, `τ(8) = 240` and `τ(24) = 196,560`. -/
theorem kissing_8_and_24_ofield {K : Type} (F : OField K) :
    ((∀ X : List (Fin 8 → K), IsUnitKissing 8 F X → X.length ≤ 240) ∧
     (∃ X : List (Fin 8 → K), IsUnitKissing 8 F X ∧ X.length = 240)) ∧
    ((∀ X : List (Fin 24 → K), IsUnitKissing 24 F X → X.length ≤ 196560) ∧
     (∃ X : List (Fin 24 → K), IsUnitKissing 24 F X ∧ X.length = 196560)) :=
  ⟨kissing8_eq_240_ofield F, kissing24_eq_196560_ofield F⟩

end KissingOrderedField
