-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import UniversalGegenbauer

namespace KissingOrderedField

/-!
# Choice-Free, Zero-Mathlib Proof that the 8D Kissing Number Is 240 over Every Linearly Ordered Field

Proves:
- `kissing8_le_240_oring`: over every linearly ordered commutative ring `O : ORing R`,
  every finite unit-sphere kissing configuration in `R^8` has cardinality at most `240`.
- `e8_attained_ofield`: over every linearly ordered field `F : OField K`, there exists an
  explicit 240-vector unit-sphere kissing configuration in `K^8` (rational Hadamard-block
  realization of the `E₈` root system, requiring zero square roots).
- `kissing8_eq_240_ofield`: exact 8D kissing number `τ(8) = 240` over every `OField K`.

Zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/

-- ============================================================================
-- Section 1: Exact Degree-6 Odlyzko–Sloane / Levenshtein Polynomial for d = 8
-- ============================================================================

/-- Scaled degree-6 Delsarte polynomial for `d = 8`:
    `F₈(t) = 19353600 · (t + 1) · (2t + 1)² · t² · (2t - 1)`. -/
def polyF8 {R : Type} (C : CRing R) (t : R) : R :=
  let t2p1 := C.add (C.rZMul 2 t) C.one
  let t2m1 := C.sub (C.rZMul 2 t) C.one
  C.rNMul 19353600
    (C.mul (C.add t C.one)
      (C.mul (C.mul t2p1 t2p1)
        (C.mul (C.mul t t) t2m1)))

/-- `UPoly` representation of `polyF8`. -/
def polyF8UPoly : UPoly :=
  UPoly.scale 19353600
    (UPoly.mul [1, 1]
      (UPoly.mul (UPoly.mul [1, 2] [1, 2])
        (UPoly.mul (UPoly.mul [0, 1] [0, 1]) [-1, 2])))

/-- Exact positive integer Gegenbauer coefficients of `polyF8` in the `gegenQ 8` basis. -/
def coeffsF8 : List Nat :=
  [1451520, 11612160, 2592000, 224640, 7980, 144, 1]

theorem eval_polyF8UPoly {R : Type} (C : CRing R) (t : R) :
    UPoly.eval C polyF8UPoly t = polyF8 C t := by
  unfold polyF8UPoly polyF8
  simp only [UPoly.eval_scale, UPoly.eval_mul, UPoly.eval,
             C.ofInt_zero, C.ofInt_one, C.mul_zero, C.add_zero, C.zero_add, C.mul_one]
  have h2t : C.mul t (C.ofInt 2) = C.rZMul 2 t := by
    rw [C.mul_comm, C.ofInt_mul]
  have h2p1 : C.add C.one (C.mul t (C.ofInt 2)) = C.add (C.rZMul 2 t) C.one := by
    rw [h2t, C.add_comm]
  have h2m1 : C.add (C.ofInt (-1)) (C.mul t (C.ofInt 2)) = C.sub (C.rZMul 2 t) C.one := by
    rw [h2t, C.ofInt_neg, C.ofInt_one, C.add_comm]; rfl
  have ht1 : C.add C.one t = C.add t C.one := C.add_comm _ _
  rw [ht1, h2p1, h2m1]; rfl

theorem polyF8_trim_eq : UPoly.trim polyF8UPoly = UPoly.trim (gegenSumPoly 8 coeffsF8) := by
  decide +kernel

theorem polyF8_gegenQ_expansion {R : Type} (C : CRing R) (t : R) :
    polyF8 C t = gegenSum C 8 coeffsF8 t := by
  rw [← eval_polyF8UPoly, ← eval_gegenSumPoly]
  exact UPoly.eval_eq_of_trim_eq C polyF8_trim_eq t

theorem polyF8_diag {R : Type} (C : CRing R) :
    polyF8 C C.one = C.rNMul (1451520 * 240) C.one := by
  unfold polyF8
  dsimp only
  have h1p1 : C.add C.one C.one = C.ofInt 2 := by
    rw [← C.ofInt_one, ← C.ofInt_add]; rfl
  have h2p1 : C.add (C.rZMul 2 C.one) C.one = C.ofInt 3 := by
    show C.add (C.ofInt 2) C.one = C.ofInt 3
    rw [← C.ofInt_one, ← C.ofInt_add]; rfl
  have h2m1 : C.sub (C.rZMul 2 C.one) C.one = C.ofInt 1 := by
    show C.add (C.ofInt 2) (C.neg C.one) = C.ofInt 1
    rw [← C.ofInt_one, ← C.ofInt_neg, ← C.ofInt_add]; rfl
  rw [h1p1, h2p1, h2m1, C.mul_one, ← C.ofInt_one,
      C.ofInt_mul_ofInt, C.ofInt_mul_ofInt, C.ofInt_mul_ofInt, C.ofInt_mul_ofInt]
  have h18 : C.ofInt (2 * (3 * 3 * (1 * 1))) = C.rNMul 18 C.one := rfl
  rw [h18, C.ofInt_one, ← C.rNMul_mul_left]

theorem polyF8_nonpos_oring {R : Type} (O : ORing R) (t : R)
    (hlo : O.le O.zero (O.add t O.one))
    (hhi : O.le (O.toCRing.rZMul 2 t) O.one) :
    O.le (polyF8 O.toCRing t) O.zero := by
  unfold polyF8
  have hsq1 : O.le O.zero (O.mul (O.add (O.toCRing.rZMul 2 t) O.one) (O.add (O.toCRing.rZMul 2 t) O.one)) :=
    O.sq_nonneg _
  have hsq2 : O.le O.zero (O.mul t t) := O.sq_nonneg t
  have hle0 : O.le (O.toCRing.sub (O.toCRing.rZMul 2 t) O.one) O.zero := O.sub_nonpos_of_le hhi
  have hp1 : O.le (O.mul (O.mul t t) (O.toCRing.sub (O.toCRing.rZMul 2 t) O.one)) O.zero :=
    O.mul_nonpos_of_nonneg_of_nonpos hsq2 hle0
  have hp2 : O.le (O.mul (O.mul (O.add (O.toCRing.rZMul 2 t) O.one) (O.add (O.toCRing.rZMul 2 t) O.one))
                         (O.mul (O.mul t t) (O.toCRing.sub (O.toCRing.rZMul 2 t) O.one))) O.zero :=
    O.mul_nonpos_of_nonneg_of_nonpos hsq1 hp1
  have hp3 : O.le (O.mul (O.add t O.one)
                         (O.mul (O.mul (O.add (O.toCRing.rZMul 2 t) O.one) (O.add (O.toCRing.rZMul 2 t) O.one))
                                (O.mul (O.mul t t) (O.toCRing.sub (O.toCRing.rZMul 2 t) O.one)))) O.zero :=
    O.mul_nonpos_of_nonneg_of_nonpos hlo hp2
  have hsc := O.rNMul_le_rNMul_left 19353600 hp3
  rw [O.toCRing.rNMul_of_zero] at hsc
  exact hsc

/-- **Theorem (`kissing8_le_240_oring`):** Over every linearly ordered commutative ring `O : ORing R`,
    every finite unit-sphere kissing configuration in `R^8` has at most `240` vectors. -/
theorem kissing8_le_240_oring {R : Type} (O : ORing R)
    (X : List (Fin 8 → R)) (hK : IsUnitKissingRing 8 O X) :
    X.length ≤ 240 :=
  delsarte_upper_bound_oring O 8 (by decide) 1451520 240 (by decide)
    [11612160, 2592000, 224640, 7980, 144, 1]
    (polyF8 O.toCRing)
    (polyF8_gegenQ_expansion O.toCRing)
    (polyF8_diag O.toCRing)
    (polyF8_nonpos_oring O)
    X hK

/-- Field-level upper bound `τ(8) ≤ 240` over every linearly ordered field `F : OField K`. -/
theorem kissing8_le_240_ofield {K : Type} (F : OField K)
    (X : List (Fin 8 → K)) (hK : IsUnitKissing 8 F X) :
    X.length ≤ 240 :=
  kissing8_le_240_oring F.toORing X hK

/-- Concrete ordered-ring instantiation at `Int` (`intORing`). -/
theorem kissing8_le_240_int (X : List (Fin 8 → Int)) (hK : IsUnitKissingRing 8 intORing X) :
    X.length ≤ 240 :=
  kissing8_le_240_oring intORing X hK

-- ============================================================================
-- Section 2: Constructive Rational `E₈` Root System Witness (240 Unit Vectors)
-- ============================================================================

/-- Integer sum over `Fin n`. -/
def intSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + intSum (fun i => f i.succ)

/-- Integer Euclidean inner product in `ℤ^n`. -/
def intDot (n : Nat) (u v : Fin n → Int) : Int :=
  intSum (fun i => u i * v i)

theorem intSum_add {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i + g i) = intSum f + intSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem intSum_sub {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i - g i) = intSum f - intSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem intSum_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ intSum f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [intSum]
    exact Int.add_nonneg (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

theorem intSum_ge_single {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) (j : Fin n) :
    f j ≤ intSum f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [intSum]
    refine Fin.cases ?_ ?_ j
    · have hr := intSum_nonneg (fun i : Fin n => f i.succ) (fun i => h i.succ)
      omega
    · intro k
      have hk := ih (fun i => f i.succ) (fun i => h i.succ) k
      have h0 := h 0
      omega

theorem intSum_ge_pair {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i)
    (j1 j2 : Fin n) (hne : j1 ≠ j2) :
    f j1 + f j2 ≤ intSum f := by
  induction n with
  | zero => exact Fin.elim0 j1
  | succ n ih =>
    simp only [intSum]
    revert hne
    refine Fin.cases ?_ ?_ j1
    · refine Fin.cases ?_ ?_ j2
      · intro hne; exact False.elim (hne rfl)
      · intro k2 _
        have hk2 := intSum_ge_single (fun i : Fin n => f i.succ) (fun i => h i.succ) k2
        omega
    · intro k1
      refine Fin.cases ?_ ?_ j2
      · intro _
        have hk1 := intSum_ge_single (fun i : Fin n => f i.succ) (fun i => h i.succ) k1
        omega
      · intro k2 hne
        have hne' : k1 ≠ k2 := fun heq => hne (by rw [heq])
        have hpair := ih (fun i => f i.succ) (fun i => h i.succ) k1 k2 hne'
        have h0 := h 0
        omega

theorem intDot_sub_self (n : Nat) (u v : Fin n → Int) :
    intDot n (fun i => u i - v i) (fun i => u i - v i) =
    intDot n u u + intDot n v v - 2 * intDot n u v := by
  unfold intDot
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    have hrest := ih (fun i => u i.succ) (fun i => v i.succ)
    have h0 : (u 0 - v 0) * (u 0 - v 0) = u 0 * u 0 + v 0 * v 0 - 2 * (u 0 * v 0) := by
      have h1 : (u 0 - v 0) * (u 0 - v 0) = u 0 * u 0 - u 0 * v 0 - (v 0 * u 0 - v 0 * v 0) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      rw [h1, Int.mul_comm (v 0) (u 0)]
      omega
    rw [h0, hrest]
    omega

/-- Scaled `2 E₈` lattice predicate in `ℤ^8`: all coordinates have identical parity
    and their sum is divisible by `4`. Minimum nonzero squared norm is `8`. -/
def in2E8 (u : Fin 8 → Int) : Prop :=
  (∀ i : Fin 8, u i % 2 = u 0 % 2) ∧ intSum u % 4 = 0

theorem in2E8_sub {u v : Fin 8 → Int} (hu : in2E8 u) (hv : in2E8 v) :
    in2E8 (fun i => u i - v i) := by
  constructor
  · intro i
    dsimp only
    have hi := hu.1 i
    have hvi := hv.1 i
    omega
  · rw [intSum_sub]
    have hsu := hu.2
    have hsv := hv.2
    omega

/-- Constructive finite dichotomy over `Fin n` (zero `Classical.choice`). -/
theorem fin_exists_or_forall_not {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    (∃ k : Fin n, P k) ∨ (∀ k : Fin n, ¬ P k) := by
  induction n with
  | zero => exact Or.inr (fun k => Fin.elim0 k)
  | succ n ih =>
    by_cases h0 : P 0
    · exact Or.inl ⟨0, h0⟩
    · rcases ih (fun i => P i.succ) with ⟨k, hk⟩ | hall
      · exact Or.inl ⟨k.succ, hk⟩
      · exact Or.inr (fun k => Fin.cases h0 hall k)

theorem in2E8_min_norm {u : Fin 8 → Int} (hu : in2E8 u) (hnz : ∃ i : Fin 8, u i ≠ 0) :
    8 ≤ intDot 8 u u := by
  by_cases hpar : u 0 % 2 = 0
  · -- All coordinates even: u i = 2 * a i, and 4 ∣ ∑ u i ⇒ 2 ∣ ∑ a i
    have heven : ∀ i : Fin 8, u i % 2 = 0 := fun i => by rw [hu.1 i, hpar]
    rcases hnz with ⟨j, hj⟩
    by_cases hbig : 4 ≤ u j ∨ u j ≤ -4
    · have hsqj : 16 ≤ u j * u j := by
        rcases hbig with h1 | h1
        · exact Int.mul_le_mul h1 h1 (by omega) (by omega)
        · have hneg : 4 ≤ -u j := by omega
          have hm := Int.mul_le_mul hneg hneg (by omega) (by omega)
          have heq : (-u j) * (-u j) = u j * u j := Int.neg_mul_neg _ _
          omega
      have hge := intSum_ge_single (fun i => u i * u i) (fun i => intORing.sq_nonneg (u i)) j
      unfold intDot; omega
    · -- |u j| = 2 (since u j is nonzero and even); there must be another nonzero coordinate.
      have huj2 : u j = 2 ∨ u j = -2 := by have := heven j; omega
      have hother : ∃ k : Fin 8, k ≠ j ∧ u k ≠ 0 := by
        rcases fin_exists_or_forall_not (fun k : Fin 8 => k ≠ j ∧ u k ≠ 0) with h | hnone
        · exact h
        · have hall0 : ∀ k : Fin 8, k ≠ j → u k = 0 := by
            intro k hkj
            by_cases hk0 : u k = 0
            · exact hk0
            · exact False.elim (hnone k ⟨hkj, hk0⟩)
          have hsum_eq : intSum u = u j := by
            have hgen : ∀ (n : Nat) (f : Fin n → Int) (j : Fin n),
                (∀ k : Fin n, k ≠ j → f k = 0) → intSum f = f j := by
              intro n f j h0
              induction n with
              | zero => exact Fin.elim0 j
              | succ n ih =>
                simp only [intSum]
                revert h0
                refine Fin.cases ?_ ?_ j
                · intro h0
                  have hrest : intSum (fun i : Fin n => f i.succ) = 0 := by
                    have hzero : ∀ (m : Nat) (g : Fin m → Int), (∀ i, g i = 0) → intSum g = 0 := by
                      intro m g hg
                      induction m with
                      | zero => rfl
                      | succ m ihm => simp [intSum, hg 0, ihm _ (fun i => hg i.succ)]
                    exact hzero n _ (fun i => h0 i.succ (Fin.succ_ne_zero i))
                  omega
                · intro j' h0
                  have hf0 : f 0 = 0 := h0 0 (fun h => Fin.succ_ne_zero j' h.symm)
                  have hrest := ih (fun i => f i.succ) j' (fun k hk => h0 k.succ (fun h => hk (Fin.succ_inj.mp h)))
                  omega
            exact hgen 8 u j hall0
          have h4 := hu.2
          rw [hsum_eq] at h4
          omega
      rcases hother with ⟨k, hkj, huk⟩
      have hsqj : 4 ≤ u j * u j := by rcases huj2 with h | h <;> simp [h]
      have hsqk : 4 ≤ u k * u k := by
        have hk2 := heven k
        by_cases hpos : 2 ≤ u k
        · exact Int.mul_le_mul hpos hpos (by omega) (by omega)
        · have hneg : 2 ≤ -u k := by omega
          have hm := Int.mul_le_mul hneg hneg (by omega) (by omega)
          have heq : (-u k) * (-u k) = u k * u k := Int.neg_mul_neg _ _
          omega
      have hpair := intSum_ge_pair (fun i => u i * u i) (fun i => intORing.sq_nonneg (u i)) j k (Ne.symm hkj)
      unfold intDot; omega
  · -- All coordinates odd: each u i ^ 2 ≥ 1, so sum ≥ 8!
    have hsq1 : ∀ i : Fin 8, 1 ≤ u i * u i := by
      intro i
      have hi := hu.1 i
      have hne : u i ≠ 0 := by omega
      by_cases hpos : 1 ≤ u i
      · exact Int.mul_le_mul hpos hpos (by omega) (by omega)
      · have hneg : 1 ≤ -u i := by omega
        have hm := Int.mul_le_mul hneg hneg (by omega) (by omega)
        have heq : (-u i) * (-u i) = u i * u i := Int.neg_mul_neg _ _
        omega
    unfold intDot
    have hsum8 : ∀ (n : Nat) (f : Fin n → Int), (∀ i, 1 ≤ f i) → (n : Int) ≤ intSum f := by
      intro n f hf
      induction n with
      | zero => exact Int.le_refl 0
      | succ n ih =>
        simp only [intSum]
        have h0 := hf 0
        have hr := ih (fun i => f i.succ) (fun i => hf i.succ)
        omega
    exact hsum8 8 (fun i => u i * u i) hsq1

theorem in2E8_pairwise_dot {u v : Fin 8 → Int}
    (hu : in2E8 u) (hv : in2E8 v)
    (hnu : intDot 8 u u = 8) (hnv : intDot 8 v v = 8)
    (hne : ∃ i : Fin 8, u i ≠ v i) :
    2 * intDot 8 u v ≤ 8 := by
  have hsub := in2E8_sub hu hv
  have hnz : ∃ i : Fin 8, u i - v i ≠ 0 := by
    rcases hne with ⟨i, hi⟩; exact ⟨i, by omega⟩
  have hmin := in2E8_min_norm hsub hnz
  rw [intDot_sub_self, hnu, hnv] at hmin
  omega

-- ============================================================================
-- Explicit 240-Vector List in `2 E₈` (112 Type-1 + 128 Type-2)
-- ============================================================================

/-- Type-1 vector of `2 E₈`: `(±2, ±2, 0⁶)` at positions `i < j`. -/
def e8Type1Vec (i j : Nat) (s1 s2 : Int) : Fin 8 → Int :=
  fun k => if k.val = i then s1 else if k.val = j then s2 else 0

/-- Type-2 vector of `2 E₈`: `(±1)⁸` determined by a 7-bit mask `m < 128`
    (the 8th sign enforces an even number of `-1`s so `4 ∣ ∑ uᵢ`). -/
def e8Type2Vec (m : Nat) : Fin 8 → Int :=
  fun k =>
    if k.val < 7 then
      if (m >>> k.val) &&& 1 = 1 then -1 else 1
    else
      let parity :=
        (((m >>> 0) &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
         ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1)) % 2
      if parity = 1 then -1 else 1

/-- Explicit list of all 28 pairs `(i, j)` with `0 ≤ i < j < 8`. -/
def pairs8 : List (Nat × Nat) :=
  (List.range 8).flatMap (fun i => (List.range 8).filterMap (fun j => if i < j then some (i, j) else none))

/-- Explicit list of 112 Type-1 tuples `(i, j, s1, s2)` for `2 E₈`. -/
def e8Type1Params : List (Nat × Nat × Int × Int) :=
  pairs8.flatMap (fun p =>
    [(p.1, p.2, 2, 2), (p.1, p.2, 2, -2), (p.1, p.2, -2, 2), (p.1, p.2, -2, -2)])

/-- Explicit list of all 240 integer vectors (as 8-element `List Int` for decidable equality) of `2 E₈`. -/
def vec8ToList (u : Fin 8 → Int) : List Int :=
  [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7]

def listToVec8 (L : List Int) : Fin 8 → Int :=
  fun i => L.getD i.val 0

def e8IntRaw : List (List Int) :=
  e8Type1Params.map (fun t => vec8ToList (e8Type1Vec t.1 t.2.1 t.2.2.1 t.2.2.2)) ++
  (List.range 128).map (fun m => vec8ToList (e8Type2Vec m))

def checkIn2E8Norm8 (L : List Int) : Bool :=
  L.length == 8 &&
  let p := (L.getD 0 0) % 2
  L.all (fun x => x % 2 == p) &&
  (L.foldl (fun acc x => acc + x) 0) % 4 == 0 &&
  (L.foldl (fun acc x => acc + x * x) 0) == 8

def listNodupBool {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => x == y)) && listNodupBool xs

theorem e8IntRaw_len : e8IntRaw.length = 240 := by decide +kernel

theorem e8IntRaw_valid : e8IntRaw.all checkIn2E8Norm8 = true := by decide +kernel

theorem e8IntRaw_nodup : listNodupBool e8IntRaw = true := by decide +kernel

private theorem checkIn2E8Norm8_sound (L : List Int) (h : checkIn2E8Norm8 L = true) :
    in2E8 (listToVec8 L) ∧ intDot 8 (listToVec8 L) (listToVec8 L) = 8 := by
  unfold checkIn2E8Norm8 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hlen, ⟨hall, hsum⟩, hsq⟩
  rcases L with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | (simp only [List.length_nil, List.length_cons] at hlen; exact absurd hlen (by decide))
    | (simp only [List.length_nil, List.length_cons] at hlen; exact absurd (Nat.le_of_eq hlen) (by intro h; exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))))))))
    | (simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hall
       simp only [List.foldl_cons, List.foldl_nil] at hsum hsq
       refine ⟨⟨?_, ?_⟩, ?_⟩
       · intro i
         match i with
         | ⟨0, _⟩ => simp [listToVec8, List.getD]
         | ⟨1, _⟩ => simp [listToVec8, List.getD, hall]
         | ⟨2, _⟩ => simp [listToVec8, List.getD, hall]
         | ⟨3, _⟩ => simp [listToVec8, List.getD, hall]
         | ⟨4, _⟩ => simp [listToVec8, List.getD, hall]
         | ⟨5, _⟩ => simp [listToVec8, List.getD, hall]
         | ⟨6, _⟩ => simp [listToVec8, List.getD, hall]
         | ⟨7, _⟩ => simp [listToVec8, List.getD, hall]
       · change (a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + 0)))))))) % 4 = 0; omega
       · change a0 * a0 + (a1 * a1 + (a2 * a2 + (a3 * a3 + (a4 * a4 + (a5 * a5 + (a6 * a6 + (a7 * a7 + 0))))))) = 8; omega)

private theorem listInt_beq_refl : ∀ (L : List Int), (L == L) = true
  | [] => rfl
  | x :: xs => by
      show (x == x && (xs == xs)) = true
      have hx : (x == x) = true := by
        show (decide (x = x)) = true
        exact decide_eq_true rfl
      rw [hx, listInt_beq_refl xs]; rfl

private theorem pairwise_ne_of_nodupBool (Ls : List (List Int))
    (hnd : listNodupBool Ls = true) (hlen : ∀ L ∈ Ls, L.length = 8) :
    Ls.Pairwise (fun L1 L2 => ∃ i : Fin 8, listToVec8 L1 i ≠ listToVec8 L2 i) := by
  induction Ls with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    unfold listNodupBool at hnd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnd
    refine List.Pairwise.cons ?_ (ih hnd.2 (fun L hL => hlen L (List.mem_cons_of_mem x hL)))
    intro y hy
    have hne : x ≠ y := by
      intro heq
      subst heq
      have hany : xs.any (fun z => x == z) = true := List.any_eq_true.mpr ⟨x, hy, listInt_beq_refl x⟩
      rw [hnd.1] at hany
      exact Bool.false_ne_true hany
    have hx8 := hlen x List.mem_cons_self
    have hy8 := hlen y (List.mem_cons_of_mem x hy)
    -- Constructively find first differing index among 0..7!
    have hdiff : ∀ (k : Nat) (hk : k ≤ 8),
        (∃ i : Fin 8, i.val < k ∧ listToVec8 x i ≠ listToVec8 y i) ∨
        (∀ i : Fin 8, i.val < k → x.getD i.val 0 = y.getD i.val 0) := by
      intro k
      induction k with
      | zero => intro _; exact Or.inr (fun i hi => absurd hi (Nat.not_lt_zero _))
      | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨i, hilt, hne'⟩ | hall
        · exact Or.inl ⟨i, Nat.lt_succ_of_lt hilt, hne'⟩
        · by_cases hk_eq : x.getD k 0 = y.getD k 0
          · exact Or.inr (fun i hi => by
              by_cases hik : i.val = k
              · rw [hik]; exact hk_eq
              · exact hall i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hik))
          · exact Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hk_eq⟩
    rcases hdiff 8 (Nat.le_refl 8) with ⟨i, _, hne'⟩ | hall
    · exact ⟨i, hne'⟩
    · -- All 8 coordinates agree and both lists have length 8 ⇒ x = y, contradicting hne.
      have heq : x = y := by
        have hlist : ∀ (n : Nat) (a b : List Int),
            a.length = n → b.length = n →
            (∀ i : Nat, i < n → a.getD i 0 = b.getD i 0) → a = b := by
          intro n
          induction n with
          | zero =>
            intro a b ha hb _
            cases a with
            | nil => cases b with
              | nil => rfl
              | cons _ _ => exact absurd hb (Nat.succ_ne_zero _)
            | cons _ _ => exact absurd ha (Nat.succ_ne_zero _)
          | succ n ih =>
            intro a b ha hb hget
            cases a with
            | nil => exact absurd ha (Nat.succ_ne_zero _).symm
            | cons ah at_ =>
              cases b with
              | nil => exact absurd hb (Nat.succ_ne_zero _).symm
              | cons bh bt_ =>
                have h0 : ah = bh := hget 0 (Nat.succ_pos n)
                have ht : at_ = bt_ := ih at_ bt_ (Nat.succ.inj ha) (Nat.succ.inj hb)
                  (fun i hi => hget (i + 1) (Nat.succ_lt_succ hi))
                rw [h0, ht]
        exact hlist 8 x y hx8 hy8 (fun i hi => hall ⟨i, hi⟩ hi)
      exact False.elim (hne heq)

-- ============================================================================
-- Section 3: Rational Orthogonal Embedding `M₈ : 2 E₈ → S⁷(K)` Over Every `OField K`
-- ============================================================================

/-- Block-Hadamard integer transform `diag(B₂, B₂, B₂, B₂)` on `ℤ^8` where `B₂ = [[1, 1], [1, -1]]`.
    Satisfies `dot(B u, B v) = 2 * dot(u, v)` identically. -/
def hadamard8 (u : Fin 8 → Int) : Fin 8 → Int
  | ⟨0, _⟩ => u 0 + u 1
  | ⟨1, _⟩ => u 0 - u 1
  | ⟨2, _⟩ => u 2 + u 3
  | ⟨3, _⟩ => u 2 - u 3
  | ⟨4, _⟩ => u 4 + u 5
  | ⟨5, _⟩ => u 4 - u 5
  | ⟨6, _⟩ => u 6 + u 7
  | ⟨7, _⟩ => u 6 - u 7

theorem intDot_hadamard8 (u v : Fin 8 → Int) :
    intDot 8 (hadamard8 u) (hadamard8 v) = 2 * intDot 8 u v := by
  have hpair : ∀ a b c d : Int, (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c + b * d) := by
    intro a b c d
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hL : intDot 8 (hadamard8 u) (hadamard8 v) =
      ((u 0 + u 1) * (v 0 + v 1) + (u 0 - u 1) * (v 0 - v 1)) +
      ((u 2 + u 3) * (v 2 + v 3) + (u 2 - u 3) * (v 2 - v 3)) +
      ((u 4 + u 5) * (v 4 + v 5) + (u 4 - u 5) * (v 4 - v 5)) +
      ((u 6 + u 7) * (v 6 + v 7) + (u 6 - u 7) * (v 6 - v 7)) := by
    change (u 0 + u 1) * (v 0 + v 1) + ((u 0 - u 1) * (v 0 - v 1) +
           ((u 2 + u 3) * (v 2 + v 3) + ((u 2 - u 3) * (v 2 - v 3) +
           ((u 4 + u 5) * (v 4 + v 5) + ((u 4 - u 5) * (v 4 - v 5) +
           ((u 6 + u 7) * (v 6 + v 7) + ((u 6 - u 7) * (v 6 - v 7) + 0))))))) = _
    omega
  have hR : intDot 8 u v =
      (u 0 * v 0 + u 1 * v 1) + (u 2 * v 2 + u 3 * v 3) +
      (u 4 * v 4 + u 5 * v 5) + (u 6 * v 6 + u 7 * v 7) := by
    change u 0 * v 0 + (u 1 * v 1 + (u 2 * v 2 + (u 3 * v 3 +
           (u 4 * v 4 + (u 5 * v 5 + (u 6 * v 6 + (u 7 * v 7 + 0))))))) = _
    omega
  rw [hL, hR, hpair (u 0) (u 1) (v 0) (v 1), hpair (u 2) (u 3) (v 2) (v 3),
      hpair (u 4) (u 5) (v 4) (v 5), hpair (u 6) (u 7) (v 6) (v 7)]
  omega

/-- Rational unit-sphere embedding of `2 E₈` into `S⁷(K)` over any linearly ordered field `F : OField K`:
    `embedE8 F u = (1/4) • hadamard8 u`, using zero square roots. -/
def embedE8 {K : Type} (F : OField K) (u : Fin 8 → Int) : Fin 8 → K :=
  let inv4 := F.inv (F.toCRing.ofInt 4)
  fun i => F.mul inv4 (F.toCRing.ofInt (hadamard8 u i))

theorem ofInt_four_ne_zero {K : Type} (F : OField K) : F.toCRing.ofInt 4 ≠ F.zero := by
  have h := F.toORing.rNMul_one_pos 4 (by decide)
  exact Ne.symm h.2

theorem dot8_embedE8 {K : Type} (F : OField K) (u v : Fin 8 → Int) :
    F.toCRing.dot 8 (embedE8 F u) (embedE8 F v) =
    F.mul (F.mul (F.inv (F.toCRing.ofInt 4)) (F.inv (F.toCRing.ofInt 4)))
          (F.toCRing.ofInt (2 * intDot 8 u v)) := by
  let inv4 := F.inv (F.toCRing.ofInt 4)
  have hdot_int : ∀ (n : Nat) (a b : Fin n → Int),
      F.toCRing.dot n (fun i => F.mul inv4 (F.toCRing.ofInt (a i)))
                      (fun i => F.mul inv4 (F.toCRing.ofInt (b i))) =
      F.mul (F.mul inv4 inv4) (F.toCRing.ofInt (intDot n a b)) := by
    intro n a b
    unfold CRing.dot intDot
    induction n with
    | zero => simp [CRing.fSum, intSum, F.toCRing.ofInt_zero, F.toCRing.mul_zero]
    | succ n ih =>
      simp only [CRing.fSum, intSum, F.toCRing.ofInt_add]
      have hhead : F.mul (F.mul inv4 (F.toCRing.ofInt (a 0))) (F.mul inv4 (F.toCRing.ofInt (b 0))) =
          F.mul (F.mul inv4 inv4) (F.toCRing.ofInt (a 0 * b 0)) := by
        rw [← F.toCRing.ofInt_mul_ofInt]
        calc F.mul (F.mul inv4 (F.toCRing.ofInt (a 0))) (F.mul inv4 (F.toCRing.ofInt (b 0)))
            = F.mul inv4 (F.mul (F.toCRing.ofInt (a 0)) (F.mul inv4 (F.toCRing.ofInt (b 0)))) := F.mul_assoc _ _ _
          _ = F.mul inv4 (F.mul inv4 (F.mul (F.toCRing.ofInt (a 0)) (F.toCRing.ofInt (b 0)))) := by
                rw [← F.mul_assoc (F.toCRing.ofInt (a 0)) inv4, F.mul_comm (F.toCRing.ofInt (a 0)) inv4, F.mul_assoc]
          _ = F.mul (F.mul inv4 inv4) (F.mul (F.toCRing.ofInt (a 0)) (F.toCRing.ofInt (b 0))) := (F.mul_assoc _ _ _).symm
      rw [hhead, ih (fun i => a i.succ) (fun i => b i.succ), ← F.left_distrib]
  unfold embedE8
  rw [hdot_int 8 (hadamard8 u) (hadamard8 v), intDot_hadamard8]

theorem inv4_sq_mul_16 {K : Type} (F : OField K) :
    F.mul (F.mul (F.inv (F.toCRing.ofInt 4)) (F.inv (F.toCRing.ofInt 4))) (F.toCRing.ofInt 16) = F.one := by
  let inv4 := F.inv (F.toCRing.ofInt 4)
  have h4 : F.mul (F.toCRing.ofInt 4) inv4 = F.one := F.mul_inv_cancel _ (ofInt_four_ne_zero F)
  have h4' : F.mul inv4 (F.toCRing.ofInt 4) = F.one := by rw [F.mul_comm]; exact h4
  have h16 : F.toCRing.ofInt 16 = F.mul (F.toCRing.ofInt 4) (F.toCRing.ofInt 4) := by
    rw [F.toCRing.ofInt_mul_ofInt]; rfl
  rw [h16]
  calc F.mul (F.mul inv4 inv4) (F.mul (F.toCRing.ofInt 4) (F.toCRing.ofInt 4))
      = F.mul inv4 (F.mul inv4 (F.mul (F.toCRing.ofInt 4) (F.toCRing.ofInt 4))) := F.mul_assoc _ _ _
    _ = F.mul inv4 (F.mul (F.mul inv4 (F.toCRing.ofInt 4)) (F.toCRing.ofInt 4)) := by
          rw [(F.mul_assoc inv4 (F.toCRing.ofInt 4) (F.toCRing.ofInt 4)).symm]
    _ = F.mul inv4 (F.mul F.one (F.toCRing.ofInt 4)) := by rw [h4']
    _ = F.mul inv4 (F.toCRing.ofInt 4) := by rw [F.one_mul]
    _ = F.one := h4'

/-- Explicit 240-vector `E₈` unit-sphere kissing configuration over any `OField K`. -/
def e8Witness {K : Type} (F : OField K) : List (Fin 8 → K) :=
  e8IntRaw.map (fun L => embedE8 F (listToVec8 L))

theorem e8_attained_ofield {K : Type} (F : OField K) :
    ∃ X : List (Fin 8 → K), IsUnitKissing 8 F X ∧ X.length = 240 := by
  refine ⟨e8Witness F, ⟨?_, ?_⟩, ?_⟩
  · -- Unit norm for all 240 vectors
    intro x hx
    unfold e8Witness at hx
    rcases List.mem_map.mp hx with ⟨L, hL, rfl⟩
    have hchk : checkIn2E8Norm8 L = true := List.all_eq_true.mp e8IntRaw_valid L hL
    have ⟨_, hnorm⟩ := checkIn2E8Norm8_sound L hchk
    rw [dot8_embedE8, hnorm]
    exact inv4_sq_mul_16 F
  · -- Pairwise 2 * ⟨a, b⟩ ≤ 1
    have hlen8 : ∀ L ∈ e8IntRaw, L.length = 8 := by
      intro L hL
      have hchk : checkIn2E8Norm8 L = true := List.all_eq_true.mp e8IntRaw_valid L hL
      unfold checkIn2E8Norm8 at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      exact hchk.1
    have hpair_ne := pairwise_ne_of_nodupBool e8IntRaw e8IntRaw_nodup hlen8
    have hvalid_mem : ∀ L ∈ e8IntRaw, in2E8 (listToVec8 L) ∧ intDot 8 (listToVec8 L) (listToVec8 L) = 8 :=
      fun L hL => checkIn2E8Norm8_sound L (List.all_eq_true.mp e8IntRaw_valid L hL)
    -- Lift Pairwise across List.map
    have hlift : ∀ (Ls : List (List Int)),
        (∀ L ∈ Ls, in2E8 (listToVec8 L) ∧ intDot 8 (listToVec8 L) (listToVec8 L) = 8) →
        Ls.Pairwise (fun L1 L2 => ∃ i : Fin 8, listToVec8 L1 i ≠ listToVec8 L2 i) →
        (Ls.map (fun L => embedE8 F (listToVec8 L))).Pairwise
          (fun a b => F.toORing.le (F.toCRing.rZMul 2 (F.toCRing.dot 8 a b)) F.one) := by
      intro Ls hV hP
      induction Ls with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        cases hP with
        | cons hx hxs =>
          simp only [List.map_cons]
          refine List.Pairwise.cons ?_ (ih (fun L hL => hV L (List.mem_cons_of_mem x hL)) hxs)
          intro b hb
          rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
          have ⟨hux, hnx⟩ := hV x List.mem_cons_self
          have ⟨huy, hny⟩ := hV y (List.mem_cons_of_mem x hy)
          have hdot_le : 2 * intDot 8 (listToVec8 x) (listToVec8 y) ≤ 8 :=
            in2E8_pairwise_dot hux huy hnx hny (hx y hy)
          rw [dot8_embedE8, ← F.toCRing.rZMul_mul_assoc_right, ← F.toCRing.ofInt_mul,
              F.toCRing.ofInt_mul_ofInt]
          have h4le : 2 * (2 * intDot 8 (listToVec8 x) (listToVec8 y)) ≤ 16 := by omega
          have hle_int := F.toORing.ofInt_le_ofInt h4le
          have hinv_sq : F.toORing.le F.zero (F.mul (F.inv (F.toCRing.ofInt 4)) (F.inv (F.toCRing.ofInt 4))) :=
            F.toORing.sq_nonneg _
          have hsub := F.toORing.sub_nonneg_of_le hle_int
          have hmul := F.toORing.mul_nonneg _ _ hinv_sq hsub
          rw [F.toCRing.mul_sub] at hmul
          have hle_prod := F.toORing.le_of_sub_nonneg hmul
          rw [inv4_sq_mul_16 F] at hle_prod
          exact hle_prod
    exact hlift e8IntRaw hvalid_mem hpair_ne
  · simp [e8Witness, e8IntRaw_len]

/-- **Headline Theorem (`kissing8_eq_240_ofield`):**
    Over every linearly ordered field `F : OField K`, the 8D kissing number is exactly `240`. -/
theorem kissing8_eq_240_ofield {K : Type} (F : OField K) :
    (∀ X : List (Fin 8 → K), IsUnitKissing 8 F X → X.length ≤ 240) ∧
    (∃ X : List (Fin 8 → K), IsUnitKissing 8 F X ∧ X.length = 240) :=
  ⟨kissing8_le_240_ofield F, e8_attained_ofield F⟩

end KissingOrderedField
